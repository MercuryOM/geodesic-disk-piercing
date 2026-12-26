"""Compile the two projects independently using an existing Lean/Mathlib build."""
import argparse, concurrent.futures as cf, json, os, re, shutil, subprocess, hashlib
from pathlib import Path
from graphlib import TopologicalSorter

root = Path(__file__).resolve().parent
def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('bin', type=Path, help='Lean toolchain bin directory')
    p.add_argument('packages', type=Path, help='directory containing mathlib and its Lake dependencies')
    p.add_argument('output', type=Path, help='new, unused directory')
    p.add_argument('--jobs', type=int, default=3)
    args = p.parse_args()
    tc, packages, out = (x.resolve() for x in (args.bin,args.packages,args.output))
    if args.jobs < 1: p.error('jobs must be positive')
    version = subprocess.check_output([str(tc/'lean'),'--version'],text=True)
    print(version.strip(),flush=True)
    if '4.38.0-rc1' not in version or '4b0b4e960f45' not in version:
        p.error('wrong Lean toolchain')
    paths = []
    for name,rev in json.loads((root/'dependencies.json').read_text()).items():
        dep = packages/name
        tip = subprocess.check_output(['git','rev-parse','HEAD'],cwd=dep,text=True).strip()
        if tip != rev: p.error('wrong checkout for '+name)
        lib = dep/'.lake/build/lib/lean'
        if lib.is_dir(): paths.append(str(lib))
    if (root/'solution/Problem.lean').read_bytes() != (root/'comparison/Problem.lean').read_bytes():
        p.error('different problem specifications')
    out.mkdir(parents=True,exist_ok=False)
    for group,entry,filename in [('comparison','Challenge','challenge'),('solution','Answer','exactM')]:
        d = out/group
        d.mkdir()
        env = dict(os.environ,PATH=str(tc)+os.pathsep+os.environ['PATH'],
                   LEAN_PATH=os.pathsep.join([str(d),*paths]),LEAN_NUM_THREADS='1')
        graph = {}
        for src in (root/group).glob('*.lean'):
            shutil.copyfile(src,d/src.name)
            imports = re.findall(r'^import\s+(\S+)',src.read_text(encoding='utf-8-sig'),re.M)
            graph[src.stem] = [m for m in imports if m.split('.')[0]!='Mathlib']
        def compile_module(name):
            cmd = [str(tc/'lean'),'-j1','-s65536','-DmaxRecDepth=16384','-DautoImplicit=false',
                   '-o',name+'.olean',name+'.lean']
            with (d/(name+'.log')).open('wb') as log:
                subprocess.run(cmd,cwd=d,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
        order = TopologicalSorter(graph)
        order.prepare()
        doing = {}
        with cf.ThreadPoolExecutor(args.jobs) as pool:
            while order.is_active():
                for name in order.get_ready():
                    doing[pool.submit(compile_module,name)] = name
                for f in cf.wait(doing,return_when=cf.FIRST_COMPLETED).done:
                    f.result()
                    name = doing.pop(f)
                    order.done(name)
                    print(group,name,flush=True)
        export = out/(filename+'.jsonl')
        with export.open('xb') as stream:
            subprocess.run([str(tc/'leanexport'),entry,'--','DCG.answer'],
                           cwd=d,env=env,stdout=stream,check=True)
        print(digest(export),export.name,flush=True)
if __name__=='__main__':
    main()

