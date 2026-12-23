from pathlib import Path
import subprocess as sp,os,sys,re,hashlib,time,concurrent.futures as cf
root=Path(__file__).resolve().parent
os.chdir(root)
home=Path.home()
binDir=home/'.elan/toolchains/leanprover--lean4---v4.38.0-rc1/bin'
env=os.environ.copy()
env['PATH']=str(binDir)+';'+env['PATH']
env['LEAN_PATH']=';'.join([str(root)]+[str(p/'.lake/build/lib/lean') for p in (home/'.gemini/antigravity/scratch/delaunay-lean/.lake/packages').iterdir() if p.is_dir()])
def build(n):
 assert re.fullmatch('[a-zA-Z0-9_]+',n)
 f=Path(n+'.lean')
 src=f.read_text(encoding='utf8')
 assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|run_cmd|elab|extern|implemented_by|opaque)\b|#(eval|exit)|skipKernelTC',src)
 t=time.monotonic()
 log=Path(n+'.log')
 with log.open('wb') as out:
  rc=sp.call([str(binDir/'lean.exe'),'-j1','-s65536','-DmaxRecDepth=16384','-DautoImplicit=false','-o',n+'.olean',n+'.lean'],stdout=out,stderr=sp.STDOUT,env=env,creationflags=sp.CREATE_NO_WINDOW)
 s=log.read_text(encoding='utf8')
 bad=rc or bool(re.search('sorryAx|ofReduceBool|trustCompiler|error:',s))
 print(n,rc,round(time.monotonic()-t,1),hashlib.sha256(f.read_bytes()).hexdigest(),flush=True)
 if bad:print(s[:800],flush=True)
 return not bad
if __name__=='__main__':
 with cf.ThreadPoolExecutor(2) as pool:
  for group in sys.argv[1:]:
   if not all(list(pool.map(build,group.split(',')))):sys.exit(1)
