"""Replay the final proof from an export of the named theorems, including dependencies."""
import hashlib,os,re,sys,subprocess,time
from pathlib import Path
root=Path(__file__).resolve().parent
if len(sys.argv)!=2 or not __debug__:
    raise SystemExit('python -X utf8 -B check_export.py clean-...')
wd=(root/sys.argv[1]).resolve()
assert wd.parent==root and wd.name.startswith('clean-')
subprocess.run([sys.executable,'-X','utf8','-B','replay.py','--audit',wd.name],cwd=root,
               stdout=subprocess.DEVNULL,creationflags=subprocess.CREATE_NO_WINDOW,check=True)
home=Path.home()
binDir=home/'.elan/toolchains/leanprover--lean4---v4.38.0-rc1/bin'
env=os.environ.copy()
env['PATH']=str(binDir)+';'+env['PATH']
env['LEAN_PATH']=';'.join([str(wd)]+[str(p/'.lake/build/lib/lean') for p in (home/'.gemini/antigravity/scratch/delaunay-lean/.lake/packages').iterdir() if p.is_dir()])
names=['Piercing.exact_four','Piercing.polygon_four','Piercing.square_witness']
def run(n,args,out):
    t=time.monotonic()
    print(n,*args,flush=True)
    proc=subprocess.run([str(binDir/(n+'.exe')),*args],env=env,cwd=wd,creationflags=subprocess.CREATE_NO_WINDOW,stdout=out)
    print('exit',proc.returncode,'seconds',round(time.monotonic()-t,2),flush=True)
    proc.check_returncode()
path=wd/'proof.ndjson'
with path.open('wb') as f:run('leanexport',['Statement','--',*names],f)
with path.open('rb') as f:print('bytes',path.stat().st_size,'sha256',hashlib.file_digest(f,'sha256').hexdigest(),flush=True)
run('leanchecker',['--from-export',path.name],None)
run('leanchecker-paranoid',['--from-export',path.name],None)
print('PASS',*names,flush=True)
