from pathlib import Path
import hashlib, subprocess, sys
root=Path(__file__).resolve().parent
if sys.version_info<(3,10) or not __debug__: raise SystemExit("Use Python 3.10+ with assertions enabled.")
for line in (root/'SHA256SUMS').read_text().splitlines():
    digest,name=line.split('  ',1)
    if hashlib.sha256((root/name).read_bytes()).hexdigest()!=digest:raise SystemExit('Checksum mismatch: '+name)
for folder,tests in [('lower','rebuild verify'),('tools','proof'),('interior','small constants'),('angular','constants fallback sweep verify'),('final','walls replay')]:
    for name in tests.split():
        print(folder,name,flush=True)
        subprocess.run([sys.executable,'-B',name+'.py'],cwd=root/folder,check=True)
print('All 11 checks passed. The geometric reductions require mathematical review.')
