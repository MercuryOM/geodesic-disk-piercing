import pathlib,hashlib,sys,subprocess,os
P=pathlib.Path
base=P(__file__).resolve().parent
os.chdir(base)
for l in P("SHA256SUMS").read_text().splitlines():
 h,n=l.split("  ")
 if hashlib.sha256(P(n).read_bytes()).hexdigest()!=h:raise ValueError(n)
print("Hashes match",flush=True)
for t in ["leanchecker","con-ron","con-leche"]:
 exe=str(P(sys.argv[1])/t) if len(sys.argv)>1 else t
 args=["--from-export"] if t=="leanchecker" else ["--verified","--jobs=3","--compare","exports/challenge.jsonl"]
 print(t,*args,"exports/exactM.jsonl",flush=True)
 subprocess.run([exe,*args,"exports/exactM.jsonl"],check=True)
