"""Inspect the names and kernel declarations in a Lean 4.38 NDJSON export."""
from pathlib import Path
import collections,hashlib,json,sys
if len(sys.argv)!=2 or not __debug__:raise SystemExit('python -B check_names.py proof.ndjson')
p=Path(sys.argv[1])
required={'Piercing.exact_four','Piercing.polygon_four','Piercing.square_witness'}
names={0:''}
found=set()
axioms=set()
stats=collections.Counter()
with p.open('rb') as f:
    print('SHA256',hashlib.file_digest(f,'sha256').hexdigest(),flush=True)
with p.open('rb') as f:
    header=json.loads(next(f))['meta']
    assert header['lean']['githash']=='4b0b4e960f459d46bcc702df65fcda065cba602f'
    print(header,flush=True)
    for line in f:
        if line.startswith(b'{"in":'):
            entry=json.loads(line)
            kind='str' if 'str' in entry else 'num'
            r=entry[kind]
            k=entry['in']
            pre=names[r['pre']]
            assert k not in names
            names[k]=pre+('.' if pre else '')+str(r['i' if kind=='num' else kind])
        elif line.startswith((b'{"thm":',b'{"axiom":',b'{"def":',b'{"opaque":')):
            [(kind,r)]=json.loads(line).items()
            name=names[r['name']]
            if kind=='axiom':axioms.add(name)
            if kind=='thm' and name in required:
                assert name not in found
                found.add(name)
                print(name,'type',r['type'],'proof',r['value'])
            if name.startswith('Piercing.'):stats[kind]+=1
            assert not r.get('isUnsafe',False)
            assert r.get('safety','safe')=='safe'
print('Piercing declarations',stats,'axioms',sorted(axioms))
assert found==required and axioms=={'propext','Classical.choice','Quot.sound'}
print('PASS names and axioms')

