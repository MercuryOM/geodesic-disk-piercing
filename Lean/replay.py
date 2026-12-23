"""Offline clean rebuild. Run python -X utf8 -B replay.py in P-Lean."""
import sys,subprocess,shutil,hashlib,tempfile,re,json
from pathlib import Path
root=Path(__file__).resolve().parent
if not __debug__:raise RuntimeError('Run with assertions enabled')
order=['Domain','Data,Trial','Checks,Arithmetic','Dual,Square','Tree,Polygon','Compact,Arc','Minimizer,MetricLaws','Result,Access','Target,Geodesic','Local,Glue','Corners,Normalize','Straight','Bend','Radial','Contraction','Sweep','Crossing','CoreGeometry','HalfBalls','BorderTools','BorderCycle','Outside','RayCount','Flux','Network','Peak','PeakRay,PeakGap','LowWalk,Fork','Unique','OrderSweep','Geometry3','SupportArc']+\
      ['Fan', 'Directions,Perturb', 'Sector', 'Contacts', 'Descent', 'Clearance', 'Foundation', 'Virtual,SupportPlane', 'Radius3', 'Grid', 'Intervals,Table0', 'Boxes,Table1', 'Sound,Table2', 'Reference,Table3', 'Translate,Table4', 'Sites,Table5', 'ApplyGrid,Table6', 'Combine', 'Reduction4', 'LimitRay', 'Clip', 'Midpoint', 'Branches']+['Angles,Polys', 'Rotate,StrongNumbers', 'Numeric', 'Body', 'BaseArc', 'Opposite', 'Cone', 'Extent', 'Escape', 'Three', 'Interior', 'Double', 'Guard', 'PlanGap', 'Wings', 'Cut', 'Near', 'WingBuild', 'RadiusTest', 'Ranges', 'KTable', 'LongRay', 'Miss', 'WitnessGap', 'Wide', 'WideLimit', 'Detour', 'Narrow', 'Hard', 'Shield,Axes', 'TriFill,Notch', 'CapPair,Pentagon', 'CapShape,Six', 'CapWide,MeetSix', 'Triangle,SixHard', 'ProjectionSign,CapRegion', 'SectionFive,RowMiss', 'FixGrid', 'FixRows,FixCuts', 'FixBox,Piece0', 'FixBand,FixSound', 'FixTri,Piece1', 'FixHit,FixSpec', 'Piece2,Piece3', 'Piece4,Piece5', 'Piece6,Piece7', 'Piece8,Piece9', 'Piece10,Piece11', 'Piece12,Piece13', 'Piece14', 'FixPack,FixUse', 'FixAngular', 'Repair', 'SweepData', 'MidGuard,MidScalar', 'MidNear,MidAngle', 'MidPlan', 'MidMiss', 'MidHit', 'MidJoin', 'Intermediate', 'QuadHit,LongPlan', 'QuadRoute', 'QuadGuard', 'LongShort', 'Expand', 'Wall', 'WallAngle', 'WallProbe', 'WallCost', 'WallCase', 'Gate', 'GateFill', 'LongReference', 'QuadValue', 'QuadSecond', 'EdgeValue', 'EdgeRay', 'EdgeHit', 'EdgeExclude', 'Nearest', 'LongCore', 'Tail', 'LowGrid', 'LowCuts,LowRows', 'LowBox,LowData0', 'LowSound,LowData1', 'LowAxes,LowData2', 'LowSlope,LowData3', 'LowSpec,LowReach', 'LowHit,LowData4', 'LowFour,LowData5', 'LowData6,LowData7', 'LowData8,LowData9', 'LowData10,LowData11', 'LowData12,LowData13', 'LowData14,LowData15', 'LowData16,LowData17', 'LowData18,LowData19', 'LowData20,LowData21', 'LowData22', 'LowPack', 'StripTree', 'StripReal,StripData0', 'StripPoint,StripData1', 'StripEdge,StripData2', 'StripData3,StripData4', 'StripData5,StripData6', 'StripData7,StripData8', 'StripData9,StripData10', 'StripData11,StripData12', 'StripData13,StripData14', 'StripData15', 'StripBook', 'StripUse', 'StripLast', 'PruneMiss', 'PruneAffine', 'PruneEdge,PruneRate', 'PruneLimit', 'PruneStop', 'PruneLeft', 'RightAim', 'RightTurn', 'RightFront', 'RightLimit', 'RightProbe', 'RightFrame', 'RightLarge', 'RightChart', 'RightBounds', 'RightTight', 'RightOffer', 'RightSelect', 'RightFar', 'RightScale', 'RightNear', 'RightCounter', 'RightEnd', 'CellRule', 'CellData0', 'CellData1', 'CellData2', 'CellData3', 'CellData4', 'CellData5', 'CellData6', 'CellData7', 'CellData8', 'CellData9', 'CellData10', 'CellData11', 'CellData12', 'CellData13', 'CellData14', 'CellData15', 'CellBase', 'CellTest', 'CellLines', 'CellRemote', 'CellWindow,CellClose', 'CellHeight', 'CellSteep', 'CellMesh', 'CellSound', 'Exact', 'Statement']
modules=[n for s in order for n in s.split(',')]
assert sorted(modules)==sorted(p.stem for p in root.glob('*.lean')), 'Unexpected module inventory'
audit=len(sys.argv)==3 and sys.argv[1]=='--audit'
if audit:
 wd=(root/sys.argv[2]).resolve()
 assert wd.parent==root and wd.name.startswith('clean-')
 report=(wd/'replay.txt').read_text(encoding='utf8')
 for n in modules:
  f=n+'.lean'
  src=(wd/f).read_bytes()
  assert src==(root/f).read_bytes()
  assert re.search(r'^'+n+r' 0 [0-9.]+ '+hashlib.sha256(src).hexdigest()+r'$',report,re.M),n
 assert (wd/'build.py').read_bytes()==(root/'build.py').read_bytes()
else:wd=Path(tempfile.mkdtemp(prefix='clean-',dir=root))
print(wd,flush=True)
for name in ['build.py']+[n+'.lean' for n in modules]:
 if not audit:shutil.copyfile(root/name,wd/name)
log=wd/('audit.txt' if audit else 'replay.txt')
with log.open('w',encoding='utf8') as out:
 def record(*args):
  print(*args,file=out,flush=True)
  print(*args,flush=True)
 src=(wd/'Data.lean').read_text(encoding='utf8')
 disk_data=root/'lower16.json'
 triples=[list(map(int,m)) for m in re.findall(r'⟨(-?\d+), (-?\d+), (-?\d+)⟩',src)]
 assert len(triples)==16 and triples==json.loads(disk_data.read_bytes())
 record('16 triples match lower16.json SHA256',hashlib.sha256(disk_data.read_bytes()).hexdigest())
 lean=Path.home()/'.elan/toolchains/leanprover--lean4---v4.38.0-rc1/bin/lean.exe'
 record(subprocess.check_output([lean,'--version'],cwd=wd,creationflags=subprocess.CREATE_NO_WINDOW).decode().strip())
 rc=0 if audit else subprocess.call([sys.executable,'-X','utf8','-B','build.py',*order],cwd=wd,stdout=out,stderr=subprocess.STDOUT,creationflags=subprocess.CREATE_NO_WINDOW)
 if rc:raise SystemExit(rc)
 count=0
 for n in modules:
  s=(wd/(n+'.log')).read_text(encoding='utf8')
  assert 'error' not in s and 'warning:' not in s,(n,s[:500])
  expected=re.findall(r'^#print axioms ([\w.]+)$',(wd/(n+'.lean')).read_text(encoding='utf8'),re.M)
  if 'namespace Piercing.Grid' in (wd/(n+'.lean')).read_text(encoding='utf8'):
   expected=['Grid.'+th for th in expected]
  if 'namespace Piercing.Cap' in (wd/(n+'.lean')).read_text(encoding='utf8'):
   expected=['Cap.'+th for th in expected]
  if 'namespace Piercing.Notch' in (wd/(n+'.lean')).read_text(encoding='utf8'):
   expected=['Notch.'+th for th in expected]
  if 'namespace Piercing.Fix' in (wd/(n+'.lean')).read_text(encoding='utf8'):
   expected=['Fix.'+th for th in expected]
  if 'namespace Piercing.Mid' in (wd/(n+'.lean')).read_text(encoding='utf8'):
   expected=['Mid.'+th for th in expected]
  if 'namespace Piercing.Long' in (wd/(n+'.lean')).read_text(encoding='utf8'):
   expected=['Long.'+th for th in expected]
  if 'namespace Piercing.Low' in (wd/(n+'.lean')).read_text(encoding='utf8'):
   expected=['Low.'+th for th in expected]
  if 'namespace Piercing.Strip' in (wd/(n+'.lean')).read_text(encoding='utf8'):
   expected=['Strip.'+th for th in expected]
  if 'namespace Piercing.Prune' in (wd/(n+'.lean')).read_text(encoding='utf8'):
   expected=['Prune.'+th for th in expected]
  if 'namespace Piercing.Right' in (wd/(n+'.lean')).read_text(encoding='utf8'):
   expected=['Right.'+th for th in expected]
  if 'namespace Piercing.Cells' in (wd/(n+'.lean')).read_text(encoding='utf8'):
   expected=['Cells.'+th for th in expected]
  for th in expected:
   match=re.search(r"'Piercing\."+re.escape(th)+r"' depends on axioms: \[([^\]]*)\]",s)
   assert match and set(match[1].split(', '))<={'propext','Classical.choice','Quot.sound'},(n,th)
   count+=1
   record(n,match[0])
 record('PASS',len(modules),'modules,',count,'axiom checks')
















