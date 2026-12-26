"""Exact arithmetic checks for the paper. Python 3.11+, standard library only."""
from pathlib import Path
import itertools,json
from fractions import Fraction as F
from math import isqrt
if not __debug__: raise RuntimeError("Assertions must be enabled")
def load(file): return json.loads(Path(__file__).with_name(file+'.json').read_text())
def dot(p,q): return sum(x*y for x,y in zip(p,q))
def norm(p):return dot(p,p)
def sub(p,q):return tuple(x-y for x,y in zip(p,q))
def example():
 # Four outer rays and the upper-right equidistance point of row A0.
 sites=[tuple(F(x)/1000 for x in v.strip('()').split(',')) for v in load('rows')['A0']['points']]
 x,y=F(126544013,50000000),F(2447779,1250000)
 r=x*x+y*y
 ds=[norm(sub(p,(x,y))) for p in sites]
 assert ds[0]==ds[1]==min(ds) and r<=F('3.2')**2
 assert r+1-ds[0]>0 and (r+1-ds[0])**2>=4*r
 for t,positive in [(F('.34169'),True),(F('.34170'),False)]:
  assert (y*(1-t*t)>2*x*t)==positive
 for i,(t,W,s,h,l) in enumerate([('2.4','2.933','3.328','3.347','1.48625'),('1.7','2.156','2.220','2.191','1.42010'),('1.8','2.027','2.133','2.069','1.1721625'),('1.7','2.035','2.111','2.061','1.2372875')]):
  t,W,s,h,l=map(F,[t,W,s,h,l])
  p,q=sites[i];a,b=sites[(i+1)%4];u,v=(q-b)/2,(a-p)/2
  x=(p+a)/2+t*u;y=(q+b)/2+t*v
  assert norm((x-p,y-q))<W*W and l*l>norm((u,v))
  assert (1+F('.968')*y+min(x,0)/4 if i in (0,3) else 1-F('.968')*y-abs(x)/4)>s
  E=p*x+q*y-(p*p+q*q)/2
  assert (E-F(1,2) if i<2 else E*F(3,4)-x)>h
  assert (p*u+q*v if i<2 else (p*u+q*v)*F(3,4)-u)==l
 print('A0: seam and outer ray checks passed')
example()
def five():
 T=25250 # scale lengths by ten
 D={'U':(-T,0,T-10),'V':(24750,-5000,T-10),'L':(-24240,7070,T-10),'B':(24240,7070,T-9),'A':(0,15,14)}
 def det(a,b):return a[0]*b[1]-a[1]*b[0]
 for name,(x,y,r) in D.items():
  assert max(abs(x),abs(y))+r<=2*T and x*x+y*y==(r+dict(U=10,V=10,L=10,B=9,A=1)[name])**2
  if name!='A':assert x*x+y*y==T*T
 margins={(i,j):(r+s)**2-(x-a)**2-(y-b)**2 for (i,(x,y,r)),(j,(a,b,s)) in itertools.combinations(D.items(),2)}
 assert len(margins)==10 and min(margins.values())==margins['V','A']==51791
 assert all(det(D[i],D[j])>0 for i,j in [('V','L'),('L','U'),('U','V')])
 assert all(det(D['U'],D[i])<0 and det(D[i],D['V'])<0 for i in 'ABL')
 assert det(D['B'],D['A'])>0 and det(D['A'],D['L'])>0
 assert F(19*25,10*14)==F(95,28)>F(29,10)
 print('five disks: ten pairs, supports, open gap and separation passed')
five()
def illustrative_bounds():
 # Midpoint tie and the two budgets use exact fractions.
 t=F('.341695');v=((1-t*t)/(1+t*t),2*t/(1+t*t))
 q,p=[tuple(F(x)/1000 for x in s.strip('()').split(',')) for s in load('rows')['A0']['points'][:2]]
 r=(norm(p)-norm(q))/(2*dot(sub(p,q),v))
 assert F('3.20010')<r<F('3.20011')
 for a in (p,q):assert 2*dot(a,v)-2-(norm(a)-1)/F('3.2')>F('.025')
 N=10**15
 def down(a):return F(isqrt(int(a*N*N)),N)
 def up(a):return down(a)+F(1,N)
 R=F(25,11);x=F('.96');z=F(1,5);e=F('.367')**2/2
 b=z*z*(2*R-z*z);c=R-1+(R-2)*z*z/2-z**4/4
 lo=down(b)/2+down(c);hi=up(b)/2+up(c)
 f=F('.708')*z-F('.44')*z**3
 assert F('1.330')<((1+x)*lo+(1-x)/hi)/2<=((1+x)*hi+(1-x)/lo)/2<F('1.331')
 assert F('1.336')<down(R-1)+f*down(R)<up(R-1)+f*up(R)<F('1.337')
 a=1-e*e;b=1-(x-e)**2
 assert F('1.448')<down(a)+down(b)<up(a)+up(b)<F('1.449')
 Y=F('.292')
 assert (3*down(1-Y*Y)+Y*down(F(15)))/4>F('1.00004')
 print('midpoint, height bounds and triangle threshold passed')
illustrative_bounds()
def add(*xs):return [sum(c) for c in itertools.zip_longest(*xs,fillvalue=0)]
def mul(a,b):
 p=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):p[i+j]+=x*y
 return p
def scale(r,a):return [r*x for x in a]
def check(p,a,b,dep=0):
 # t=(a+bz)/(1+z), z >= 0, multiply by (1+z)^degree
 r=[p[-1]];d=[1]
 for c in p[-2::-1]:
  d=mul(d,[1,1])
  r=add(mul(r,[a,b]),scale(c,d))
 if min(r)>=0:return dep
 if dep>=14 or r[0]<0 or r[-1]<0:raise ValueError((a,b,r))
 return max(check(p,a,(a+b)/2,dep+1),check(p,(a+b)/2,b,dep+1))
D=[1,0,1];PX=[1,0,-1];PY=[0,2,0]
def test(params,a,b):
 x,y,c,u,v,B,i,j,g,h=params
 S=add(scale(c,D),scale(u,PX),scale(v,PY))
 dot=add(scale(x,PX),scale(y,PY))
 diff=add(scale(x*x+y*y,mul(D,D)),scale(-1,mul(S,S)))
 target=mul(scale(2,add(dot,scale(-1,S))),mul(D,D))
 return max(check(add(target,scale(-1,mul(L,diff))),a,b) for L in [scale(B,D),add(scale(i,PX),scale(j,PY)),add(scale(g,PX),scale(h,PY))])

def sq(x,y):return x*x+y*y
result=[];excluded=[];farcount=0
for row,info in load('rows').items():
 tri=row=='F';ext=row.startswith('L');strong=row.startswith('A') or row in ['L3','L4','L5','L6']
 L,H=(F(0),F(0)) if tri else map(F,info['profile'])
 T=F('.9428') if tri else F(isqrt(int((1-H*H)*10**6)),1000)
 A=F('2.093') if tri else 1/(1-H)
 B=F(3) if tri else F(25,11)/(1-L) if ext else F('3.2') if row=='A0' else F(4)
 pts=[tuple(F(x)/1000 for x in t.strip('()').split(',')) for t in info['points']]
 assert all(0<norm(p)<=B*B for p in pts)
 if ext: assert B*(1-H)>2 and T*T-H*H>=L
 for ij in ['13','01','12','23','30','02']:
  i,j=map(int,ij);p,q=pts[i];r,s=pts[j]
  X,Y=(p+r)/2,(q+s)/2
  u,v=(q-Y,X-p) if ij!='13' else (Y-q,p-X)
  def delta(k,t):
   x,y=pts[k]
   return sq(X+t*u-x,Y+t*v-y)-sq(X+t*u-p,Y+t*v-q)
  assert sq(u,v)>0 and delta(j,0)==delta(j,1)==0
  lo=hi=None
  for k in set(range(4))-{i,j}:
   b=delta(k,0);a=delta(k,1)-b
   assert a
   if a>0:lo=max(lo,-b/a) if lo!=None else -b/a
   else:hi=min(hi,-b/a) if hi!=None else -b/a
  assert lo!=None
  if ij=='02':
   assert hi<lo
   excluded.append((row,lo,hi));continue

  cuts=[lo]+list(map(F,info['cuts'][ij].split(',')))+[hi]
  def valid(t):
   ray=t==None
   x,y=(u,v) if ray else (X+t*u,Y+t*v)
   w=sq(x,y) if ray else sq(x-p,y-q)
   def le(c,a,b):
    z=(0 if ray else c)+a*x+b*y
    return z>=0 and w<=z*z
   ok=set()
   for up in [True,False]:
    a=F(1,4) if tri else H
    b=F(1,3) if tri else 0 if up and strong else -H
    if le(1,a,T if up else -T) and le(1,b,T if up else -T):ok.add('top' if up else 'bottom')
   if le(-(p*p+q*q+1)/2,p,q):ok.add('power')
   if all(le(-(p*p+q*q)/(2*A),p/A-a,q/A-b) for a in ([1,F('.956')] if tri else [1]) for b in ([0,F('.292')] if tri else [0])):ok.add('west')
   if le(1,0,0):ok.add('unit')
   if ext and strong and x<=0 and y<=0 and le(1,0,-T) and le(1,F('.13'),F('-.991')):ok.add('corner')
   if not ray and not tri and (not ext or x>=0):
    d=sq(x,y);e=w-1-L*L*d
    if w<=d and (e<=0 or e*e<=4*L*L*d):ok.add('rate')
   return ok
  for a,b in zip(cuts,cuts[1:]):
   assert b==None or a<=b
   good=valid(a)&valid(b)
   start,finish={'13':('bottom','top'),'01':('top','power'),'12':('bottom','power'),'23':('bottom','west'),'30':('top','west')}[ij]
   middle='unit' if ij=='13' else 'corner' if ij=='23' and ext and strong else 'rate'
   required=start if a==lo else finish if b==hi else middle
   assert required in good,(row,ij,a,b,required,good)
   result.append((row,ij,a,b,','.join(sorted(good))))

 for key,hs,vs,idx,ix,iy in [('RU',1,1,0,1,0),('RD',1,-1,1,1,2),('LU',-1,1,2,3,0),('LD',-1,-1,4,3,2)]:
  t=F(int(info['angles'][idx]),100000);eps=F(1,100000)
  arcs=[(0,t+eps,ix,hs<0),(t,F(1),iy,False)]
  if hs<0:
   sw=F(int(info['angles'][idx+1]),100000)
   def loss(z):
    xx=(z*z-1)/(1+z*z);yy=vs*2*z/(1+z*z)
    return A*(1+(xx if not tri else F('.956')*xx+max(0,F('.292')*yy)))
   assert t+eps<sw and loss(sw)<=1<=loss(sw+eps)
   arcs[1:]=[(t,sw+eps,iy,True),(sw,1,iy,False)]
  for a,b,j,ref in arcs:
   assert 0<=a<b<=1
   x,y=pts[j];x*=hs;y*=vs
   c,i,jj=(A,-A*(F('.956') if tri else 1),A*F('.292') if tri and vs==1 else 0) if ref else (1,0,0)
   c0,I,J,G,K=1/B,0,0,0,0
   if tri:
    c0=F(1,16);I=F(1,3) if hs<0 else -F(1,4)
    G=(F('.917') if hs>0 else -F('.916'))/F('6.3');K=F('.4')/F('6.3')
   if ext:
    def root(q):return F(isqrt(int(q*10**48))+1,10**24)
    C=max(B,F(15,4))
    if not strong and key=='LD':c0=1/C
    elif not strong and key=='RD':
     b0=(T-F('1.733')*H)/2
     assert 0<b0 and H*C<=B
     c0=1/C;I=root(1-b0*b0)/B;J=-b0/B
    elif ref:c0=1/C;I=H/B;J=root(1-H*H)/B
   assert not ref or loss(b)**2<=x*x+y*y, (row,key,b)
   test([x,y,c,i,jj,c0,I,J,G,K],a,b)
   farcount+=1
assert len(result)==144 and len(excluded)==12 and farcount==120
print('near',len(result),'excluded',len(excluded),'far',farcount)
D=[tuple(map(int,t)) for t in load('disks')]
assert len(D)==len(set(D))==16
M=10**46
assert all(r>0 and max(abs(x),abs(y))+r<=M for x,y,r in D)
def nonpos(a,b,h):
 # sign of a+b sqrt(h)
 if b==0 or h==0:return a<=0
 if b>0:return a<=0 and b*b*h<=a*a
 return a<=0 or a*a<=b*b*h
masks={}
def add(x,y,u=0,v=0,h=0,t=1,label=''):
 mask=0
 for i,(a,b,r) in enumerate(D):
  X=x-a*t;Y=y-b*t
  if nonpos(X*X+Y*Y+h*(u*u+v*v)-(r*t)**2,2*(X*u+Y*v),h):mask|=1<<i
 masks.setdefault(mask,label)
 return mask
assert len(D)==16
gaps=[];cross=0
for i,j in itertools.combinations(range(16),2):
 x,y,r=D[i];a,b,R=D[j];dx=a-x;dy=b-y;d=dx*dx+dy*dy
 gaps.append(((r+R)**2-d,i,j))
 assert d>(r-R)**2 and gaps[-1][0]>=0
 q=r*r-R*R+d;h=4*r*r*d-q*q
 if h<0:continue
 for s in [1,-1] if h else [1]:
  m=add(2*d*x+q*dx,2*d*y+q*dy,-s*dy,s*dx,h,2*d,f'cross {i} {j} {s}')
  assert (m>>i)&(m>>j)&1
  cross+=1
mx={m:v for m,v in masks.items() if not any(m!=n and (m|n)==n for n in masks)}
all3={a|b|c for a,b,c in itertools.combinations_with_replacement(mx,3)}
assert cross==240 and len(masks)==140 and len(mx)==31
full=65535
assert full not in all3 and max(map(int.bit_count,all3))==15
N=10**27
sites=[(0,0),(3*N,0),(-15*N//10,26*N//10),(-15*N//10,-26*N//10)]
four=[add(x,y) for x,y in sites]
assert four[0]|four[1]|four[2]|four[3]==full
print('pairs',len(gaps),'min squared slack',min(gaps),'cross',cross,'unique masks',len(masks),'maximal',len(mx),'best3',max(map(int.bit_count,all3)),'deletions still fail',[i for i in range(16) if full^(1<<i) not in all3],'four',four)

edges=load('weights')
E=[]
for e in edges:
 if len(e)!=6 or not all(isinstance(x,str) and x.isascii() and x.isdecimal() for x in e):
  raise ValueError("Expected three indices and three nonnegative integer weights")
 i,j,k,u,v,w=map(int,e)
 if not (len({i,j,k})==3 and all(0<=a<len(D) for a in (i,j,k))):
  raise ValueError("Expected three distinct valid disk indices")
 if min(u,v,w)<0 or u+v+w<=0:raise ValueError("Invalid weights")
 X,Y,Q=map(sum,zip(*[(c*x,c*y,c*(x*x+y*y-r*r)) for (x,y,r),c in zip([D[i],D[j],D[k]],[u,v,w])]))
 assert X*X+Y*Y<(u+v+w)*Q
 E.append((1<<i)|(1<<j)|(1<<k))
assert len(set(E))==80
ind=[a for a in range(65536) if not any((a&e)==e for e in E)]
maxi=[a for a in ind if not any((a|b)==b and a!=b for b in ind)]
assert len(maxi)==70
assert not any(a|b|c==full for a,b,c in itertools.combinations_with_replacement(maxi,3))
print('dual triples',len(set(E)),'maximal independent sets',len(maxi),'3-coloring impossible')

