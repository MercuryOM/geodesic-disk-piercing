from decimal import Decimal as D, getcontext
getcontext().prec=80
import json
H=D(3).sqrt()
R=3+2*H
T=D(10)**18
c=(1-R)/(1+R)
s=(1-c*c).sqrt()
def make(e):
 disks=[(D(0),D(0),D(1))]
 for x,y in [(D(1),D(0)),(-D('.5'),H/2),(-D('.5'),-H/2)]:
  disks.append(((R+1)*x,(R+1)*y,R))
  for sign in [-1,1]:disks.append(((T+1)*(x*c-sign*y*s),(T+1)*(y*c+sign*x*s),T+100/T))
  for sig in [-1,1]:
   X,Y=x*c-sig*y*s,y*c+sig*x*s
   u,v=-x/2-sig*H*y/2,-y/2+sig*H*x/2
   L=(1+R)*(-u*Y+v*X)
   M=(1+R)*(1-u*X-v*Y)
   b=L-(L*L+2*e*M).sqrt()/abs(L)*L
   disks.append((-e*X-b*Y,-e*Y+b*X,1+e))
 N=10**27
 return [[round(x*N),round(y*N),round(r*N)+3] for x,y,r in disks]
from pathlib import Path
ds=make(D("0.001"))
assert ds==json.loads(Path(__file__).with_name("lower16.json").read_text())
print("Same 16 integer disks.")
