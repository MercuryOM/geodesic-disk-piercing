"""Exact verification. Python 3. No dependencies. Run without -O."""
from fractions import Fraction as F
from pathlib import Path
import json

def sign_surd(a,b,z):
    # sign of a + b sqrt(z), z >= 0
    if b==0 or not z: return (a>0)-(a<0)
    if b<0: return -sign_surd(-a,-b,z)
    if a>=0:return 1
    v=b*b*z-a*a
    return (v>0)-(v<0)

def check(ds):
    masks=set()
    n=len(ds)
    for i,(x,y,r) in enumerate(ds):
        assert r>0
        for u,v,s in ds[:i]:
            dx,dy=u-x,v-y
            l=dx*dx+dy*dy
            assert (r-s)**2 < l <= (r+s)**2
            a=l+r*r-s*s
            z=4*l*r*r-a*a
            assert z>=0
            for sig in [1,-1]:
                mask=0
                for j,(w,h,t) in enumerate(ds):
                    X,Y=2*l*(x-w)+a*dx,2*l*(y-h)+a*dy
                    A=X*X+Y*Y+l*z-(2*l*t)**2
                    B=2*sig*(Y*dx-X*dy)
                    if sign_surd(A,B,z)<=0:mask|=1<<j
                assert mask>>i&1 and mask>>ds.index([u,v,s])&1
                masks.add(mask)
    full=(1<<n)-1
    pairs={a|b for a in masks for b in masks}
    cover3=sum(a|b==full for a in pairs for b in masks)
    assert any(a|b==full for a in pairs for b in pairs)
    return len(masks),max((a|b).bit_count() for a in pairs for b in masks),cover3

def verify_constants():
    D,k,s=65,F(87,500),F(61,25)
    assert 1-k*k > F(64,65)**2
    assert (D-(D-1))==1
    assert 2*D-1 >= s*(D*(1-k)-1)
    a=1/s
    assert ((D-2)*a-D*k)**2 < 4*(D-1)*(1-a*a)
    print('Finite support inequalities passed.')

def gap():
    d=10**6
    a,b=F(9999,10001),F(200,10001)
    u,v=F(1599,1601),F(80,1601)
    assert a*a+b*b==u*u+v*v==1 and v>b>0
    disks=[(sign*d*a,-d*b,d-1) for sign in [1,-1]]+[(0,d,d-1)]
    disks+=[(sign*d*u,d*v,d-F(1,2)) for sign in [1,-1]]+[(0,F(3,2),F(7,5))]
    for i,(x,y,r) in enumerate(disks):
        for X,Y,R in disks[:i]:
            assert (x-X)**2+(y-Y)**2 < (r+R)**2
    assert 1/(2*v)>F(3,2)+F(7,5)
    print('Wide-gap example: all 15 pairs and strict obstruction passed.')

def balanced(ds):
    N=10**27
    assert all(max(abs(x),abs(y))+r<10**46 for x,y,r in ds)
    assert all(x*x+y*y <= (r+N)**2 for x,y,r in ds)
    tri=[ds[i] for i in [1,6,11]]
    for i,(x,y,r) in enumerate(tri):
        X,Y,_=tri[(i+1)%3]
        assert 100*(x*x+y*y)>=(10*r+9*N)**2
        assert x*Y-y*X>0
        assert 25*(x*X+y*Y)**2 <= 9*(x*x+y*y)*(X*X+Y*Y)
    pts=[(0,0),(3*N,0),(-3*N//2,26*N//10),(-3*N//2,-26*N//10)]
    assert all(any((x-u)**2+(y-v)**2<=r*r for u,v in pts) for x,y,r in ds)
    print('Balanced support conditions and explicit four points passed.')

def main():
    assert __debug__
    ds=json.loads(Path(__file__).with_name('lower16.json').read_text())
    assert len(ds)==16 and all(type(x)==int for row in ds for x in row)
    verify_constants()
    gap()
    balanced(ds)
    stats=check(ds)
    assert stats[-1]==0
    print('16 disks: masks, maximum covered by 3, successful 2+1 unions:',stats)
if __name__=='__main__':main()
