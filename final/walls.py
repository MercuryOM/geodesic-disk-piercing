from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from functools import lru_cache
def root(x):
    return F(isqrt(int(x*10**24)),10**12)
def verify(row):
    R,L,H,*q=map(lambda v:F(int(v),10000),row.split())
    p=list(zip(q[::2],q[1::2]))
    assert len(q)==8 and min(x*x+y*y for x,y in p)<1 and max(x*x+y*y for x,y in p)<R*R
    A=1/(1-H)
    h=root(1-H*H)
    # directions in missing sector satisfy X>=-H, Y>=cos(60+asin(H))
    wall=h/2-(root(F(3))+F(1,10**12))*H/2
    leaves=0
    def angle(l,u,sign,level=0):
        nonlocal leaves
        v=max(abs(l),abs(u))
        a=root(1-v*v)
        b=min(1,root(1-max(l,-u,0)**2)+F(1,10**12))
        yl,yu=(a,b) if sign>0 else (-b,-a)
        j=max(0,a*h-v*H)
        bound=F(1)
        for upper,cut in ((u,-H),(yu,wall)):
            if upper<cut:
                # cosine at the smallest possible angular separation
                bound=min(bound,upper*cut+root((1-upper**2)*(1-cut**2))+F(1,10**12))
        B=max(R,min(F(15,4),R/max(bound,F(1,100))))
        if R>=3:
            B=R
            if sign>0 and l>=0:j=max(j,a*h)
            if sign<0 and u<=0:j=max(j,min(a*F(991,1000)-v*F(13,100),a*h-u*H))
            C=F(15,4)
            w=max(x*x+y*y for x,y in p)
            if R<C and u< -H:
                f=u*(-H)+root((1-u*u)*(1-H*H))+F(1,10**12)
                if f*R*C<=w+root((R*R-w)*(C*C-w)):B=C
        sites=[(min(x*yl,x*yu)+min(y*l,y*u),x*x+y*y) for x,y in p]
        def need(d):return d*d+min(k-2*d*t for t,k in sites)
        @lru_cache(None)
        def tests(d):
            n=need(d)
            assert n>=0
            mask=0
            for i,r in enumerate((1+j*d,max(0,d-1),min(d,1+L*d) if l>=H else 0)):
                if r*r>=n:mask|=1<<i
            z=d*d-2*A*d*u-n
            if z>=0 and z*z>=4*A*A*n:mask|=8
            return mask
        def radial(x,y,k=0):
            if tests(x)&tests(y):return True
            if not tests(x) or not tests(y) or k>16:return False
            m=(x+y)/2
            return radial(x,m,k+1) and radial(m,y,k+1)
        cuts={F(0),B}
        for x,c in sites:
            for y,d in sites:
                if x!=y:
                    s=(c-d)/(2*(x-y))
                    if 0<s<B:cuts.add(s)
        cuts=sorted(cuts)
        if need(B)<=(B-min(1,A*(1+u)))**2 and all(radial(x,y) for x,y in zip(cuts,cuts[1:])):
            leaves+=1
            return
        if level>=21:raise ValueError((float(l),float(yl),float(B)))
        m=(l+u)/2
        angle(l,m,sign,level+1)
        angle(m,u,sign,level+1)
    for sign in (1,-1):
        angle(F(-1),F(0),sign)
        angle(F(0),F(1),sign)
    return leaves
if __name__=='__main__':
    assert __debug__
    prev=0
    ends={}
    for row in Path(__file__).with_name('certified.txt').read_text().splitlines():
        R,L,H=map(int,row.split()[:3])
        assert L==prev and 0<=L<H<=4500
        assert 21500<=R<=39000 and (R>=30000 or H<=2600)
        assert R*(10000-min(H,1300))>200000000 if R<30000 else True
        prev=H
        ends[R]=H
        print(R,L,H,verify(row),flush=True)
    assert list(ends.items())==[(21500,400),(22800,800),(24500,1500),(26500,2100),
        (28500,2600),(30000,2900),(31000,3100),(32000,3300),(33000,3500),
        (34000,3700),(35000,3900),(36000,4000),(37000,4100),(38000,4200),(39000,4400)]






