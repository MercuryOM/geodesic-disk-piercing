from fractions import Fraction as F
from math import isqrt
def dn(v):
    return F(isqrt((v.numerator<<64)//v.denominator),1<<32)
def up(v): return dn(v)+F(1,1<<32)
def test(k0,k1,w0,w1,H):
    A=dn(1-k1*k1);B=dn(1-w1*w1)
    a=up(1-k0*k0);b=up(1-w0*w0)
    if w0>=a:return True
    c0=A*w0+k0*B
    c1=min(1,a*w1+k1*b)
    m0=k0*B-a*w1
    m1=k1*b-A*w0
    if c0<=F(1,3) or m0<=-1 or m1>=1 or m0<=-c0:return False
    p=(1+m0)*c0/(1-c0)
    t=p+m0
    if t>=1:return True
    if 2*c0*t<w1:return False
    J=dn(1-max(m0*m0,m1*m1))
    def angular(l,u,d=0):
        z=min(F(1),(u-t)/p)
        j=max(H,k0,min(m0*l,m0*u)+J*dn(1-u*u))
        r=1-j
        def enough(c):
            return 2*c*(1+z)*(l-c*z)>=(1-c*c*z*z)*r
        if 2*c0*l>=r and enough(c0) and enough(c1):return True
        if d>=13:return False
        v=(l+u)/2
        return angular(l,v,d+1) and angular(v,u,d+1)
    return angular(t,F(1))
def sweep():
    def split(k0,k1,w0,w1,H,d=0):
        if test(k0,k1,w0,w1,H):return 1
        if d>=30:raise ArithmeticError((float(k0),float(k1),float(w0),float(w1),float(H)))
        if 3*(k1-k0)>w1-w0:
            a=(k0+k1)/2
            return split(k0,a,w0,w1,H,d+1)+split(a,k1,w0,w1,H,d+1)
        a=(w0+w1)/2
        return split(k0,k1,w0,a,H,d+1)+split(k0,k1,a,w1,H,d+1)
    for l,h,H in [(10,29,0),(29,30,160),(30,32,205),(32,34,250),(34,37,300),(37,40,340)]:
        print(l,h,H,split(F(13,100),F(1,4),F(10,h),F(10,l),F(H,1000)),flush=True)
sweep()
