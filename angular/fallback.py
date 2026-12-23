"""Exact certificate for the clearance theorem. Python 3.8+, standard library."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from functools import lru_cache

R=Q(4)
H=Q(3,5)

def must(cond):
    if not cond:
        raise ArithmeticError("invalid certificate")

def down_sqrt(t):
    must(t>=0)
    return Q(isqrt((t.numerator<<64)//t.denominator),1<<32)

def check_row(L,U,a,b,c,e):
    must(0<=L<U<=H and 0<a<1 and b>0 and min(c,e)>0)
    must(max(a*a,b*b,c*c+e*e)<=R*R)
    A=1/(1-U)
    counts=[0,0,0,0]
    def angle(x,w,depth=0):
        # x <= cos(theta) <= w, 0 <= theta <= pi
        v=max(abs(x),abs(w))
        y=down_sqrt(1-v*v)
        j=max(Q(0),y*down_sqrt(1-U*U)-v*U)
        sites=((-a*w,a*a),(b*x,b*b),(c*x+e*y,c*c+e*e))
        def need(d):
            return d*d+min(t-2*d*u for u,t in sites)
        @lru_cache(None)
        def tests(d):
            t=need(d)
            must(t>=0)
            ways=0
            # A lower bound for the radius at both ends of a d-interval
            # succeeds throughout by concavity after subtracting d^2.
            for k,g in enumerate((1+j*d,max(Q(0),d-1),min(d,1+L*d))):
                if g*g>=t: ways|=1<<k
            # max(0,sqrt(q)-A) >= sqrt(t); no floating-point square roots.
            q=d*d-2*A*d*w+A*A
            z=q-A*A-t
            if t==0 or (z>=0 and z*z>=4*A*A*t): ways|=8
            return ways
        def radial(d,f,i=0):
            if tests(d)&tests(f):
                counts[1]+=1
                counts[3]=max(counts[3],i)
                return True
            m=(d+f)/2
            if i>=32 or not (tests(d) and tests(f) and tests(m)):
                return False
            return radial(d,m,i+1) and radial(m,f,i+1)
        old=counts[:]
        # The lower envelope in need(d)-d^2 is piecewise affine.
        # Comparison of two concave functions at endpoints alone is invalid.
        cuts={Q(0),R}
        for v1,k1 in sites:
            for v2,k2 in sites:
                if v1!=v2:
                    t=(k1-k2)/(2*(v1-v2))
                    if 0<t<R: cuts.add(t)
        cuts=sorted(cuts)
        if need(R)<=(R-min(1,A*(1+w)))**2 and all(radial(i,j) for i,j in zip(cuts,cuts[1:])):
            counts[0]+=1
            counts[2]=max(depth,counts[2])
            return
        counts[:]=old
        must(depth<32)
        m=(x+w)/2
        angle(x,m,depth+1)
        angle(m,w,depth+1)
    angle(Q(-1),Q(1))
    return counts

def fallback():
    rows="""2900 0 160 43358 155403 42858 179084
3000 160 205 44022 153836 41433 176981
3200 205 250 42588 153151 39556 189352
3400 250 300 42288 153946 41449 183495
3700 300 310 48341 148660 48134 177749
3700 310 320 54822 142612 52587 191036
3700 320 340 52150 144793 47529 179434"""
    global R
    end=0
    for line in rows.splitlines():
        r,l,h,*p=map(int,line.split())
        must(end==l)
        R=Q(r,1000)
        counts=check_row(Q(l,1000),Q(h,1000),*[Q(v,100000) for v in p])
        print("Fallback PASS",R,Q(l,1000),Q(h,1000),counts[:2])
        end=h

if __name__=="__main__":fallback()
