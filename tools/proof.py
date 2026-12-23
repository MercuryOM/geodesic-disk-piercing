"""Exact certificate for the clearance theorem. Python 3.8+, standard library."""
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path
from functools import lru_cache

R=Q(21,4)
H=Q(147,200)
S=Q(17,5)
def must(cond):
    if not cond:
        raise ArithmeticError("invalid certificate")

def down_sqrt(t):
    must(t>=0)
    return Q(isqrt((t.numerator<<64)//t.denominator),1<<32)

def large_case():
    # cos(B), (sin(B/2))^2
    c=(1+(S*S-1)/(2*R))/S
    K=(1-c)/2
    must(0<c<1 and 0<1/S<=1-2*c*c)
    must(c>Q(1,2) and c>1/S)
    d=S-2*R/S
    must(0<d<1)
    for z in [0,d]:
        w=(z+(S*S-z*z)/(2*R))/S
        must(w*w <= K)
    v=(1-H)*S/2
    must(v*v<=K and v<c)
    # At z=1 use the R cap. Check convex-term bound separately.
    w=(1+(S*S-1)*(1-H)/4)/S
    must(w<=c)
    z=Q(19,50)
    w=(z+(S*S-z*z)*(1-H)/(2*(1+z)))/S
    must(w*w<=K and S*(S-z)*(1-H)<=2*(1+z))
    print("Angular estimates OK. cos(B) =",c)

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

def main():
    large_case()
    end=Q(0)
    na=nr=0
    print("h-range / angular leaves / radial leaves / max angular,radial depth")
    for line in Path(__file__).with_name('sites.txt').read_text().splitlines():
        l,h,*s=(Q(int(k),10000) for k in line.split())
        must(l==end)
        end=h
        aa,rr,i,j=check_row(l,h,*s)
        na+=aa
        nr+=rr
        print(l,h,aa,rr,i,j)
    must(end==H)
    print('PASS. Total:',na,nr)
if __name__=='__main__':
    main()



