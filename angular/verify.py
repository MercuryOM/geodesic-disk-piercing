"""Exact interval verifier. All coordinates and parameters use 10^-6 units."""
from math import isqrt
from fractions import Fraction as Q
from pathlib import Path
N=10**6
def ck(b):
    if not b:raise ArithmeticError('invalid certificate')
def ceildiv(a,b):return -((-a)//b)
def validate(box,sites,short=False,limit=22):
    case,K,T,F,G=box
    ck(case in [1,2] and 250000<=K<T<=333334 and 0<=F<G<=N)
    ck(len(sites)==4 and max(x*x+y*y for x,y in sites)<=9*N*N and min(x*x+y*y for x,y in sites)<=N*N)
    # use upper bound for k and cos of direction angle with witness
    L=300000 if T<=294000 else 200000
    if case==1 and short:
        ck(F>=860000)
        A=ceildiv(56*N*N,34*F-6*N)
        Z=0
        H=N-(34*F-6*N)//56
    elif case==1:
        ck(F>=666666)
        A=ceildiv(N**3,2*K*F)
        Z=0
        H=N-2*K*F//N
    else:
        A=4*N
        Z=650000 if short else 800000
        H=587500 if short else 550000
    a0=isqrt(N*N-T*T)
    vf=isqrt(N*N-G*G)
    vg=isqrt(N*N-F*F)+1
    ha=isqrt(N*N-H*H)
    counts=[0,0,0,0]
    def ang(l,h,sign,level):
        b0=max(abs(l),abs(h));b1=min(abs(l),abs(h)) if h*l>0 else 0
        y0=isqrt(N*N-b0*b0);y1=isqrt(N*N-b1*b1)+1
        low,high=(y0,y1) if sign>0 else (-y1,-y0)
        dtop=min(N,ceildiv(max(h*G,h*F)+max(high*vf,high*vg),N))
        dbot=max(-N,(min(l*G,l*F)+min(low*vf,low*vg))//N)
        v=max(abs(dtop),abs(dbot))
        J=max(0,(a0*y0-max(h*K,h*T))//N,(isqrt(N*N-v*v)*ha-H*v)//N)
        r,b0,s0=(3400000,848048,529920) if short else (3860000,866025,500000)
        c=b0 if h<0 else b0+1
        top=N if h>=b0 else min(N,max(1,ceildiv(c*h+s0*y1,N)))
        R=r*N//top
        if l<0:R=min(R,N**3//(-T*l))
        # for T rounded above 1/3, clip at 3
        R=max(min(R,12*N),3*N)
        extra=case==1 and l>=650000 and h<=(N if short else 880000)
        threshold=650000 if short else 800000
        P=[((min(l*x,h*x)+min(low*y,high*y))//N,x*x+y*y) for x,y in sites]
        # radial parameter in scaled units
        def gap(d):
            return d*d+min(z-2*d*pr for pr,z in P)
        def line(d,q):
            t=d*d+min(z*q*q-2*d*q*pr for pr,z in P)
            mask=0
            if (N*N*q+d*J)**2>=N*N*t:mask|=1
            if d>=N*q and (d-N*q)**2>=t:mask|=2
            if min(N*d,N*N*q+d*L)**2>=N*N*t:mask|=4
            B=(A-Z)*q
            f=N*(d*d+(A*q)**2-B*B-t)-2*A*d*q*dtop
            if t==0 or (f>=0 and f*f>=4*B*B*t*N*N):mask|=8
            if extra and threshold*q<=d<=4*N*q and (d-threshold*q)**2>=t:mask|=16
            return mask
        def rad(d,q,u,f,b,w,level):
            if u&w:
                counts[1]+=1;counts[3]=max(counts[3],level)
                return True
            if not u or not w or level>=30:return False
            x=d+f;y=q+b
            # use midpoint for unequal denominators
            if q!=b:
                x=d*b+f*q;y=2*q*b
                from math import gcd
                r=gcd(x,y);x//=r;y//=r
            else:y=q*2
            z=line(x,y)
            return rad(d,q,u,x,y,z,level+1) and rad(x,y,z,f,b,w,level+1)
        D=min(N,ceildiv(A*(N+dtop),N)-Z)
        old=counts[:]
        if gap(R)<=(R-D)**2:
            # break at the actual switches of min_i, and at d=4
            pts=[(0,1),(R,1)]
            if extra and R>4*N:pts.append((4*N,1))
            for i,(u,a) in enumerate(P):
                for v,b in P[:i]:
                    q=2*(u-v);d=a-b
                    if q<0:q=-q;d=-d
                    if 0<d<R*q and all(a*q-2*d*u<=e*q-2*d*f for f,e in P):
                        pts.append((d,q))
            pts.sort(key=lambda pair:Q(*pair))
            prev=None
            for d,q in pts:
                info=(d,q,line(d,q))
                if prev and not rad(*prev,*info,0):break
                prev=info
            else:
                counts[0]+=1;counts[2]=max(counts[2],level)
                return True
        counts[:]=old
        if level>=limit or h-l<=1:return False
        m=(l+h)//2
        return ang(l,m,sign,level+1) and ang(m,h,sign,level+1)
    cuts=[-N,0,650000,880000,N]
    for sign in (1,-1):
        for l,h in zip(cuts,cuts[1:]):
            if not ang(l,h,sign,0):return None
    return counts
def replay(short,records):
    totals=[0,0]
    boxes=[]
    for line in records.splitlines():
        if not line.strip():continue
        case,K,T,F,G,*coords=map(int,line.split())
        ck(len(coords)==8)
        box=(case,K,T,F,G)
        counts=validate(box,list(zip(coords[::2],coords[1::2])),short)
        ck(counts is not None)
        totals[0]+=counts[0]
        totals[1]+=counts[1]
        boxes.append(box)
    kmin,kmax=(250000,258820) if short else (258819,333334)
    cuts=sorted({kmin,kmax}|{r for _,k,t,f,g in boxes for r in (k,t) if kmin<r<kmax})
    for k,t in zip(cuts,cuts[1:]):
        for case in [1,2]:
            if case==2:
                left=650000;end=N if short else 880000
            else:
                left=860000 if short else 2*k*N//(N-k)
                end=N
            for f,g in sorted((F,G) for ca,K,T,F,G in boxes if ca==case and K<=k and T>=t):
                if f<=left:left=max(left,g)
            ck(left>=end)
    print('PASS', 'narrow cap' if short else 'wide cap',len(boxes),totals)

if __name__=="__main__":
    base=Path(__file__).parent
    for short in (True,False):
        file='narrow.txt' if short else 'wide.txt'
        replay(short,(base/file).read_text(encoding='ascii'))
