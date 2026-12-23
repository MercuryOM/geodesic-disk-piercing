"""Independent exact-rational replay of the saved positions, no compiled code.
Run with python -B replay.py, leaving assertions enabled.
"""
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
from collections import defaultdict,Counter
assert __debug__
def down(x):
    assert x>=0
    return F(isqrt((x.numerator*10**30)//x.denominator),10**15)
def up(x):
    return down(x)+F(1,10**15)
def rb(x):
    return F(x,10**9)
counts=Counter()
def check(r,R,j,k,H,x,y,D):
    assert 0<=j<k<=rb(707106782)
    cl,ch=1-2*k*k,1-2*j*j
    if R*(1+3*ch)<=4 or r*(1-ch)>=F(9,5):
        counts['analytic']+=1
        return
    assert cl>0
    # sin j, cos j, with j denoting the actual angle inside the proof.
    bl,bh=2*j*down(1-j*j),2*k*up(1-k*k)
    h=x*x+y*y
    assert x>=0 and y>0 and 1<h<r*r and h<=(2+x)**2 and y*cl>=x*bh
    assert x>=1 or (y>=R*bh and x+r*(1-ch)>=1) or 2*r*(x*cl+y*bl-1)>=h-1
    vl=(y*down(h-1)-x)/h
    wh=(x*up(h-1)+y)/h
    assert R*(ch*(1-vl)+bh*wh)<=2
    s,S=down(h),up(h)
    c,f=x/s,y/s
    P=R*min(1,c*ch+f*bh)
    def div(d):
        K=2*(d+R-1)
        a,b=2*P-S,2*P-s
        # square only after checking the sign of the residual
        right=R*R+(R-1)*(2*d+R-1)-a*P
        return K>=max(abs(a),abs(b)) and (K*K-max(a*a,b*b))*(R*R-P*P)>=max(0,right)**2
    if div(min(r,1/(1-H))):
        counts['quadratic']+=1
        return
    lines=[((1-c)/(S-1)-c,(1-c)/(S-1)),((1-S)/S,1/S)]
    # Larger T gives a weaker slope and does not underestimate the transition.
    T=((S-1+R)**2-R*R)/(2*(S-1+R-P))
    if T<=s:
        m=s-T if T<=P else 1+down(R*R-P*P)-R
        lines.append((m/T,1/T))
    u0=max(a for a,b in lines)
    assert u0>=0
    if u0>1:
        counts['angle empty']+=1
        return
    assert div(r) or any(2*r*a>=S and b*s>=1 for a,b in lines)
    if D<R:
        assert D>0 and div(D)
    else:
        assert D>=R
    counts['angular']+=1
    def rect(l,u,t,z,n=0):
        counts['subboxes']+=1
        z=min(z,*((u-a)/b for a,b in lines if b>0))
        if z<t:return
        v,V=down(1-u*u),up(1-l*l)
        xl=x*l/S-f*V
        xh=c*u-y*v/S
        yl=(y*l+x*v)/S
        yh=(y*u+x*V)/s
        B=1-max(H,xl,-xh)
        proj=min(1,max(cl*xh,ch*xh)+bh*yh)
        B=min(B,2*(R*(1+proj)-1-t)/(2*r-1-z))
        if B<=0 or 1+t>=(D+t)*B:return
        if yl*(1+t)>=R*bh*B:
            al,ah=r*cl,R*ch
            den=r*r-max((al-1-z)**2,(ah-1-t)**2)
            if den>0:B=min(B,2*max(0,ah-1-t+max(r*proj,R*proj))*(1+z)/den)
        if B<=0 or 1+t>=(D+t)*B:return
        if all(2*(s*l-a)*(1+a)>=(h-a*a)*B for a in (t,z)):return
        assert n<40,(r,j,l,u,t,z)
        if u-l>=z-t:
            mid=(l+u)/2
            rect(l,mid,t,z,n+1)
            rect(mid,u,t,z,n+1)
        else:
            mid=(t+z)/2
            rect(l,u,t,mid,n+1)
            rect(l,u,mid,z,n+1)
    rect(u0,F(1),F(0),F(1))

def main():
    rows=Path(__file__).with_name('leaves.txt').read_text().splitlines()
    levels={1400:0}
    for line in Path(__file__).with_name('certified.txt').read_text().splitlines():
        r,l,h=map(int,line.split()[:3])
        assert r%10==h%10==0
        levels[r//10]=h//10
    levels[4000]=None
    tiles=defaultdict(list)
    for idx,line in enumerate(rows,1):
        args=tuple(map(int,line.split()))
        a,b,j,k,h,*_=args
        low=max(r for r in levels if r*10**6<=a)
        assert a<b<=min(r for r in levels if r>low)*10**6
        assert levels[low]*10**6==h
        tiles[low].append((a,b,j,k))
        try:check(*map(rb,args))
        except Exception:
            print('failed at line',idx,line,flush=True)
            raise
    # Sweep strips of constant endpoint order independently of the search tree.
    for low,high in zip(sorted(levels),sorted(levels)[1:]):
        t=tiles[low]
        cuts=sorted({a for a,b,j,k in t}|{b for a,b,j,k in t})
        assert cuts[0]==low*10**6 and cuts[-1]==high*10**6
        for p,q in zip(cuts,cuts[1:]):
            end=0
            for l,u in sorted((j,k) for a,b,j,k in t if a<=p and q<=b):
                assert l==end
                end=u
            assert end==707106782
    print('PASS',len(rows),'tiles, exact coverage and inequalities',dict(counts))
if __name__=='__main__':main()

