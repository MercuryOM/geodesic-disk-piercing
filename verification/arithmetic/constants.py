"""Exact bounds on selected delicate numerical statements in the manuscript.
The accompanying review supplies the monotonicity / reduction steps.
Only standard library is used. Numeric strings are rationals."""
from fractions import Fraction as Q
from math import isqrt,factorial
if not __debug__:raise RuntimeError("assertions required")
def q(s):return Q(str(s))
def low(x):
    k=10**24; y=Q(isqrt(int(x*k*k)),k)
    assert y*y<=x<(y+Q(1,k))**2
    return y
def up(x):return low(x)+Q(1,10**24)
# 10/11 term atan brackets at 1/5,1/239. Then sine via complementary cosine.
def atan(n,m):return sum(Q((-1)**k,(2*k+1)*n**(2*k+1)) for k in range(m))
a=16*atan(5,10)-4*atan(239,11); b=16*atan(5,11)-4*atan(239,10)
assert q('3.1415926')<a<b<q('3.1415927')
def cos(x,m):return sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(m))
def C(t):return cos(q(t)*b/180,10)
def U(t):return cos(q(t)*a/180,11)
def S(t):return C(90-q(t))
def V(t):return U(90-q(t))
# R1
for s in (Q(0),Q(5,16),Q(3,5),Q(1)):
    for rho in (q(2.5),q(2.8)):
        v=s/rho+(rho*rho-s*s)/(2*rho*min(4,Q(5,2)*(1+s)))
        if s<=Q(5,16):assert v<=rho/5
        if s<=Q(3,5):assert v<=q(.56)<C(55.9)
        assert v<=q(.6625)<q(.6626)<C(48.5)
assert C(22)>1-Q(5,64) and C(32)>1-Q(10,64)
assert 4*V(34.5)<q(2.5)*S(83)
assert 4*C(34.5)-Q(56,45)*U(60)>2
assert q(2.8)*C(78)+4*(1-U(27))>q(1.018)
assert -q(.011)<4*S(27)-Q(28,15)*V(78)
assert 4*V(27)-Q(28,15)*S(78)<q(.011)
assert q(2.8)*C(62.05)>q(1.25) and q(2.8)*V(62.05)<q(2.5)
assert 2*S(55.9)*C(62.05)>U(55.9)*V(62.05)
assert q(27.1)*b/180<q(.48) and 2-q(.48)**2/6>q(1.93)
assert 4*q(.25)*(q(1.93)-q(.175))>q(1.25)**2
assert q(2.8)*C(68.2)>1
for phi,s0 in [(53,q(.78)),(51,q(.87))]:
    for rho in [q(2.5),q(2.8)]:
        assert 16+rho*rho-8*rho*C(phi)<(4-s0)**2
assert (q(2.8)-Q(5,16))/8<q(.311)<C(71.1)
assert C(62.05)>q(.46) and C(51)>q(.62)
assert C(78)>q(.311)-Q(5,16)*q(1.46)/q(3.8)
assert (q(2.8)-q(.87))/8-Q(5,16)*q(1.62)/q(3.8)<q(.109)<C(83)
assert C(73.1)>(q(2.8)-q(.78))/8 and C(75.6)>(q(2.8)-q(.87))/8
print("Appendix A fixed-angle comparisons and endpoint arithmetic: PASS")
# R3
assert 2/(1+low(Q(3,4)))<Q(16,15)**2
v=q(6.3)*(up(15)/10-low(21)/20)
p=Q(3,4)*low(1-q(.292)**2)+low(15)*q(.292)/4
assert v<q(.997) and p>q(1.00004) and low(1-q(.292)**2)>q(.956)
print("Layout F: upper bound for product, lower bound at Y=.292",float(v),float(p))
# R4 sections 3 and 8. Radicals always enter monotone one-sided bounds.
for D,R,Rmin,level in [(Q(100,87),q(3.2),low(2),[q(1.91),q(2.233)]),
                       (Q(4,3),Q(4),q(3.2),[q(2.224),q(2.572)])]:
    c=Q(9831,10169); s=Q(2600,10169)
    assert c*c+s*s==1
    X=(1-D)*c+s*low(2*D-1); Y=(D-1)*s+c*low(2*D-1)
    assert 0<X<X+q('1e-22')<q(.15) and q(1.13)<Y<Y+q('1e-22')<q(1.34)
    assert low(D**2-1)>q(.56)
    for x,f in zip([1,Q(1,2)],level):
        y=Y+low(D**2-(x-X)**2)
        assert y>f>up(R-1)+up(R)*(q(.235)+q(.345)*(1-x))
        if x==Q(1,2):assert f*f>Q(3,2)*R
        print('R4 F(x) lower estimate',D,x,float(y))
    assert R/5<=D-Q(1,2)
    Y2=q(2.4)*D-q(1.44)
    for r in (Rmin,R):
        assert max(up(r-1)-low(Y2),up(Y2)-low(r-1))<low(q(.4)*D-q(.04))
assert (1+low(Q(3,4)))**2>Q(3,2)*Q(25,11)
assert up(q(.56))-low(q(.44))<q(.086)
assert q(.76)<low(q(.96))*low(8)
assert 1-low(q(.99))<q(.0051) and q(.086)+q(.0051)/low(2)<q(.09)
assert q(.44)-q(.056)*Q(25,11)<q(.32) and q(.44)-q(.056)*4>0
assert up(Q(14,11))-low(q(.96))<q(.6) and up(q(.96))-low(low(2)-1)<q(.6)
# R4 section 4
h=up(Q(1,2));l=low(Q(1,2))
assert (up(2)-q(.708))*h+q(.44)*h**3<l
assert q(.708)>h and q(.708)-q(1.32)/2>0 and h*(q(.708)-q(.22))<q(.346)
assert up(3)+2*q(.346)<low(6) and q(.346)<(low(3)-1)/up(2)
assert up(Q(5,4))+h<2 and q(.66)**2<Q(7,16)
assert q(.56)<=q(.4)*low(2) and low(Q(15,16))+q(.66)*low(2)*q(.56)>q(1.25)
for t,A,B,C0,H in [(q(.52),q(.235),-q(.708),q(.345),h),(q(.36),q(.049),-q(.172),Q(0),q(.4))]:
    def tan(x):return A+B*t+C0*t*t+q(.44)*t**3+(x-t)*(B+2*C0*t+q(1.32)*t*t)
    assert min(tan(0),tan(H))>0
    print('tangent lower bound',t,float(min(tan(0),tan(H))))
for s in [0,Q(1,2)]:assert q(.88)-q(.44)*s>(q(.93)-q(.28)*s)**2
assert q(.93)-q(.708)>q(.086)/q(.4)
assert q(.44)-q(.01)/2>q(.65)**2 and q(1.415)>up(2)
def ee(z):return (q(.65)-q(1.415)*z)**2/2
assert ee(q(.15))<q(.1) and max(z*z+ee(z) for z in [q(.2),q(.4)])<q(.17)
assert q(.88)-q(.44)*q(.17)>q(.895)**2
assert q(.895)*low(q(.1))>q(.09)+q(.708)*q(.15)
assert q(.94)**2+q(.34)**2<1
assert q(.895)*q(.34)*q(.65)/up(2)>q(.139)
assert q(.895)*(q(.94)-q(.34)*q(1.415)/low(2))>q(.536)
# R4 sections 5 and 6
for x,d,c,g in [(q(.5),q(.8),q(1.555),q(1.21)),(q(.25),q(1.15),q(1.68),q(1.11))]:
    assert up(d/2-d*d/16)+up(1+d/2-(1+d/2)**2/4)<c
    for r in [Q(1,4),Q(1,2)]:
        t=c-(r-Q(1,4))/2
        assert (1+x)*t/2+(1-x)*r/(2*t)<g
    assert g*g<(q(1.5) if x==q(.5) else q(1.25))
    assert up(2*d)<low(q(1.25))+low(q(.8)*(d-q(.75)))
for R in (Q(2),Q(4)):
    assert q(1.15)*(2*R-q(1.15))>(R/2+q(.75))**2
    assert 2*R-q(1.15)-q(1.25)>=q(.8)*R
for ell,R in [(Q(2),q(3.8)),(q(2.1),Q(4))]:
    assert R*R*(2-2*low(1-1/ell**2))<=4
    for C0 in [Q(0),Q(1,2)]:
        assert 1+(ell**2-1)*(1-C0)/4<=ell*(1-q(.30)*C0)<=ell*low(1-C0*C0)
assert q(1.15)*(2*q(3.8)-q(1.15))>q(2.05)**2
print("Appendix B selected local constant checks: PASS")
