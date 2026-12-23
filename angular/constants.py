from fractions import Fraction as F
from math import factorial, isqrt
def ck(ok):
    if not ok:raise ArithmeticError("constant check")
def at(x,n):return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n+1))
lo=16*at(F(1,5),9)-4*at(F(1,239),4)
hi=16*at(F(1,5),10)-4*at(F(1,239),3)
def cs(x,n):return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(n+1))
def c(x):return cs(lo*x/180,10)
def b(x):return cs(hi*x/180,9)
def up(x):return F(isqrt(x*10**24)+1,10**12)
def low(x):return up(x)-F(1,10**12)
ck(b(75)>F(258819,10**6) and c(75)<F(258820,10**6) and c(75)*F(386,100)<1)
for t,w,y in [(30,866025,500000),(32,848048,529920)]:
    ck(w<10**6*b(t) and 10**6*c(t)<w+1)
    ck(10**6*c(90-t)<y or t==30) # sin(30 deg)=1/2 exactly
g=F(117,2)
m=-F(7,8)*c(g)+low(15)/8*b(90-g) # -cos(g+2 asin(1/4))
ck(2*b(g)+m>1)
ck((up(15)*c(g)-b(90-g))*F(17,20)<1)
ck((c(g)-m)*F(17,5)<2)
ck(4*(c(g)-F(1,4))<2)
R=F(17,5)
ck(4-2*R+R*up(2)*up(3)/3<0)
ck(R**2>F(4,3)*F(12,5)**2)
ck(2*R-1>F(15,16)*F(12,5)**2)
ck(F(1,4)*(1-1/R)+(1-F(1,4)**2)*F(12,5)/(2*R)+(1-1/(2*R))/F(12,5)==F(44,51)>F(86,100))
ck(b(F(165,2))>F(13,100))
print("Constants PASS")
