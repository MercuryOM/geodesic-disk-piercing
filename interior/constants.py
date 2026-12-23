"""Exact elementary inequality checks for both hand proofs. No trigonometric library."""
from fractions import Fraction as Q
from math import factorial
def test(t):
    if not t: raise ArithmeticError("false inequality")

def atan_sum(x,n): return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(n+1))
# Machin formula
lo=16*atan_sum(Q(1,5),9)-4*atan_sum(Q(1,239),4)
hi=16*atan_sum(Q(1,5),10)-4*atan_sum(Q(1,239),3)
test(Q(314159,100000)<lo<hi<Q(355,113))
def cos_sum(x,n):return sum((-1)**j*x**(2*j)/factorial(2*j) for j in range(n+1))
def below(deg):return cos_sum(hi*deg/180,9)
def above(deg):return cos_sum(lo*deg/180,10)

test(below(Q(97,2))>Q(53,80))
test(below(Q(332,5))>Q(2,5))
test(below(41)>Q(3,4) and below(22)>1-Q(5,64))
test(Q(45)/hi>Q(23,2))
for z,w in [(Q(5,16),22),(Q(1),41)]:
    test(180-Q(69,2)*z+w>Q(1851,10))
test(Q(25,4)*Q(3,4)*2/(Q(1,4)*(Q(21,4)-Q(1,2)))<9)
test((Q(25,2)/Q(21,4))**2*Q(3,4)/(1-Q(25,64))<9)
print("Circle inequalities OK")
# Two missed disks
test(below(75)>Q(1,4) and below(80)>Q(17,100) and below(65)>Q(83,200))

test(below(20)>Q(15,16))
test(below(20)>Q(1,1)-3*Q(1,40))
test(below(88)>Q(1,40))
test(below(74)>0 and above(74)/below(16)<Q(29,100))
test(above(35)+Q(29,100)*above(55)<1)
for l,u in [(0,10),(10,20),(20,30)]:
    test(1-(1-2*below(90-l))/Q(15,4)>above(55-u))
test(4*above(76)<1)
print("Two-miss and short-ray inequalities OK")


