"""Rational comparisons for the n >= 10^10 and n >= 10^12 draft variants."""
from fractions import Fraction as F
from math import isqrt, factorial, prod

def up(x):
    return F(-(-x.numerator * 10**18 // x.denominator),10**18)

def exp_hi(x):
    assert 0 <= x < 18
    return sum(x**i/factorial(i) for i in range(17)) + x**17/factorial(17)/(1-x/18)

def exp_lo(x):
    return sum(F(x**i,factorial(i)) for i in range(70))

def small(q,cut,n,r,coef):
    assert (1-r)**2+r**2 < q*q
    b=cut**2
    t=exp_hi(F(501,1000)*b)
    e=exp_hi(5*b/(4*q**4))-1
    assert t*e < 1
    K=t/(1-t*e)
    assert (K-1)/b+F(1,10**5)/(24*q**3)<coef
    Z,A,B=F(1),F(0),F(0)
    N=501
    for i in range(2,N):
        x=q**i
        Z=up(Z/(1-x))
        A+=up(i*x/(1-x))
        B+=up(i*i*x/(1-x)**2)
    x=q**N
    assert x/(1-q)/(1-x)<1
    Z /= (1-x/(1-q)/(1-x))
    A += x/(1-x)*(N/(1-q)+q/(1-q)**2)
    B += x/(1-x)**2*(N*N/(1-q)+2*N*q/(1-q)**2+q*(1+q)/(1-q)**3)
    error=coef*Z*(A*A+B)/n
    print("n, K, Z, A, B, error cap, product floor",n,*(float(i) for i in (K,Z,A,B,error,1-q*q)))
    return error

def weighted_tail():
    z=F(986,1000)
    # Upward rounding of z^i throughout and an exact product with small factors.
    p=F(1)
    x=z
    for j in range(2,1001):
        x=up(x*z)
        c=3 if j<16 else F(134,100)
        root_hi=F(isqrt(j*10**12)+1,10**6)
        p*=up(1+c*root_hi*x/(1-x)**2)
    # For j>1000, sqrt(j)<=j. Bound the tail of log by the sum of terms.
    rest=F(134,100)*x*z*(1001/(1-z)+z/(1-z)**2)/(1-x*z)**2
    assert rest<1
    assert p<exp_lo(F(549,10))**10
    assert exp_lo(F(1411,100000)) * z>1
    assert (F(27,1000)-F(1411,100000))*50000-550>94
    print("weighted product log <550; first exponent <-94; log tail <",float(rest))

def col(R,L):
    x=1/R
    U=prod(1/(1-x**j/(j+1)) for j in range(1,5))/(1-x**5/(6*(1-x)))
    base=R*(U/(1-x)-1)
    # b>=50. w_b <= 2^b and extra factor 2R(1+1/R)^2.
    correction=2*(R+1)**2*(2*x)**50/(1-2*x)
    lower=sum((R/(R+1))**j for j in range(2,L+2))
    assert lower>base+correction
    print("R, H lower, error upper, correction", *(float(y) for y in (R,lower,base+correction,correction)))

assert small(F(885,1000),F(1,2),10**10,F(1,8),15)<F(193,1000)
assert small(F(914,1000),F(2,5),10**12,F(1,11),F(44,10))<F(158,1000)
for r,den,beta,a in [(F(1,8),250,F(897,1000),F(108,1000)),(F(1,11),1000,F(919,1000),F(84,1000))]:
    u=(1-r)/(1-F(2,den))
    assert (1+u*u+(1-u)**2)/2 < beta
    assert exp_hi(a)*beta<1
assert exp_hi(F(1027,1000))<3
assert exp_hi(F(27,1000)+F(8,15))*F(3,4)<F(134,100)
assert exp_lo(12)>141500
assert (F(1415,1000)*12+F(257,100))/10**5 < F(196,10**6)
assert exp_lo(15)>1415000
assert (F(1415,1000)*15+F(257,100))/10**6 < F(24,10**6)
assert exp_lo(F(68,10))>895
assert (F(1415,1000)*F(68,10)+F(257,100))/632-F(42,1000)*F(498,1000)<-F(1,1000)
weighted_tail()
col(F(69,10),3)
col(F(59,10),5)
assert F(3,4)*F(98,99)*F(3,4)/2>F(1,4)
assert 1+F(1,4)+F(2,6)<2-F(3,8)
print("All rational comparisons passed.")

# Margins for the primary statement and monotone estimates in the text.
if not __debug__: raise RuntimeError("Do not run with -O")
assert F(10**5,10**5-1)/2 < F(501,1000)
a=F(885,1000)
assert exp_hi(F(501,4000))<F(1134,1000)
assert exp_hi(F(5,16)/a**4)-1<F(665,1000)
assert (1-F(193,1000)-a*a-F(2,10**4))>F(23,1000)
assert (1+F(875,992)**2+F(117,992)**2)*10**10/(10**10-2)/2<F(897,1000)
assert exp_lo(1)>F(27,10) and exp_hi(F(1))<F(272,100)
assert (F(272,100)**2 / 2)<4
assert exp_hi(F(1,10))*a<1
assert F(257,100)**2>F(2,3)*F(22,7)**2
assert F(257,100)/223 < F(12,1000)
# Comparison of all three tails with the claimed combined margins.
assert (1+1/F(1289,100000))/exp_lo(80) < F(1,10**6)
assert F(54,1000)*F(1,250) - F(196,10**6) == F(2,10**5)
assert F(1,50000)*10**10 - F(54,1000) > 150
assert 10**10 / exp_lo(150)<F(1,10**6)
assert (1+1/F(88,1000))/exp_lo(80)<F(1,10**6)
assert F(27,1000)-F(1411,100000)==F(1289,100000)
print("Primary margins and the tails passed.")
