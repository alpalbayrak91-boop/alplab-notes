if not __debug__: raise RuntimeError("Assertions required")
"""Rational bounds for the long row and long column estimates."""
from fractions import Fraction as F
from math import prod
def U(z):
    assert F(0)<z<F(1)
    tail=z**4/(5*(1-z))
    assert tail<1
    return prod(1/(1-z**d/(d+1)) for d in range(1,4))/(1-tail)
z = F(1,3)
row = U(z)/(1-z)-1
print('row',row,float(row))
assert row<F(8938,10000)
for R,last in [(F(13,2),4),(F(5),6),(F(63,10),4),(F(59,10),6),(F(699,100),4)]:
    z=1/R
    normal=(U(z)/(1-z)-1)/z
    tail=2*(1+z)**2/z**2*(2*z)**10/(1-2*z)
    main=sum((1+z)**(-h) for h in range(2,last+1))
    print('column R',R,'lower H',float(main),'upper normal',float(normal),'upper tail',float(tail),'margin',float(main-normal-tail))
    assert main>normal+tail
    if R==F(13,2):
        assert main>F(1966,1000) and normal<F(1897,1000) and tail<F(2,1000)
    if R==5:
        assert main>F(2492,1000) and normal<F(2056,1000) and tail<F(13,1000)
    if R==F(63,10):
        assert main>F(1942,1000) and normal<F(1913,1000) and tail<F(2,1000)
assert __debug__
B5=U(F(1,5))*F(5,4)
assert B5<F(1412,1000)
assert (2-B5)*F(7,4)>1
for i in range(1,201):
    k=i+1
    n=max(216,8*k)
    assert 6*i+55+F(60,i)<=n
print("Strict row margin",float((2-B5)*F(7,4)-1))
