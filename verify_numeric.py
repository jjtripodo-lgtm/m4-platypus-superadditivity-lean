#!/usr/bin/env python3
"""Independent exact-rational certificate for the numerical endpoints.
The decimal displays are enclosures converted to float only for printing."""
from fractions import Fraction as F
from math import factorial,isqrt
def atanh_log(x,n=24):
    assert 1<=x<=2
    t=(x-1)/(x+1)
    lo=2*sum((t**(2*j+1)/F(2*j+1) for j in range(n)),F(0))
    hi=lo+2*t**(2*n+1)/(F(2*n+1)*(1-t*t))
    return lo,hi
L2=atanh_log(F(2),24)
def log_bounds(x):
    k=0
    while x<1: x*=2; k+=1
    while x>2: x/=2; k-=1
    lo,hi=atanh_log(x)
    if k>=0: return lo-k*L2[1],hi-k*L2[0]
    return lo-k*L2[0],hi-k*L2[1]
def eta(x,y=None):
    if y is None:y=x
    if x==y==0:return F(0),F(0)
    assert 0<x<=y<=1
    lx=log_bounds(x)[0]; ly=log_bounds(y)[1]
    return -x*ly,-y*lx
def add(xs):
    xs=list(xs)
    assert all(x[0]<=x[1] for x in xs)
    return sum((x[0] for x in xs),F(0)),sum((x[1] for x in xs),F(0))
def sqrt_bound(x,prec=40):
    z=10**prec; a=isqrt(x.numerator*z*z//x.denominator)
    assert F(a*a,z*z)<=x<F((a+1)**2,z*z)
    return F(a,z),F(a+1,z)
def upper():
    # finite 512-projective-moment cost and exact AM-GM certificate
    d=F(1,3)-F(2,512*513*514)
    exp_lower=sum((d**j/F(factorial(j)) for j in range(9)),F())
    Ahi=F(1074796982,10**9); R=F(151213605,10**8)
    assert F(3,2)/exp_lower <= Ahi
    assert (R-Ahi)*R*R>=1
    assert log_bounds(R)[1]<F(596588,10**6)*L2[0]
    print("EXACT upper:",float(log_bounds(R)[1]/L2[0]),"< 0.596588")
def witness():
    a=F(465,1000);p=F(116,1000);s=F(267,1000)
    r=(1-a)/3; u=1-p/2;v=p/2
    B=[r*u,r*v]*3+[a*(1-s/2),a*s/2]
    m11=r*u+a*(1-s);m22=r*v+a*s/2
    off2=a*a*(1-s)*s/2
    root= sqrt_bound((m11-m22)**2+4*off2)
    ep=((m11+m22+root[0])/2,(m11+m22+root[1])/2)
    em=((m11+m22-root[1])/2,(m11+m22-root[0])/2)
    E=[ep,em]+[(x,x) for x in [r*u+a*s/2,r*v,r*u,r*v]]
    assert sum(B)==1
    assert m11+m22+sum(x[0] for x in E[2:])==1
    SB=add(eta(x) for x in B);SE=add(eta(*x) for x in E)
    lower=SB[0]-SE[1];upper=SB[1]-SE[0]
    assert lower<=upper
    assert lower>F(6039,10000)*L2[1]
    assert upper<L2[0]
    print("EXACT witness CI bits enclosure:",float(lower/L2[1]),float(upper/L2[0]))
    print("Receiver eigenvalues:",*[str(x) for x in B])
    print("Environment 2x2 diagonal and offdiag squared:",m11,m22,off2)
    print("Environment other eigenvalues:",*[str(x[0]) for x in E[2:]])
    print("EXACT difference 6039/10000 - 596588/1000000:",F(6039,10000)-F(596588,10**6))
if __name__=="__main__":
    upper();witness();print("ALL EXACT NUMERICAL CONTROL CHECKS PASS")

