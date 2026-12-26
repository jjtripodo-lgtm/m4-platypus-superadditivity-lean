#!/usr/bin/env python3
"""Exact independent physical witness reconstruction (SymPy; no floats)."""
from sympy import Matrix,zeros,Rational as Q,sqrt,simplify,eye,diag
from itertools import product
def V(a,b,e):
    if a==0: return sqrt(Q(1,3)) if b==e else 0
    return 1 if b==3 and a==e+1 else 0
def W(a,b,e):
    if a==0:return int(b==e==0)
    return sqrt(Q(1,2)) if b+e==1 else 0
Bcoords=list(product(range(4),range(2)))
Ecoords=[(0,0),(1,1),(1,0),(0,1),(2,0),(2,1)]
assert sorted(Ecoords)==list(product(range(3),range(2)))
Icoords=list(product(range(4),range(2)))
A=[]
for a,h in Icoords:
    A.append(Matrix([[V(a,b,e)*W(h,g,f) for e,f in Ecoords] for b,g in Bcoords]))
G=Matrix([[simplify((a.T*b).trace()) for b in A] for a in A])
assert G==eye(8)
assert all(W(a,b,e)==W(a,e,b) for a,b,e in product(range(2),repeat=3))
i0=Icoords.index((0,0));i1=Icoords.index((0,1))
i2=Icoords.index((1,0));i3=Icoords.index((2,1))
a=Q(465,1000);p=Q(116,1000);s=Q(267,1000)
vec=[A[i0],A[i1],sqrt(1-s)*A[i2]+sqrt(s)*A[i3]]
weights=[(1-a)*(1-p),(1-a)*p,a]
assert sum(weights)==1
B=sum((w*M*M.T for w,M in zip(weights,vec)),zeros(8)).applyfunc(simplify)
E=sum((w*M.T*M for w,M in zip(weights,vec)),zeros(6)).applyfunc(simplify)
r=(1-a)/3;u=1-p/2;v=p/2
Bexpect=diag(*([r*u,r*v]*3+[a*(1-s/2),a*s/2]))
Eexpect=diag(r*u+a*(1-s),r*v+a*s/2,r*u+a*s/2,r*v,r*u,r*v)
Eexpect[0,1]=Eexpect[1,0]=a*sqrt((1-s)*s/2)
assert B==Bexpect and (E-Eexpect).applyfunc(simplify)==zeros(6)
assert B.trace()==E.trace()==1
idle=vec[0].T*vec[0]; active=vec[2].T*vec[2]
comm=(idle*active-active*idle).applyfunc(simplify)
assert comm[0,1]==sqrt((1-s)*s/2)/3 and comm!=zeros(6)
print("EXACT literal product isometry Gram, half-damping symmetry, receiver/environment matrices, noncommuting preparation: PASS")

