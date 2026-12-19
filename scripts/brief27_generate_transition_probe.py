#!/usr/bin/env python3
"""Generate the large transition-certificate algebra in Lean syntax."""
import sympy as sp
from pathlib import Path

q,k,s,t=sp.symbols('q k s t')

def S(l):
    return (2*l**3+3*l**2+l+1)/((l**2-l+1)*(4*l**2+2*l+1))

def A(q,k):
    phi6=q**2-q+1; phi10=q**4-q**3+q**2-q+1
    return (4*k**2*q**2*phi6+(2*k*q+1)*phi10)/((4*k**2*q**2+2*k*q+1)*phi10)

def lean_poly(poly):
    P=sp.Poly(poly,s,t)
    terms=[]
    for (es,et),c in sorted(P.terms(), reverse=True):
        parts=[]
        if c != 1 or (es==0 and et==0):
            parts.append(str(c))
        if es:
            parts.append('ss' if es==1 else f'ss ^ {es}')
        if et:
            parts.append('tt' if et==1 else f'tt ^ {et}')
        if not parts:
            parts.append('1')
        terms.append(' * '.join(parts))
    return ' +\n        '.join(terms)

def data(kind):
    if kind=='suff':
        e=k*q-2*(k**2-1)
        qexpr=3*k+s
    else:
        e=k*q-2*k**2+3
        qexpr=4*k**3+s
    D=sp.together(S(e)-A(q,k))
    num,den=D.as_numer_denom()
    target=num if kind=='suff' else -num
    qexpr=qexpr.subs(k,t+2)
    poly=sp.expand(target.subs({k:t+2,q:qexpr}))
    return poly

for kind in ['suff','nec']:
    poly=data(kind)
    P=sp.Poly(poly,s,t)
    print(kind,len(P.terms()),min(P.coeffs()),P.total_degree())
    print(lean_poly(poly)[:500])
