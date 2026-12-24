# RIGOROUS ENCLOSURES by interval arithmetic (mpmath.iv, outward rounding) and
# monotone Riemann bounds. Every integral is enclosed piecewise using monotone factors.
from mpmath import iv, mpf
iv.dps = 30
def L(x): return iv.log(x)
def lo(x): return iv.mpf(x).a
def hi(x): return iv.mpf(x).b
# I(s)=int_2^{s-1} log(t-1)/t, integrand increasing on [2,4] (t/(t-1) > log(t-1) there).
NI = 400
_Icache = {}
def Ienc(s):   # enclosure of I(s) for s in [3,5], s a rational/mpf point
    s = mpf(s)
    if s <= 3: return iv.mpf(0)
    if s in _Icache: return _Icache[s]
    a, b = iv.mpf(2), iv.mpf(s) - 1
    h = (b - a)/NI; low = iv.mpf(0); up = iv.mpf(0)
    for k in range(NI):
        t0 = a + h*k; t1 = a + h*(k+1)
        low += h*L(t0-1)/t0; up += h*L(t1-1)/t1
    r = iv.mpf([lo(low), hi(up)]); _Icache[s] = r; return r
def F0box(u0, u1):  # enclosure of F0(u) for u in [u0,u1], 0<u0, u1<=5: (1+I(max(u,3)))/u
    Ia = Ienc(max(mpf(u0), 3)); Ib = Ienc(max(mpf(u1), 3))
    return iv.mpf([lo((1+Ia)/u1), hi((1+Ib)/u0)])
def f0enc(s, n=200):   # lower-sieve function, s in (2,6]
    s = mpf(s)
    if s <= 2: return iv.mpf(0)
    if s <= 4: return L(iv.mpf(s)-1)/s
    a, b = mpf(3), s - 1; h = (b-a)/n; low = iv.mpf(0); up = iv.mpf(0)
    for k in range(n):
        t0 = a + h*k; t1 = a + h*(k+1)
        low += iv.mpf(h)*Ienc(t0)/t1; up += iv.mpf(h)*Ienc(t1)/t0
    return iv.mpf([lo((L(iv.mpf(s)-1)+low)/s), hi((L(iv.mpf(s)-1)+up)/s)])
def S2enc(al, be, th, n):  # int_al^be F0((th-t)/al)/t dt
    al, be, th = mpf(al), mpf(be), mpf(th); h = (be-al)/n; low = up = iv.mpf(0)
    for k in range(n):
        t0 = al + h*k; t1 = al + h*(k+1)
        F = F0box((th-t1)/al, (th-t0)/al)
        low += iv.mpf(h)*F.a/t1; up += iv.mpf(h)*F.b/t0
    return iv.mpf([lo(low), hi(up)])
def d1enc(al, b_in, b_out, n):  # int_{a in [al,b_in]} (1/(1-a)) log((1-a-b_out)/b_out)/a ; b_out>=b_in
    al, b_in, b_out = mpf(al), mpf(b_in), mpf(b_out); h = (b_in-al)/n; low = up = iv.mpf(0)
    for k in range(n):
        a0 = al + h*k; a1 = al + h*(k+1)
        g_lo = (1/(1-iv.mpf(a0)))*L((1-iv.mpf(a1)-b_out)/b_out)/a1
        g_hi = (1/(1-iv.mpf(a1)))*L((1-iv.mpf(a0)-b_out)/b_out)/a0
        low += iv.mpf(h)*g_lo; up += iv.mpf(h)*g_hi
    return iv.mpf([lo(low), hi(up)])
def d2enc(be, n):  # int_be^{1/3} (1/(1-a)) log((1-2a)/a)/a
    be = mpf(be); top = mpf(1)/3; h = (top-be)/n; low = up = iv.mpf(0)
    for k in range(n):
        a0 = be + h*k; a1 = be + h*(k+1)
        g_lo = (1/(1-iv.mpf(a0)))*L((1-2*iv.mpf(a1))/a1)/a1
        g_hi = (1/(1-iv.mpf(a1)))*L((1-2*iv.mpf(a0))/a0)/a0
        low += iv.mpf(h)*g_lo; up += iv.mpf(h)*g_hi
    return iv.mpf([lo(low) if lo(low) > 0 else 0, hi(up)])
def Mlower(al, be, th, n=400):
    al, be, th = mpf(al), mpf(be), mpf(th)
    v = f0enc(th/al).a - S2enc(al, be, th, n).b/2 - (iv.mpf(al)/th*(d1enc(al, be, be, n).b/2 + d2enc(be, n).b)).b
    return v
def Mupper_allbeta(al, th=mpf(1)/2, nb=40, n=200):
    """upper bound of M(al,beta,theta') over theta'<=th and all beta in [(1-al)/3, 1/3]."""
    al = mpf(al); b0 = (1-al)/3; top = mpf(1)/3; best = None
    for j in range(nb):
        bl = b0 + (top-b0)*j/nb; bh = b0 + (top-b0)*(j+1)/nb
        S1 = f0enc(th/al).b
        S2 = S2enc(al, bl, th, n).a          # S2 increasing in beta, decreasing in theta: th upper ok
        T = (iv.mpf(al)/th*(d1enc(al, bl, bh, n).a/2 + d2enc(bh, n).a)).a   # alpha/theta decreasing in theta
        u = S1 - S2/2 - T
        best = u if best is None or u > best else best
    return best
