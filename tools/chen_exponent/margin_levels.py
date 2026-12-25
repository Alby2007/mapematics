# Brief 96, WS2. The margin of the project's Chen weight with SEPARATE levels of
# distribution for the three sieve applications:
#   theta1: the lower sieve for S1 (sifting level z = x^alpha);
#   theta2: the upper sieve for the S2 pieces;
#   theta3: the upper sieve for the switched sums.
#   M(alpha, beta; t1, t2, t3) = f0(t1/alpha) - 1/2 int_alpha^beta F0((t2 - t)/alpha) dt/t
#                                - (alpha/t3) (delta1(alpha, beta)/2 + delta2(beta))
# With t1 = t2 = t3 = theta this is exactly Brief 94's M(alpha, beta, theta)
# (margin_evidence.M, margin_interval.Mlower).
#
# Validity of the closed forms used: f0 needs s = t1/alpha <= 6; F0 needs
# 1 <= u = (t2 - t)/alpha <= 5 on [alpha, beta] (so alpha + beta <= t2); the weight
# needs alpha + 3 beta > 1 and beta <= 1/3. Callers check these (`admissible`).
#
# Two kinds of output, labelled:
#   *_ev  : EVIDENCE (floating point, mpmath quad);
#   Mlow, Mup_allbeta : RIGOROUS BY INTERVAL COMPUTATION (mpmath.iv, outward rounding,
#           monotone Riemann enclosures), as in margin_interval.py.
# Nothing here is checked by Lean. The levels are hypotheses about inputs, not facts.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mpmath import mp, mpf, iv, quad
import margin_evidence as ev
import margin_interval as mi

def admissible(al, be, t1, t2, t3):
    al, be = mpf(al), mpf(be)
    return (al + 3*be > 1 and be <= mpf(1)/3 and al + be <= t2 and t1/al <= 6
            and (t2 - al)/al <= 5 and al < be)

def M_ev(al, be, t1, t2, t3):
    al, be, t1, t2, t3 = map(mpf, (al, be, t1, t2, t3))
    S1 = ev.f0(t1/al)
    S2 = quad(lambda t: ev.F0((t2 - t)/al)/t, [al, be])/2
    T = (al/t3)*(ev.d1(al, be)/2 + ev.d2(be))
    return S1 - S2 - T

def best_beta_ev(al, t1, t2, t3, nb=60):
    al = mpf(al); lo = (1 - al)/3 + mpf('1e-9'); best = None
    for k in range(nb + 1):
        be = lo + (mpf(1)/3 - lo)*k/nb
        if not admissible(al, be, t1, t2, t3): continue
        v = M_ev(al, be, t1, t2, t3)
        if best is None or v > best[1]: best = (be, v)
    return best

def Mlow(al, be, t1, t2, t3, n=400):
    """RIGOROUS lower bound of M(al, be; t1, t2, t3) at the given point."""
    al, be, t1, t2, t3 = map(mpf, (al, be, t1, t2, t3))
    assert admissible(al, be, t1, t2, t3)
    return (mi.f0enc(t1/al).a - mi.S2enc(al, be, t2, n).b/2
            - (iv.mpf(al)/t3*(mi.d1enc(al, be, be, n).b/2 + mi.d2enc(be, n).b)).b)

def Mup_allbeta(al, t1, t2, t3, nb=40, n=200):
    """RIGOROUS upper bound of M over all levels t1' <= t1, t2' <= t2, t3' <= t3 and all
    beta in [max((1-al)/3, al), min(1/3, t2-al)]. S1 increases with t1; S2 decreases with t2 and
    increases with beta; the switched term decreases with t3 and with beta (delta2) and
    delta1 is enclosed on each beta-cell. Returns None if no beta is admissible."""
    al, t1, t2, t3 = map(mpf, (al, t1, t2, t3))
    # For beta <= alpha the small-prime range [alpha, beta) is empty and the triple term
    # starts at alpha, so beta < alpha is the same weight as beta = alpha.
    b0 = max((1 - al)/3, al); top = min(mpf(1)/3, t2 - al)
    if top <= b0: return None
    best = None
    for j in range(nb):
        bl = b0 + (top - b0)*j/nb; bh = b0 + (top - b0)*(j + 1)/nb
        S1 = mi.f0enc(t1/al).b
        S2 = mi.S2enc(al, bl, t2, n).a
        T = (iv.mpf(al)/t3*(mi.d1enc(al, bl, bh, n).a/2 + mi.d2enc(bh, n).a)).a
        u = S1 - S2/2 - T
        best = u if best is None or u > best else best
    return best
