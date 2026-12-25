# Brief 101, WS2. Chen's weight with free coefficients, at level x^{1/2}.
#
#   w(m) = 1 - lam * #{p | m : z <= p < y} - mu * #T_small(m) - nu * #T_large(m),
#
# with T_small and T_large the triple sets of ChenWeight.lean (chenTriplesSmall,
# chenTriplesLarge); Chen's weight is (lam, mu, nu) = (1/2, 1/2, 1).
#
# The constraint (our analysis, not from a source). chenWeight2_pos_length_le_two splits on
# a = #{p | m : z <= p < y} for m with Omega(m) >= 3 (no prime factor below z, no square of a
# prime in [z, y), N < z y^3):
#   a >= 2: w <= 1 - 2 lam            -> needs lam >= 1/2;
#   a = 1 : a small triple exists      -> w <= 1 - lam - mu, needs lam + mu >= 1;
#   a = 0 : a large triple exists      -> w <= 1 - nu, needs nu >= 1.
# Each case occurs with exactly the minimal count (a = 2 with no triple: m = p q r, r large;
# a = 1 with one small triple; a = 0 with one large triple), so the three inequalities are
# also necessary for "w > 0 implies Omega(m) <= 2" by this argument. Nonnegative coefficients
# keep w <= 1 (chenWeight2_le_two) and the signs of the sieve bounds (a lower bound for S1, upper
# bounds for the rest). The admissible region is lam >= 1/2, mu >= max(0, 1 - lam), nu >= 1.
#
# The margin of the weight, in the units of chenMarginGen:
#   M(lam, mu, nu) = f0(theta/alpha) - lam * S2 - (alpha/theta)(mu delta1 + nu delta2),
#   S2 = int_alpha^beta F0((theta - t)/alpha) dt/t.
# It decreases in each coefficient, so the optimum has nu = 1 and mu = max(0, 1 - lam); on
# lam in [1/2, 1] it is linear in lam, and lam > 1 only adds cost. So the supremum over the
# admissible region is the larger of the values at (1/2, 1/2, 1) (Chen's weight) and (1, 0, 1).
#
# RIGOROUS BY INTERVAL COMPUTATION: Msup(alpha, lam) bounds M from above over every theta' <= 1/2
# and every beta in [max((1 - alpha)/3, alpha), min(1/3, 1/2 - alpha)] (the numerology relaxed
# to alpha + 3 beta >= 1), on beta-cells, exactly as margin_interval.Mupper_allbeta.
# EVIDENCE: the float comparison of S2 with (alpha/theta) delta1.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from mpmath import iv, mpf, mp, nstr
import margin_interval as mi
import margin_evidence as ev

mp.dps = 60

def hi_(x): return mpf(iv.mpf(x).b._mpi_[1])

def Msup(al, lam, nb=40, n=200, th=mpf(1) / 2):
    """Upper bound of M(lam, 1 - lam, 1) over theta' <= th and all admissible beta."""
    al = mpf(al); lam = mpf(lam); mu = 1 - lam
    b0 = max((1 - al) / 3, al); top = min(mpf(1) / 3, th - al)
    if top <= b0: return None
    best = None
    for j in range(nb):
        bl = b0 + (top - b0) * j / nb; bh = b0 + (top - b0) * (j + 1) / nb
        S1 = mi.f0enc(th / al).b
        S2 = mi.S2enc(al, bl, th, n).a
        sw = iv.mpf(al) / th * (mu * mi.d1enc(al, bl, bh, n).a + mi.d2enc(bh, n).a)
        u = hi_(S1 - lam * S2 - sw.a)
        best = u if best is None or u > best else best
    return best

def compare(al, be, th=mpf('0.499')):
    """EVIDENCE: S2 against (alpha/theta) delta1; lam = 1/2 is optimal when S2 is larger."""
    al, be = mpf(al), mpf(be)
    S2 = 2 * ev.M(al, be, th)[2]
    return S2, al / th * ev.d1(al, be)

if __name__ == '__main__':
    print("Chen's weight with free coefficients: sup of the margin over beta and theta' <= 1/2")
    for a in ['0.15', '0.17', '0.2']:
        al = mpf(a)
        u_chen, u_one = Msup(al, mpf(1) / 2), Msup(al, 1)
        print(f"alpha = {a}: (1/2, 1/2, 1) margin <= {nstr(u_chen, 6)}; (1, 0, 1) margin <= {nstr(u_one, 6)}")
    print("Evidence: S2 against (alpha/theta) delta1 at the smallest admissible beta:")
    for a in ['0.125', '0.15', '0.17', '0.2']:
        al = mpf(a); be = (1 - al) / 3 + mpf('1e-6')
        S2, D = compare(al, be)
        print(f"   alpha = {a}: S2 = {nstr(S2, 5)}, (alpha/theta) delta1 = {nstr(D, 5)}")
    print("The threshold: the smallest alpha in steps of 1/1000 above 0.15 where both sups are negative")
    for k in range(150, 162):
        al = mpf(k) / 1000
        u1, u2 = Msup(al, mpf(1) / 2), Msup(al, 1)
        print(f"   alpha = {k}/1000: Chen {nstr(u1, 5)}, (1, 0, 1) {nstr(u2, 5)}", flush=True)
        if u1 < 0 and u2 < 0: break
