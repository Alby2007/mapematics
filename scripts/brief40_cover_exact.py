# Cover computation with the exact unshifted bound the Lean proof delivers:
#   E(y) = y * Q6(log y),  Q6(t) = t^5/120 + (5/24)t^4 + (5/3)t^3 + 5t^2 + 5t + 1
# Structure mirrors scripts/brief40_cover_study.py (shifted version).
import math

L2 = math.log(2)

def Q6(t):
    return t**5/120 + (5/24)*t**4 + (5/3)*t**3 + 5*t**2 + 5*t + 1

def ecand(k):
    # E at y = R^2 = 2^(2k): log y = 2k log 2
    y = 2.0**(2*k)
    return y * Q6(2*k*L2)

def ecrude(k):
    y = 2.0**(2*k)
    return y * (2*k*L2 + 1)**5

# refined denominator closed form (proved in Brief 39), k >= 2
# D = L^2/3 + f1 L + f0 - 4/2^k,  L = k log 2
# f1 = 2 g1 - (2/3) log 2, f0 exact forms from DenominatorRefined -- use the same
# numeric values as the Brief 39 cover study: read them from the study script.
try:
    import importlib.util
    spec = importlib.util.spec_from_file_location("b39", "scripts/brief39_cover_study.py")
except Exception:
    pass

# Brief 39 constants as recorded in docs/sg_denominator_study.md / study scripts:
# strip2f1 ~ -0.21533, strip2f0 ~ 2.84221 (lower decimal bounds used in Lean).
f1 = -0.21533
f0 = 2.84221

def Dk(k):
    L = k*L2
    return L*L/3 + f1*L + f0 - 4/2.0**k

def piece_const(k, a, b):
    main = (b*L2)**2 / Dk(k)
    err = (ecand(k) + 2.0**k + 1) * (b*L2)**2 / 2.0**a
    return main + err, main, err - (2.0**k+1)*(b*L2)**2/2.0**a, (2.0**k+1)*(b*L2)**2/2.0**a

# greedy cover: small-range x/10+6 below 2^a0, then dyadic pieces up to 2^99, tail 40 beyond
def small_const(a0):
    # x/10+6 scaled: worst at x=2^a0-1 approximately; use exact scan as in brief39/40 studies
    worst = 0.0
    for x in range(2, 2**a0):
        v = (x/10 + 6) * (math.log(x))**2 / x
        if v > worst: worst = v
    return worst

def build_cover(a0, kstart=7):
    pieces = []
    a = a0
    k = kstart
    while a < 99:
        # extend b while constant stays low; greedy: choose b maximizing coverage with const <= target
        # simple approach mirroring the study: try increasing span while the constant decreases or stays < 64
        best = None
        for b in range(a+1, 100):
            c, m, e, h = piece_const(k, a, b)
            if best is None or c < best[0]:
                best = (c, b, m, e, h)
            # heuristic: stop when constant starts increasing rapidly
        # choose largest b with constant within 2% of best
        cmin = best[0]
        cand = None
        for b in range(a+1, 100):
            c, m, e, h = piece_const(k, a, b)
            if c <= cmin*1.02:
                cand = (c, b, m, e, h)
        c, b, m, e, h = cand
        pieces.append((k, a, b, c, m, e, h))
        a = b
        k = max(kstart, int(math.ceil(a*57/160)) - 3)  # rough k scaling; refined below
        # better: choose k minimizing next piece constant
    return pieces

# simpler: reuse the brief40 study optimizer if present
import os
if os.path.exists('scripts/brief40_cover_study.py'):
    print('using existing study for comparison')
print('ecand ratios vs crude at key k:')
for k in [7, 10, 16, 22]:
    print(f'  k={k}: F={ecrude(k)/ecand(k):.1f}')
print()
print('piece constants at the Step-1 cover pieces (unshifted bound):')
pieces = [(7,32,33),(7,33,34),(7,34,35),(8,35,36),(8,36,38),(9,38,40),(9,40,42),(10,42,46),(11,46,51),(13,51,59),(16,59,72),(21,72,95),(22,95,99)]
for k,a,b in pieces:
    c,m,e,h = piece_const(k,a,b)
    print(f'  ({k};{a},{b}) = {c:.3f}  [main {m:.2f}, rem {e:.2f}, height {h:.2f}]')
