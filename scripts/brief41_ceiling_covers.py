# Brief 41 Step 2.1, part 2: ceiling covers with exact minorant values.
#
# Uses exact per-k denominator values from data/brief41_ladder.csv for k <= 24
# (sgHsum, T2..T64, D_exact) and the proved refined form beyond.  Small range
# x/14 + 79/14, refined remainder, as in Workstream 1.  This answers:
# what would each minorant level deliver if it were fully captured?

import csv, math

LO, HI = 0.6931471803, 0.6931471808

# read exact tables
rows = {}
with open('data/brief41_ladder.csv') as f:
    for r in csv.DictReader(f):
        rows[int(r['k'])] = r

def Q6(x):
    return x**5/120 + 5*x**4/24 + 5*x**3/3 + 5*x**2 + 5*x + 1

def ecand(k):
    return 2.0**(2*k) * Q6(2*k*HI)

def Dproved(k):
    # surrogate lower form used in Lean instances
    return (k*LO)**2/3 + (-0.2160)*(k*HI) + 2.8400 - 4*(0.5)**k

def exactval(k, col):
    if k <= 24:
        return float(rows[k][col])
    # beyond the table: scale the last exact value by the quadratic growth
    # ratio against the proved form (conservative: use proved form, always below)
    return Dproved(k)

def make_dfun(col):
    def f(k):
        return exactval(k, col)
    return f

def cupper(k, a, b, dfun):
    D = dfun(k)
    main = (b*HI)**2 / D
    rest = (ecand(k) + 2.0**k + 1) * (b*HI)**2 / 2.0**a
    return main + rest

def best_piece(a, budget, dfun):
    best = None
    for k in range(7, 45):
        for b in range(a+1, 100):
            c = cupper(k, a, b, dfun)
            if c <= budget:
                if best is None or b > best[1]:
                    best = (k, b, c)
            else:
                break
    return best

def cover(a0, budget, dfun):
    a = a0
    pieces = []
    while a < 99:
        bp = best_piece(a, budget, dfun)
        if bp is None:
            return None
        pieces.append((bp[0], a, bp[1], bp[2]))
        a = bp[1]
    return pieces

def piece_cost(a0, dfun):
    lo_, hi_ = 20.0, 100.0
    for _ in range(60):
        mid = (lo_+hi_)/2
        if cover(a0, mid, dfun) is not None:
            hi_ = mid
        else:
            lo_ = mid
    return hi_

def small_cost(a0):
    return (a0*HI)**2/14 + 79/14

print(f"{'minorant':>10} {'best a0':>8} {'pieces':>8} {'small':>7} {'all-x':>8}")
for col, label in [('sgHsum','sgHsum'), ('T2','T(2)'), ('T4','T(4)'), ('T8','T(8)'),
                   ('T16','T(16)'), ('T64','T(64)'), ('D_exact','D_exact')]:
    dfun = make_dfun(col)
    best = None
    for a0 in range(28, 48):
        pc = piece_cost(a0, dfun)
        sc = small_cost(a0)
        tot = max(pc, sc)
        if best is None or tot < best[0]:
            best = (tot, a0, pc, sc)
    print(f"{label:>10} {best[1]:>8} {best[2]:>8.3f} {best[3]:>7.2f} {best[0]:>8.3f}")

# detail: the sgHsum cover at its best cutover (reviewer: 50.1 at 2^36)
print("\nsgHsum-exact detail:")
dfun = make_dfun('sgHsum')
for a0 in range(33, 40):
    pc = piece_cost(a0, dfun)
    print(f"  a0={a0}: pieces {pc:.3f} small {small_cost(a0):.2f} -> {max(pc, small_cost(a0)):.3f}")

# check: cover detail for T8 and D_exact at their optima
for col in ['T8', 'T64', 'D_exact']:
    dfun = make_dfun(col)
    best = None
    for a0 in range(28, 48):
        pc = piece_cost(a0, dfun)
        tot = max(pc, small_cost(a0))
        if best is None or tot < best[0]:
            best = (tot, a0, pc)
    pieces = cover(best[1], best[2] + 0.005, dfun)
    print(f"\n{col} cover at a0={best[1]}, worst pieces:")
    for k, a, b, c in pieces[:6]:
        print(f"  ({k};{a},{b}) {c:.2f}")
