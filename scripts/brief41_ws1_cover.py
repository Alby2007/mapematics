# Brief 41 Workstream 1: re-optimise the cutover with the mod-210 small range.
#
# Machinery identical to scripts/brief40_cover_study.py (proved refined-D
# surrogate, candidate-B remainder now PROVED as the refined error), with the
# small-range cost parametrised by (q, c0):
#   small-cost(a0) = (a0*l2hi)^2 / q + c0
# which is exactly the bound the Lean wrapper piSG_le_of_small_range uses.
#
# Output: data/brief41_ws1_covers.csv, printed report.

import csv, math

LO, HI = 0.6931471803, 0.6931471808

def Dlow(k):
    return (k*LO)**2/3 + (-0.2160)*(k*HI) + 2.8400 - 4*(0.5)**k

def Q6(x):
    return x**5/120 + 5*x**4/24 + 5*x**3/3 + 5*x**2 + 5*x + 1

def ecand(k):
    y = 2.0**(2*k)
    return y * Q6(2*k*HI)

def piece_parts(k, a, b):
    main = (b*HI)**2 / Dlow(k)
    div = ecand(k) * (b*HI)**2 / 2.0**a
    height = (2.0**k + 1) * (b*HI)**2 / 2.0**a
    return main, div, height

def cupper(k, a, b):
    m, d, h = piece_parts(k, a, b)
    return m + d + h

def best_piece(a, budget):
    best = None
    for k in range(7, 45):
        for b in range(a+1, 100):
            c = cupper(k, a, b)
            if c <= budget:
                if best is None or b > best[1]:
                    best = (k, b, c)
            else:
                break
    return best

def cover(a0, budget):
    a = a0
    pieces = []
    while a < 99:
        bp = best_piece(a, budget)
        if bp is None:
            return None
        pieces.append((bp[0], a, bp[1], bp[2]))
        a = bp[1]
    return pieces

def piece_cost(a0):
    lo_, hi_ = 40.0, 100.0
    for _ in range(60):
        mid = (lo_+hi_)/2
        if cover(a0, mid) is not None:
            hi_ = mid
        else:
            lo_ = mid
    return hi_

def small_cost(a0, q, c0):
    return (a0*HI)**2/q + c0

def sweep(q, c0, label):
    print(f"\n=== small range x/{q} + {c0} ({label}) ===")
    results = []
    for a0 in range(28, 48):
        pc = piece_cost(a0)
        sc = small_cost(a0, q, c0)
        total = max(pc, sc)
        results.append((total, a0, pc, sc))
    best = min(results)
    for total, a0, pc, sc in results:
        mark = " <-- best" if (total, a0, pc, sc) == best else ""
        print(f"a0={a0}: pieces {pc:.3f}  small {sc:.3f}  -> all-x {total:.3f}{mark}")
    print(f"BEST: all-x {best[0]:.3f} at cutover 2^{best[1]} "
          f"(pieces {best[2]:.3f}, small {best[3]:.3f})")
    return best

# primary: mod-210 proved bound
best14 = sweep(14, 79/14, "piSG_le_fourteenth_add, PROVED")
# comparison: the old decimated bound at its own best cutover
best10 = sweep(10, 6, "piSG_le_tenth_add, PROVED (Brief 40 comparison)")

# detailed cover at the best mod-210 cutover
a0 = best14[1]
pc = best14[2]
pieces = cover(a0, pc + 0.005)
rows = []
worst = None
for k, a, b, c in pieces:
    m, d, h = piece_parts(k, a, b)
    rows.append((k, a, b, c, m, d, h))
    if worst is None or c > worst[3]:
        worst = (k, a, b, c, m, d, h)
print(f"\ncover at cutover 2^{a0}, budget ~{pc:.3f}:")
for k, a, b, c, m, d, h in rows:
    print(f"  ({k}; {a}, {b}): {c:.3f}   main {m:.2f} div {d:.2f} height {h:.2f}")
print("worst piece:", worst[:4], "shares: main", round(worst[4]/worst[3],3),
      "div", round(worst[5]/worst[3],3), "height", round(worst[6]/worst[3],3))
out = open('data/brief41_ws1_covers.csv', 'w', newline='')
w = csv.writer(out)
w.writerow(["k","a","b","constant","main","div","height"])
for r in rows:
    w.writerow([r[0], r[1], r[2], f"{r[3]:.4f}", f"{r[4]:.4f}", f"{r[5]:.4f}", f"{r[6]:.4f}"])
out.close()

# best x >= 2^99 constant with the refined remainder (unchanged D)
print("\nx >= 2^99 cover (refined remainder, proved D), tail 28 at 2^160:")
def cost99(budget):
    a = 99
    while a < 160:
        bp = None
        for k in range(10, 60):
            for b in range(a+1, 161):
                c = cupper(k, a, b)
                if c <= budget:
                    if bp is None or b > bp[1]:
                        bp = (k, b, c)
                else:
                    break
        if bp is None:
            return None
        a = bp[1]
    return True
lo_, hi_ = 28.0, 40.0
for _ in range(60):
    mid = (lo_+hi_)/2
    if cost99(mid):
        hi_ = mid
    else:
        lo_ = mid
print("best x>=2^99 constant:", round(hi_, 3))

# reviewer's checkpoint
print("\nreviewer check: cutover 2^39 -> pieces", round(piece_cost(39), 3),
      " small", round(small_cost(39, 14, 79/14), 3),
      " all-x", round(max(piece_cost(39), small_cost(39, 14, 79/14)), 3))
