# Brief 39 numerical feasibility study, part 2: fits, covers, attribution,
# error-term sensitivity.
#
# Reads data/brief39_denominator_tables.csv (from brief39_denominator.rs).
# Writes data/brief39_fits.csv, data/brief39_covers.csv,
# data/brief39_attribution.csv, data/brief39_error_sensitivity.csv.
#
# Nothing here is a proved bound.  Closed forms are labelled numerical or
# asymptotic; "proved" is reserved for Step 2.

import csv, math

l2 = math.log(2)
LO, HI = 0.6931471803, 0.6931471808  # the rational bounds on log 2 used in Lean

rows = list(csv.DictReader(open('data/brief39_denominator_tables.csv')))
K = [int(r['k']) for r in rows]
H = {c: [float(r[c]) for r in rows] for c in ['HA', 'HB', 'HC', 'D_exact', 'sgHsum']}

# ---------- asymptotic coefficient estimates (information only) ----------
def asymptotic_c2(vals):
    xs = [1.0 / (k * l2) for k in K[16:25]]
    ys = [vals[k] / (k * l2) ** 2 for k in K[16:25]]
    n = len(xs)
    sx, sy = sum(xs), sum(ys)
    sxx = sum(x * x for x in xs)
    sxy = sum(x * y for x, y in zip(xs, ys))
    b = (n * sxy - sx * sy) / (n * sxx - sx * sx)
    return (sy - b * sx) / n, b

est = {c: asymptotic_c2(H[c]) for c in ['HA', 'HB', 'HC', 'D_exact']}

# ---------- candidate closed forms (status: numerical) ----------
# A is exact at 2,3; B at 2,3,5; C at 2,3,5,7.
forms = {
    'A': (1/3, 2/5, 2/5),
    'B': (0.345, 2/5, 2/5),
    'C': (0.35, 2/5, 2/5),
}
fitout = open('data/brief39_fits.csv', 'w')
fitout.write("candidate,c2,c1,c0,status,min_margin,margin_k,margin_k22,margin_k23,margin_k24,asymptotic_c2_estimate\n")
fits = {}
for c in ['A', 'B', 'C']:
    vals = H['H' + c]
    c2, c1, c0 = forms[c]
    resid = [vals[k] - c2 * (k * l2) ** 2 - c1 * k * l2 - c0 for k in K]
    kmin = min(range(25), key=lambda k: resid[k])
    fits[c] = (c2, c1, c0, resid, kmin)
    fitout.write(f"{c},{c2},{c1},{c0},numerical,{resid[kmin]:.4f},{kmin},{resid[22]:.4f},{resid[23]:.4f},{resid[24]:.4f},{est['H'+c][0]:.4f}\n")
fitout.close()

# ---------- cover machinery ----------
def piece_parts(k, a, b, form, e=5):
    c2, c1, c0 = form
    D = c2 * (k * LO) ** 2 + c1 * (k * LO) + c0
    main = (b * HI) ** 2 / D
    div = (2 ** k) ** 2 * (2 * k * HI + 1) ** e * (b * HI) ** 2 / 2 ** a
    height = (2 ** k + 1) * (b * HI) ** 2 / 2 ** a
    return main, div, height

def piece_const(k, a, b, form, e=5):
    return sum(piece_parts(k, a, b, form, e))

def best_piece(a, b, form, e=5, kmax=60):
    best = None
    for k in range(1, kmax + 1):
        v = piece_const(k, a, b, form, e)
        if best is None or v < best[0]:
            best = (v, k)
    return best

def best_cover(a0, form, e=5):
    pts = list(range(a0, 100))
    cost = {}; pickk = {}
    for i, a in enumerate(pts):
        for b in pts[i + 1:]:
            v, k = best_piece(a, b, form, e)
            cost[(a, b)] = v; pickk[(a, b)] = k
    dp = {a0: (0.0, [])}
    for b in pts[1:]:
        best = None
        for a in pts:
            if a >= b or a not in dp: continue
            v = max(dp[a][0], cost[(a, b)])
            if best is None or v < best[0]:
                best = (v, dp[a][1] + [(a, b)])
        dp[b] = best
    vmax, path = dp[99]
    pieces = [(pickk[(a, b)], a, b, cost[(a, b)]) for (a, b) in path]
    small = (a0 * HI) ** 2 / 10 + 6
    return max(vmax, small), small, pieces

def cover99(form, e=5):
    pts = list(range(99, 161))
    cost = {}; pickk = {}
    for i, a in enumerate(pts):
        for b in pts[i + 1:]:
            v, k = best_piece(a, b, form, e)
            cost[(a, b)] = v; pickk[(a, b)] = k
    dp = {99: (0.0, [])}
    for b in pts[1:]:
        best = None
        for a in pts:
            if a >= b or a not in dp: continue
            v = max(dp[a][0], cost[(a, b)])
            if best is None or v < best[0]:
                best = (v, dp[a][1] + [(a, b)])
        dp[b] = best
    vmax, path = dp[160]
    return max(vmax, 40.0), vmax, [(pickk[(a, b)], a, b, cost[(a, b)]) for (a, b) in path]

allforms = {'clean': (0.25, 0.5, 0.4)}
for c in ['A', 'B', 'C']:
    allforms[c] = forms[c]

covout = open('data/brief39_covers.csv', 'w')
covout.write("form,a0,small_const,allx_const,best99_const,pieces(k,a,b,value)\n")
covers = {}
for name, form in allforms.items():
    best = None
    for a0 in range(10, 60):
        tot, small, pieces = best_cover(a0, form)
        if best is None or tot < best[0]:
            best = (tot, a0, small, pieces)
    tot, a0, small, pieces = best
    c99, vmax99, pieces99 = cover99(form)
    covers[name] = (tot, a0, small, pieces, c99, vmax99, pieces99)
    desc = ";".join(f"({k},{a},{b},{v:.2f})" for k, a, b, v in pieces)
    covout.write(f"{name},{a0},{small:.2f},{tot:.3f},{c99:.3f},\"{desc}\"\n")
covout.close()

for name in allforms:
    tot, a0, small, pieces, c99, vmax99, _ = covers[name]
    print(f"{name}: all-x {tot:.2f} (a0={a0} small {small:.2f})  2^99 {c99:.2f}")

# ---------- attribution of the worst piece ----------
atout = open('data/brief39_attribution.csv', 'w')
atout.write("form,worst_piece(k,a,b),main,main_share,divrem,div_share,height,height_share,total,small_const,small_counting_share_of_total\n")
for name, form in allforms.items():
    tot, a0, small, pieces, c99, vmax99, _ = covers[name]
    k, a, b, v = max(pieces, key=lambda p: p[3])
    main, div, height = piece_parts(k, a, b, form)
    atout.write(f"{name},\"({k},{a},{b})\",{main:.3f},{main/v:.3f},{div:.3f},{div/v:.3f},{height:.3f},{height/v:.3f},{v:.3f},{small:.3f},{small/tot:.3f}\n")
atout.close()

# ---------- error-term sensitivity for candidate A (information only) ----------
esout = open('data/brief39_error_sensitivity.csv', 'w')
esout.write("e,allx_const,a0,pieces(k,a,b,value)\n")
for e in [5, 4, 3, 2]:
    best = None
    for a0 in range(10, 60):
        tot, small, pieces = best_cover(a0, forms['A'], e)
        if best is None or tot < best[0]:
            best = (tot, a0, small, pieces)
    tot, a0, small, pieces = best
    desc = ";".join(f"({k},{a},{b},{v:.2f})" for k, a, b, v in pieces)
    esout.write(f"{e},{tot:.3f},{a0},\"{desc}\"\n")
    print(f"candidate A with error exponent e={e}: all-x {tot:.2f}")
esout.close()

# ---------- rational-bound rounding loss (attribution supplement) ----------
for name in ['clean', 'A']:
    form = allforms[name]
    k, a, b, v = max(covers[name][3], key=lambda p: p[3])
    # recompute the main term with exact l2 instead of LO/HI
    c2, c1, c0 = form
    Dlo = c2 * (k * LO) ** 2 + c1 * (k * LO) + c0
    Dex = c2 * (k * l2) ** 2 + c1 * (k * l2) + c0
    mainlo = (b * HI) ** 2 / Dlo
    mainex = (b * l2) ** 2 / Dex
    print(f"{name}: worst piece ({k},{a},{b}) log-rounding loss in main term {mainlo - mainex:.3f} ({(mainlo - mainex) / v * 100:.1f}% of piece)")
