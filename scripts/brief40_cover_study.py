# Brief 40 numerical study, part 2: covers with the candidate remainder
# bound replacing the crude divisor-remainder term.
#
# Uses the proved refined denominator of Brief 39 (surrogate form, tight
# rational log-2 bounds) and the candidate-B bound
#   B(y) = y * Q6(log y),  Q6(x) = x^5/120 + 5x^4/24 + 5x^3/3 + 5x^2 + 5x + 1
# for the divisor-remainder factor.  Everything else as in Brief 39.
#
# Output: data/brief40_covers.csv, data/brief40_fb.csv,
# data/brief40_attribution.csv.

import csv, math

LO, HI = 0.6931471803, 0.6931471808
l2 = math.log(2)

def Dlow(k):
    # the proved refined-denominator surrogate lower bound, as in Lean
    return (k*LO)**2/3 + (-0.2160)*(k*HI) + 2.8400 - 4*(0.5)**k

def Q6(x):
    return x**5/120 + 5*x**4/24 + 5*x**3/3 + 5*x**2 + 5*x + 1

def ecand(k):
    # upper surrogate for B(2^(2k)) using hi for the log
    y = 2.0**(2*k)
    return y * Q6(2*k*HI)

def ecrude(k):
    y = 2.0**(2*k)
    return y * (2*k*HI + 1)**5

def fb(k):
    return ecrude(k)/ecand(k)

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

def cost(a0):
    lo_, hi_ = 40.0, 100.0
    for _ in range(60):
        mid = (lo_+hi_)/2
        if cover(a0, mid) is not None:
            hi_ = mid
        else:
            lo_ = mid
    return hi_

# F_B table
fbout = open('data/brief40_fb.csv', 'w')
fbout.write("k,y_log2,ecrude_over_ecand\n")
vals = []
for k in range(2, 31):
    fbout.write(f"{k},{2*k},{fb(k):.4f}\n")
    if 7 <= k <= 30:
        vals.append((fb(k), k))
fbout.close()
print("min F_B over k=7..30:", round(min(vals)[0], 3), "at k =", min(vals)[1])

# cover search over cutover a0
results = []
for a0 in range(30, 42):
    c = cost(a0)
    small = (a0*HI)**2/10 + 6
    total = max(c, small)
    results.append((total, a0, c, small))
    print(f"a0={a0}: worst-piece {c:.3f} small-x {small:.2f} -> all-x {total:.3f}")
best = min(results)
print("\nBEST all-x constant:", round(best[0], 3), "at cutover a0 =", best[1])
pieces = cover(best[1], best[2] + 0.01)
cout = open('data/brief40_covers.csv', 'w')
cout.write("k,a,b,constant,main,div,height\n")
worst = None
for k, a, b, c in pieces:
    m, d, h = piece_parts(k, a, b)
    cout.write(f"{k},{a},{b},{c:.4f},{m:.4f},{d:.4f},{h:.4f}\n")
    if worst is None or c > worst[3]:
        worst = (k, a, b, c, m, d, h)
cout.close()
print("pieces:", [(k,a,b,round(c,2)) for k,a,b,c in pieces])
print("worst piece:", worst[:4], "main/div/height:", [round(v,3) for v in worst[4:]])
print("small-range part:", round((best[1]*HI)**2/10+6, 3))
# attribution of the worst piece
k, a, b, c, m, d, h = worst
aout = open('data/brief40_attribution.csv', 'w')
aout.write("component,value,share\n")
for name, v in [("main", m), ("divisor_remainder", d), ("height", h)]:
    aout.write(f"{name},{v:.4f},{v/c:.4f}\n")
aout.write(f"small_range,{(best[1]*HI)**2/10+6:.4f},\n")
aout.close()
print("attribution shares: main", round(m/c,3), "div", round(d/c,3), "height", round(h/c,3))

# x >= 2^99 with crude-error refined pieces (unchanged tail at 40) -- uses ecand now
print("\nx >= 2^99 cover with candidate error, target 40:")
a = 99
pieces99 = []
while a < 160:
    bp = None
    for k in range(10, 60):
        for b in range(a+1, 161):
            c = cupper(k, a, b)
            if c <= 40:
                if bp is None or b > bp[1]:
                    bp = (k, b, c)
            else:
                break
    if bp is None:
        print("stuck at", a); break
    pieces99.append((bp[0], a, bp[1], round(bp[2],2)))
    a = bp[1]
print("pieces:", pieces99)
