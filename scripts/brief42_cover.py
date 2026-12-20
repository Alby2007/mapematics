# Brief 42 Step 1.3: all-x cover with the four-term family denominator.
# Denominator: P(k) = L^2/3 + c1*L + c0 - 20/2^k, valid k >= 7, with
# c1 = 6*t1 - S1/9, c0 = 6*t0 + S2/18 - t1*S1 from the proved cop6 form
# composed over the four shifted arguments. Verified below against the exact
# floored family values in data/brief42_family.csv.
# Cover machinery identical to Brief 41: piece cost (b*lhi)^2/D_k +
# (Ecand_k + 2^k + 1)*(b*lhi)^2/2^a; small range x/14 + 79/14 at cost
# (a0*lhi)^2/14 + 79/14.
import math, csv

LO = 0.6931471803
HI = 0.6931471808
ln2 = math.log(2); ln3 = math.log(3); ln6 = math.log(6)
ln5 = math.log(5); ln7 = math.log(7); ln11 = math.log(11)
t1 = 2/5 - (ln7 + ln11)/18 + 3/20
t0 = ((ln7**2) + (ln11**2))/36 - ln5/15 + 81/400
S1 = ln2 + 2*ln3 + 2*ln6
S2 = ln2**2 + 2*ln3**2 + 2*ln6**2
C1 = 6*t1 - S1/9
C0 = 6*t0 + S2/18 - t1*S1

def q6(x): return x**5/120 + 5*x**4/24 + 5*x**3/3 + 5*x**2 + 5*x + 1
def ecand(k): return 2**(2*k) * q6(2*k*HI)

def Pclosed(k):
    L = k*LO  # conservative: use LO for the positive quadratic/linear parts
    return L*L/3 + C1*L + C0 - 20.0/2**k

# verify Pclosed lower-bounds exact floored F_proved over the table range
rows = {}
with open('data/brief42_family.csv') as f:
    for r in csv.DictReader(f):
        rows[int(r['k'])] = float(r['F_proved'])
print("P(k) vs exact F_proved (must be <=):")
maxviol = 0.0
for k in range(7, 25):
    p = Pclosed(k)
    ex = rows[k]
    slack = ex - p
    maxviol = min(maxviol, slack) if k == 7 else min(maxviol, slack)
    if k in (7, 10, 14, 19, 22):
        print(f"  k={k}: P {p:.3f} exact {ex:.3f} slack {slack:.3f}")
print(f"  min slack over k=7..24: {min(rows[k]-Pclosed(k) for k in range(7,25)):.4f}")

def cover(a0, budget):
    a = a0
    while a < 99:
        bestb = None
        for k in range(7, 45):
            for b in range(a+1, 100):
                c = (b*HI)**2/Pclosed(k) + (ecand(k) + 2**k + 1)*(b*HI)**2/2**a
                if c <= budget:
                    if bestb is None or b > bestb: bestb = b
                else:
                    break
        if bestb is None:
            return False
        a = bestb
    return True

def pieces_cost(a0):
    lo, hi = 20.0, 100.0
    for _ in range(60):
        mid = (lo+hi)/2
        if cover(a0, mid): hi = mid
        else: lo = mid
    return hi

print()
print("cover scan (small range x/14+79/14):")
best = (1e9, 0, 0, 0)
for a0 in range(28, 44):
    pc = pieces_cost(a0)
    sc = (a0*HI)**2/14 + 79/14
    tot = max(pc, sc)
    flag = ""
    if tot < best[0]: best = (tot, a0, pc, sc); flag = " <- best"
    print(f"  a0=2^{a0}: pieces {pc:.3f} small {sc:.3f} -> {tot:.3f}{flag}")
print(f"\nbest all-x {best[0]:.3f} at cutover 2^{best[1]} (pieces {best[2]:.3f}, small {best[3]:.3f})")
