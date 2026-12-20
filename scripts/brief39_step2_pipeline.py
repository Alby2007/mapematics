"""Full pipeline simulation for the Step-2 coefficient budget."""
import numpy as np
ln2, ln3, ln5, ln7, ln11 = np.log(2), np.log(3), np.log(5), np.log(7), np.log(11)

def cop6_upto(N):
    return [n for n in range(1, N + 1) if np.gcd(n, 6) == 1]

# ---- Weighted sum W6(y) = sum_{a cop6 <= y} log(y/a)/a -------------------
# Construction mirrors sum_odd_log_div_ge: per class r in {1,5}:
#   chain a = r, r+6, ... ; keep head a=r exact: (1/r)log(y/r);
#   telescope tail from r+6 with F(a) = maxpart^2/12:
#   tail sum >= max(log(y/(r+6)), 0)^2/12  hmm -- careful: telescoping the
#   chain starting at s = r+6 gives F(s) - F(end) = F(s) since end vanishes.
def W_cop6(y):
    return sum(np.log(y / a) / a for a in cop6_upto(y))

def Wlower_honest(y):
    total = 0.0
    for r in (1, 5):
        if y < r:
            continue
        total += np.log(y / r) / r  # exact head term at a = r
        s = r + 6
        v = max(np.log(y / s), 0.0)
        total += v * v / 12.0
    return total

# Fit Wlower ~ w2 L^2 + w1 L + w0 at large y, and scan ratio/defect.
print("W6 lower-bound scan:")
for y in [100, 1000, 10000, 100000]:
    L = np.log(y)
    wl = Wlower_honest(y)
    wt = W_cop6(int(y))
    print(f"  y={y}: lower={wl:.4f} true={wt:.4f}  lower/L^2={wl/L**2:.4f}")
    # expansion prediction: (1/6)L^2 + w1 L + w0
# asymptotic fit: subtract (1/6)L^2, look at linear coefficient
ys = np.logspace(2, 6, 40)
resid = [(Wlower_honest(y) - np.log(y)**2/6)/np.log(y) for y in ys]
print(f"  linear-coefficient convergence: {resid[0]:.4f} -> {resid[-1]:.4f}")
