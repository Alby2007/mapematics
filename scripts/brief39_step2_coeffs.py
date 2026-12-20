"""Simulate the exact telescoping construction planned for the Lean proof,
to fix the coefficients of each layer before formalising. All inequalities
here mirror exactly what the Lean proof will establish (with floors/max-parts
idealised away where the Lean proof will handle them pointwise)."""
import numpy as np

ln2, ln3, ln5, ln7, ln11 = np.log(2), np.log(3), np.log(5), np.log(7), np.log(11)

# ---- Layer A: coprime-6 sums ---------------------------------------------
# True values for comparison.
def cop6_upto(N):
    return [n for n in range(1, N + 1) if np.gcd(n, 6) == 1]

def H_cop6(N):
    return sum(1.0 / b for b in cop6_upto(N))

def tau(n):
    c = 0
    for j in range(1, n + 1):
        if n % j == 0:
            c += 1
    return c

def T_cop6(y):
    return sum(tau(n) / n for n in cop6_upto(y))

# Harmonic lower-bound construction: per class r in {1,5}, chain b = r, r+6, ...
# keep the first term exact, telescope the tail:
#   sum_{b in chain, b <= N} 1/b >= 1/r + (1/6)(log(Next) - log(r+6))
# where Next is the first chain element > N (telescoped tail starts at r+6).
# Idealised (ignore the gap between Next and N): use log(N+1) as proxy as in
# Brief 36's (1/2)log(N+1). Here we evaluate the honest discrete version.
def Hlower_honest(N):
    total = 0.0
    for r in (1, 5):
        if N < r:
            continue
        total += 1.0 / r  # exact head
        # tail chain: b = r+6, r+12, ... <= N ; telescoping gives
        # sum >= (1/6)(log(amax+6) - log(r+6)) where amax = last <= N
        b0 = r + 6
        if N >= b0:
            amax = b0 + 6 * ((N - b0) // 6)
            total += (np.log(amax + 6) - np.log(b0)) / 6.0
    return total

# fit Hlower ~ (1/3)log(N+1) + cH
Ns = [10**k for k in range(1, 6)]
print("H cop6 lower-bound check (honest construction):")
for N in Ns:
    print(f"  N={N}: lower={Hlower_honest(N):.4f} true={H_cop6(N):.4f} "
          f"(1/3)log(N+1)={np.log(N+1)/3:.4f} slack={Hlower_honest(N) - np.log(N+1)/3:.4f}")
# small N worst slack of Hlower - (1/3)log(N+1)
slacks = []
for N in range(1, 3000):
    slacks.append(Hlower_honest(N) - np.log(N + 1) / 3.0)
print(f"  min slack over N=1..3000: {min(slacks):.4f} at N={slacks.index(min(slacks))+1}")
