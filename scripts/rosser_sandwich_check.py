"""Brief 77 sanity check (evidence only, not a proof): Rosser's weights at beta = 2.

Checks the sandwich
    sum_{S subset P, prod S | n} lambda^-(S)  <=  1_{(n, prod P) = 1}  <=  sum ... lambda^+(S)
for every 1 <= n <= 10**4, with P the primes below 30 and D in {50, 200, 1000}.
It also checks the support (lambda^pm(S) != 0 implies prod S < D) and |lambda^pm| <= 1.

The weights follow Kumchev-Tolev (4.17)-(4.18) and RosserWeights.lean. Sort S in
decreasing order p_1 > ... > p_r. lambda^+ tests the odd positions m, lambda^- the
even positions m, each by p_1 ... p_{m-1} * p_m**3 < D. The value is (-1)**r if every
tested position passes, and 0 otherwise.

Run:  python3 scripts/rosser_sandwich_check.py
"""

from itertools import combinations
from math import prod

PRIMES = [p for p in range(2, 30) if all(p % q for q in range(2, p))]
LEVELS = [50, 200, 1000]
N_MAX = 10**4


def weight(S, D, upper):
    ps = sorted(S, reverse=True)
    run = 1
    for m, p in enumerate(ps, start=1):
        tested = (m % 2 == 1) if upper else (m % 2 == 0)
        if tested and not (run * p**3 < D):
            return 0
        run *= p
    return (-1) ** len(ps)


def main():
    subsets = [S for r in range(len(PRIMES) + 1) for S in combinations(PRIMES, r)]
    for D in LEVELS:
        lam_up = {S: weight(S, D, True) for S in subsets}
        lam_lo = {S: weight(S, D, False) for S in subsets}
        supp_up = [S for S in subsets if lam_up[S] != 0]
        supp_lo = [S for S in subsets if lam_lo[S] != 0]
        assert all(prod(S) < D for S in supp_up), "upper support"
        assert all(prod(S) < D for S in supp_lo), "lower support"
        viol = 0
        eq_up = eq_lo = 0
        for n in range(1, N_MAX + 1):
            sifted = 1 if all(n % p for p in PRIMES) else 0
            up = sum(lam_up[S] for S in supp_up if n % prod(S) == 0)
            lo = sum(lam_lo[S] for S in supp_lo if n % prod(S) == 0)
            if not (lo <= sifted <= up):
                viol += 1
            eq_up += up == sifted
            eq_lo += lo == sifted
        print(f"D={D}: |supp lambda+|={len(supp_up)}, |supp lambda-|={len(supp_lo)}, "
              f"n<={N_MAX}: violations={viol}, upper exact at {eq_up}, lower exact at {eq_lo}")
        assert viol == 0


if __name__ == "__main__":
    main()
