"""Sanity checks for Brief 81 (the linear sieve, part 5: the main terms).

Evidence only: nothing in the Lean development depends on this script.

D1 and D2 are checked exactly, in rational arithmetic (fractions.Fraction):

* P = the primes below z, for z in {30, 50};
* delta(p) = 1/p and delta(p) = 1/(p - 1) (at p = 2 the second gives delta = 1;
  the identities D1 and D2 are algebraic and do not need delta < 1);
* D in {100, 1000, 10^4}.

For each case the script computes

* G+ and G- from Rosser's weights (Kumchev-Tolev (4.17)-(4.18), positions counted
  from the largest prime, as in RosserWeights.lean);
* V = prod_{p in P} (1 - delta(p));
* T_n by its definition (the sets whose minimal failing position is n, section 38.1),
  and T_n by the recursion D2 (removing the largest prime);
* T_1 by the telescoped formula V(D^(1/3)) - V(z) when D^(1/3) <= z, and 0 otherwise;

and checks G+ = V + sum_{n odd} T_n, G- = V - sum_{n even} T_n, the recursion and the
T_1 formula, all exactly.

D3 is checked numerically: Phi(u) = log u, P = the primes in [w, z), delta(p) = 1/p,
with K the smallest constant for which the dimension condition holds on (1, z].
Both sides of the partial-summation inequality are printed.
"""

from fractions import Fraction
from itertools import combinations
import math


def primes_below(n):
    sieve = [True] * max(n, 2)
    sieve[0:2] = [False, False]
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            for j in range(i * i, n, i):
                sieve[j] = False
    return [i for i in range(n) if sieve[i]]


def prod(xs):
    r = Fraction(1)
    for x in xs:
        r *= x
    return r


# --- the weights -------------------------------------------------------------------

def admissible(S_desc, D, parity):
    """Rosser admissibility: at every position m (1-based, from the top) with
    m % 2 == parity, p_1 ... p_{m-1} p_m^3 < D."""
    run = 1
    for m, p in enumerate(S_desc, start=1):
        if m % 2 == parity and not (run * p ** 3 < D):
            return False
        run *= p
    return True


def G(P, delta, D, parity):
    """G = sum_S lambda(S) prod delta, lambda^+ for parity 1 (odd positions),
    lambda^- for parity 0 (even positions)."""
    total = Fraction(0)
    for r in range(len(P) + 1):
        for S in combinations(P, r):
            S_desc = sorted(S, reverse=True)
            if admissible(S_desc, D, parity):
                total += (-1) ** r * prod(delta[p] for p in S)
    return total


def V_below(P, delta, u):
    """V(u) = prod_{p in P, p < u} (1 - delta(p)); u may be a Fraction or a float."""
    return prod(1 - delta[p] for p in P if p < u)


# --- T_n by definition -------------------------------------------------------------

def T_def(P, delta, D, z, n):
    """T_n(D, z): sets A of n primes of P below z, A = {p_1 > ... > p_n}, with the
    condition p_1 ... p_{m-1} p_m^3 < D at every m < n with m = n (mod 2), and failing
    at m = n; weight delta(A) V(p_n)."""
    Q = [p for p in P if p < z]
    total = Fraction(0)
    for A in combinations(Q, n):
        A_desc = sorted(A, reverse=True)
        run = 1
        ok = True
        for m, p in enumerate(A_desc, start=1):
            if m < n and m % 2 == n % 2 and not (run * p ** 3 < D):
                ok = False
                break
            if m == n and run * p ** 3 < D:
                ok = False
                break
            run *= p
        if ok:
            total += prod(delta[p] for p in A) * V_below(P, delta, A_desc[-1])
    return total


# --- T_n by the recursion D2 -------------------------------------------------------

def T_rec(P, delta, D, z, n):
    """T_1(D, z) = sum_{p < z, p^3 >= D} delta(p) V(p);
    T_n(D, z) = sum_{p < z, [n odd => p^3 < D]} delta(p) T_{n-1}(D/p, p)."""
    if n == 1:
        return sum((delta[p] * V_below(P, delta, p) for p in P
                    if p < z and not (p ** 3 < D)), Fraction(0))
    total = Fraction(0)
    for p in P:
        if p < z and (n % 2 == 0 or p ** 3 < D):
            total += delta[p] * T_rec(P, delta, Fraction(D) / p, p, n - 1)
    return total


def T1_formula(P, delta, D, z):
    """V(D^(1/3)) - V(z) if D^(1/3) <= z, else 0; V(D^(1/3)) = prod over p^3 < D."""
    if not (z ** 3 >= D):
        return Fraction(0)
    v3 = prod(1 - delta[p] for p in P if p ** 3 < D)
    return v3 - V_below(P, delta, z)


def check_d1_d2():
    print("D1 and D2, exact rational arithmetic")
    print(f"{'z':>3} {'delta':>9} {'D':>6} {'G+':>14} {'G-':>14} {'D1+':>5} "
          f"{'D1-':>5} {'D2':>5} {'T1':>5}")
    all_ok = True
    for z in (30, 50):
        P = primes_below(z)
        for name, dfun in (("1/p", lambda p: Fraction(1, p)),
                           ("1/(p-1)", lambda p: Fraction(1, p - 1))):
            delta = {p: dfun(p) for p in P}
            V = prod(1 - delta[p] for p in P)
            for D in (100, 1000, 10 ** 4):
                Gp = G(P, delta, D, 1)
                Gm = G(P, delta, D, 0)
                Tdef = {n: T_def(P, delta, D, z, n) for n in range(1, len(P) + 1)}
                odd = sum((Tdef[n] for n in Tdef if n % 2 == 1), Fraction(0))
                even = sum((Tdef[n] for n in Tdef if n % 2 == 0), Fraction(0))
                ok1 = (Gp == V + odd)
                ok2 = (Gm == V - even)
                ok3 = all(T_rec(P, delta, D, z, n) == Tdef[n] for n in Tdef)
                ok4 = (T1_formula(P, delta, D, z) == Tdef[1])
                all_ok &= ok1 and ok2 and ok3 and ok4
                print(f"{z:>3} {name:>9} {D:>6} {float(Gp):>14.10f} {float(Gm):>14.10f} "
                      f"{str(ok1):>5} {str(ok2):>5} {str(ok3):>5} {str(ok4):>5}")
    print("all exact identities hold:", all_ok)
    return all_ok


# --- D3 numerically ----------------------------------------------------------------

def check_d3():
    print()
    print("D3, numerically (Phi(u) = log u, delta(p) = 1/p, P = primes in [w, z))")
    print(f"{'w':>5} {'z':>7} {'K':>10} {'LHS':>14} {'RHS':>14} {'RHS-LHS':>12}")
    for w, z in ((2, 10 ** 4), (10, 10 ** 4), (100, 10 ** 5), (2, 10 ** 5)):
        P = [p for p in primes_below(z) if p >= w]
        delta = {p: 1.0 / p for p in P}
        # V(u) = prod_{p in P, p < u} (1 - 1/p), as floats, via a running product.
        Vp = {}
        run = 1.0
        for p in P:
            Vp[p] = run
            run *= 1 - delta[p]
        Vz = run
        # The dimension constant: sup over u in (1, z] of V(u) log u / (V(z) log z).
        # V is constant on (p_i, p_{i+1}] and log is increasing, so the sup is at the
        # right ends: u = w (where V = 1), u = each p in P, and u = z.
        cands = [math.log(w) / (Vz * math.log(z))]
        cands += [Vp[p] * math.log(p) / (Vz * math.log(z)) for p in P]
        cands.append(1.0)
        K = max(cands)
        Phi = math.log
        lhs = sum(delta[p] * Vp[p] * Phi(p) for p in P)
        # int_w^z Phi(u) log z / (u log^2 u) du; with u = e^x it is
        # int_{log w}^{log z} x * log z / x^2 dx = log z * (log log z - log log w).
        integral = math.log(z) * (math.log(math.log(z)) - math.log(math.log(w)))
        rhs = (K - 1) * Vz * Phi(z) + K * Vz * integral
        print(f"{w:>5} {z:>7} {K:>10.6f} {lhs:>14.8f} {rhs:>14.8f} {rhs - lhs:>12.8f}")


if __name__ == "__main__":
    check_d1_d2()
    check_d3()
