"""Brief 78 sanity check (evidence only, not a proof): the functions f_n of the linear sieve.

Following [BJS] (13)-(17) (Bordignon-Johnston-Starichkova, arXiv 2207.09452, p. 6):
    f_1(s) = (3 - s)/s on [1, 3], 0 for s > 3;
    f_n(s) = s^{-1} * int_{max(s, c_n)}^{inf} f_{n-1}(t - 1) dt,
             with c_n = 3 for odd n and c_n = 2 for even n.
h is [BJS] (7), and H(s) = int_s^inf h(t - 1) dt.

The script computes f_n for n <= 40 on a grid of step 1/D (trapezoid rule) and checks:
  B3   the support: f_n(t) = 0 for t >= n + 2;
  B5   the ratio H(s)/(s h(s)) at s = 2, 2.5, 3, 4, 6, 10;
  B6   the maximum over the grid of f_n / (2 e^2 kappa^{n-1} h), with kappa = 0.9607.
It then compares the truncated series
    F(s) = 1 + sum_{n odd <= 39} f_n(s) on [1, 5],
    f(s) = 1 - sum_{n even <= 40} f_n(s) on [2, 6]
with 2e^gamma * sieveF0 and 2e^gamma * sieveSmallF0 (ChenMargin.lean, Brief 73).

Brief 79 adds (evidence only): A = 3 + 3 sum_{n odd >= 3} f_n(3) against 2e^gamma, the
value f(2) (which should be 0), the residuals of the integral system
    s F(s) = A + int_3^s f(t - 1) dt  (s >= 3),   s f(s) = 2 f(2) + int_2^s F(t - 1) dt  (s >= 2),
with f = 0 below 2, at s = 2.5, 3.5, 4.5, 6, and the decay of F - 1 and f - 1 at s = 4, 6, 8, 10.

Brief 80 adds (evidence only): Ein(x) = int_0^x (1 - e^-t)/t dt, phi = exp(-Ein),
q(s) = int_0^inf e^{-sx} phi(x) dx; the value q(1) against e^{-gamma}; the adjoint
    <P, q>(s) = s P(s) q(s) + int_{s-1}^s P(t) q(t + 1) dt,   P = F + f,
at s = 2, 2.5, 3, 5, 8 (it should be the constant 2); and s q(s) at s = 10, 100, 1000.

Run:  python3 scripts/linear_sieve_fn_check.py
"""

from math import exp, log

GAMMA = 0.57721566490153286
KAPPA = 0.9607
D = 2000          # grid points per unit
S0, S1 = 1.0, 43.0
NMAX = 40


def h(s):
    if s <= 2:
        return exp(-2)
    if s <= 3:
        return exp(-s)
    return 3 * exp(-s) / s


def E1(x):
    """E_1(x) = -gamma - log x - sum_{k>=1} (-x)^k/(k k!)."""
    total, term = 0.0, 1.0
    for k in range(1, 200):
        term *= -x / k
        total += term / k
    return -GAMMA - log(x) - total


def H(s):
    """int_{s-1}^inf h(u) du, in closed form (u = t - 1)."""
    a = s - 1
    val = 0.0
    if a < 2:
        val += (2 - a) * exp(-2)
        a = 2
    if a < 3:
        val += exp(-a) - exp(-3)
        a = 3
    return val + 3 * E1(a)


def simpson(f, a, b, n=2000):
    if b <= a:
        return 0.0
    w = (b - a) / n
    acc = f(a) + f(b)
    for i in range(1, n):
        acc += (4 if i % 2 else 2) * f(a + i * w)
    return acc * w / 3


def sieveI(s):
    return simpson(lambda u: log(u - 1) / u, 2.0, s - 1)


def sieveF0(s):
    return (1 + sieveI(max(s, 3))) / s


def sieveSmallF0(s):
    return (log(max(s, 2) - 1) + simpson(lambda t: sieveI(t) / t, 3.0, max(s, 4) - 1, 200)) / s


def main():
    m = int(round((S1 - S0) * D))
    grid = [S0 + i / D for i in range(m + 1)]
    f = {1: [max(3 - s, 0) / s for s in grid]}
    for n in range(2, NMAX + 1):
        prev = f[n - 1]
        g = [prev[i - D] if i >= D else 0.0 for i in range(m + 1)]   # f_{n-1}(t - 1)
        cum = [0.0] * (m + 1)                                         # int_{t_i}^{S1} g
        for i in range(m - 1, -1, -1):
            cum[i] = cum[i + 1] + (g[i] + g[i + 1]) / (2 * D)
        c = 3.0 if n % 2 else 2.0
        ic = int(round((c - S0) * D))
        f[n] = [cum[max(i, ic)] / grid[i] for i in range(m + 1)]

    # B3
    supp_bad = sum(1 for n in f for i, s in enumerate(grid) if s >= n + 2 and f[n][i] != 0.0)
    print(f"B3 support: violations = {supp_bad}")

    # B5
    for s in [2, 2.5, 3, 4, 6, 10]:
        print(f"B5 H({s})/(s h({s})) = {H(s) / (s * h(s)):.8f}")
    print(f"   E1(3) = {E1(3):.10f},  H(2) = {H(2):.10f},  2 kappa h(2) = {2 * KAPPA * h(2):.10f}")

    # B6
    worst, worst2 = 0.0, 0.0
    for n in f:
        lo = 1.0 if n % 2 else 2.0
        for i, s in enumerate(grid):
            if s >= lo:
                r = f[n][i] / (2 * exp(2) * KAPPA ** (n - 1) * h(s))
                worst = max(worst, r)
                if n >= 2:
                    worst2 = max(worst2, r)
    print(f"B6 max f_n/(2e^2 kappa^(n-1) h) over the grid, n <= {NMAX}: {worst:.6f}"
          f" (attained by n = 1 at s = 1); over 2 <= n <= {NMAX}: {worst2:.6f}")

    # series against the closed forms
    c2 = 2 * exp(GAMMA)
    dF = dF13 = df = 0.0
    for k in range(0, 4 * 50 + 1):
        s = 1 + k / 50
        i = int(round((s - S0) * D))
        Fs = 1 + sum(f[n][i] for n in f if n % 2 == 1)
        dF = max(dF, abs(Fs - c2 * sieveF0(s)))
        if s <= 3:
            dF13 = max(dF13, abs(s * Fs - c2))
    for k in range(0, 4 * 50 + 1):
        s = 2 + k / 50
        i = int(round((s - S0) * D))
        fs = 1 - sum(f[n][i] for n in f if n % 2 == 0)
        df = max(df, abs(fs - c2 * sieveSmallF0(s)))
    print(f"2e^gamma = {c2:.7f}")
    print(f"max |F - 2e^gamma sieveF0| on [1, 5]      = {dF:.2e}")
    print(f"max |s F(s) - 2e^gamma| on [1, 3]          = {dF13:.2e}")
    print(f"max |f - 2e^gamma sieveSmallF0| on [2, 6] = {df:.2e}")
    i3 = int(round((3 - S0) * D))
    A = 3 + 3 * sum(f[n][i3] for n in f if n % 2 and n >= 3)
    print(f"A = 3 + 3 sum_(n odd >= 3) f_n(3) = {A:.7f}  (A - 2e^gamma = {A - c2:.2e})")

    # Brief 79: the integral system, f(2), and the decay
    Fg = [1 + sum(f[n][i] for n in f if n % 2 == 1) for i in range(m + 1)]
    fg = [(1 - sum(f[n][i] for n in f if n % 2 == 0)) if grid[i] >= 2 else 0.0
          for i in range(m + 1)]
    i2 = int(round((2 - S0) * D))
    print(f"f(2) = 1 - sum_(n even) f_n(2) = {fg[i2]:.2e}")

    def trap(vals, ia, ib):
        return sum((vals[j] + vals[j + 1]) / (2 * D) for j in range(ia, ib))

    for s in [2.5, 3.5, 4.5, 6.0]:
        i = int(round((s - S0) * D))
        sF = trap([Fg[j - D] if j >= D else 0.0 for j in range(m + 1)], i2, i)
        rf = s * fg[i] - (2 * fg[i2] + sF)
        if s >= 3:
            fs1 = trap([fg[j - D] if j >= D else 0.0 for j in range(m + 1)], i3, i)
            rFF = s * Fg[i] - (A + fs1)
            print(f"C2 at s = {s}: s F(s) - A - int_3^s f(t-1) = {rFF:.2e};"
                  f"  s f(s) - 2f(2) - int_2^s F(t-1) = {rf:.2e}")
        else:
            print(f"C2 at s = {s}: s F(s) - A = {s * Fg[i] - A:.2e};"
                  f"  s f(s) - 2f(2) - int_2^s F(t-1) = {rf:.2e}")
    for s in [4, 6, 8, 10]:
        i = int(round((s - S0) * D))
        print(f"C3 at s = {s}: F - 1 = {Fg[i] - 1:.3e}, 1 - f = {1 - fg[i]:.3e},"
              f" s^2 (F - f) = {s * s * (Fg[i] - fg[i]):.3e}")

    # Brief 80: Ein, phi, q, q(1) against e^-gamma, and the adjoint <P, q>
    XE, DE = 80.0, 2000
    ne = int(XE * DE)
    ein = [0.0] * (ne + 1)

    def eint(t):
        return 1.0 if t == 0 else (1 - exp(-t)) / t

    for j in range(ne):
        ein[j + 1] = ein[j] + (eint(j / DE) + eint((j + 1) / DE)) / (2 * DE)
    phi = [exp(-e) for e in ein]
    step = 4                                   # Simpson on the grid of step 4/DE
    xs = list(range(0, ne + 1, step))

    def q(sv):
        w = step / DE
        acc = 0.0
        for k, j in enumerate(xs):
            c = 1 if k in (0, len(xs) - 1) else (4 if k % 2 else 2)
            acc += c * exp(-sv * j / DE) * phi[j]
        return acc * w / 3

    q1 = q(1.0)
    print(f"q(1) = {q1:.10f}, e^-gamma = {exp(-GAMMA):.10f}, difference = {q1 - exp(-GAMMA):.2e}")
    Pg = [Fg[i] + fg[i] for i in range(m + 1)]
    Ac = A
    for sv in [2.0, 2.5, 3.0, 5.0, 8.0]:
        i = int(round((sv - S0) * D))
        nt = 40
        w = 1.0 / nt
        acc = 0.0
        for k in range(nt + 1):
            t = sv - 1 + k * w
            it = int(round((t - S0) * D))
            c = 1 if k in (0, nt) else (4 if k % 2 else 2)
            acc += c * Pg[it] * q(t + 1)
        val = sv * Pg[i] * q(sv) + acc * w / 3
        print(f"<P, q>({sv}) = {val:.7f}")
    print(f"A q(1) = {Ac * q1:.7f}")
    def phi_at(x):                             # linear interpolation on the Ein grid
        j = min(int(x * DE), ne - 1)
        r = x * DE - j
        return phi[j] * (1 - r) + phi[j + 1] * r

    for sv in [10.0, 100.0, 1000.0]:           # s q(s) = int_0^inf e^-y phi(y/s) dy
        ny, yw = 8000, 40.0 / 8000
        acc = 0.0
        for k in range(ny + 1):
            y = k * yw
            c = 1 if k in (0, ny) else (4 if k % 2 else 2)
            acc += c * exp(-y) * phi_at(y / sv)
        print(f"s q(s) at s = {sv:g}: {acc * yw / 3:.7f}")


if __name__ == "__main__":
    main()
