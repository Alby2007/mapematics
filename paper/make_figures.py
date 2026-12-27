#!/usr/bin/env python3
"""Regenerate the two group-theory paper figures.

Usage, from the repository root:

    python3 paper/make_figures.py

The script writes

    paper/fig_proof_architecture.png
    paper/fig_families.png

There is no randomness.  All value comparisons in the scan are exact rational
comparisons (fractions.Fraction); floating-point numbers are formed only when
matplotlib coordinates are produced.  The scan range is every prime

    5 <= q <= 10000,

chosen because it is inexpensive and coincides with the range for which the
paper says the general-q computation has been checked entirely in Lean.

Bounding logic used for the two families
----------------------------------------

First family.  Admissible primes are p = 2kq + 1.  The least such prime is
the maximum: for u(p) = p/(p^2 - p + 1),

    u(x) - u(x+1) = (x^2 + x - 1)/(x^4 + x^2 + 1) > 0

for x >= 1, while qConfigValue(q,p) = z0 + (1-z0)u(p) with 0 < z0 < 1.
Thus qConfigValue decreases strictly as p increases.

Second family.  For fixed ell, p = 2jell + 1 increases with j and the value
decreases, so the least j giving a prime is the champion at that ell.  To
bound the ell tail exactly, let V(x) be the same rational expression with the
real substitution p = 2x+1 (primality is irrelevant for the upper envelope):

    V(x) = (2x^3 + 3x^2 + x + 1)/
           ((x^2 - x + 1)(4x^2 + 2x + 1)).

Every admissible configuration at ell is at most V(ell), because p >= 2ell+1
and the value increases with u.  Moreover V is strictly decreasing for
x >= 2: differentiating and factoring gives

    V'(x) = -4x^2(2x^4 + 6x^3 + 2x - 3)/
            ((x^2 - x + 1)^2(4x^2 + 2x + 1)^2),

and the quartic factor is positive for x >= 2.  Consequently, once the next
prime ell satisfies V(ell) < best_value_found, no configuration at that ell
or any later ell can alter the maximum.  The scan therefore stops with an
exactly certified second-family champion, not with a heuristic truncation.

Independent crossover check.  The winner computation is also checked against
the finite-candidate rule stated in the paper.  If p0 = 2kq+1 is the least
first-family prime, then a second-family configuration with p' >= p0 cannot
beat the first-family champion: its u is no larger and its z term is strictly
smaller.  Hence p' < p0.  Since p' = 2jell+1 and ell > q, this forces j < k.
For each such j only the smallest admissible ell can matter, because both
u(2jell+1) and 1/(ell^2-ell+1) decrease as ell grows.  The script constructs
exactly those finite candidates and verifies that they give the same winning
family as the independently bounded family maxima (and the same value when
the second family wins).  No tie occurs in the computed range.
"""

from __future__ import annotations

import math
import time
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

import matplotlib

matplotlib.use("Agg")

import matplotlib.pyplot as plt
from matplotlib.lines import Line2D
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch
from matplotlib.ticker import NullLocator, ScalarFormatter


Q_LIMIT = 10_000
MIN_Q = 5
DPI = 300

# Deterministic Miller-Rabin bases for n < 2^64, as in
# scripts/gt_tau_witness.py.
MR_U64_BASES = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
SMALL_PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)

FIRST_COLOR = "#346b8c"   # muted blue
SECOND_COLOR = "#ad6934"  # muted ochre
INK = "#222222"
GRID = "#e4e4e4"


@dataclass(frozen=True)
class FirstChampion:
    q: int
    k: int
    p: int
    value: Fraction


@dataclass(frozen=True)
class SecondChampion:
    q: int
    ell: int
    j: int
    p: int
    value: Fraction
    scanned_ell_count: int
    cutoff_ell: int
    cutoff_envelope: Fraction
    max_j_seen: int


@dataclass(frozen=True)
class CompetitiveCandidate:
    j: int
    ell: int
    p: int
    value: Fraction


@dataclass(frozen=True)
class ScanRow:
    q: int
    first: FirstChampion
    second: SecondChampion
    competitive_second: CompetitiveCandidate | None
    winner: str
    winning_value: Fraction
    tau: Fraction


def is_prime_u64(n: int) -> bool:
    """Deterministic primality test for 0 <= n < 2^64."""
    if n < 2:
        return False
    for p in SMALL_PRIMES:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a0 in MR_U64_BASES:
        a = a0 % n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def next_prime(n: int) -> int:
    if n < 2:
        return 2
    x = n + 1
    if x == 2:
        return 2
    if x % 2 == 0:
        x += 1
    while not is_prime_u64(x):
        x += 2
    return x


def primes_upto(n: int) -> list[int]:
    """All primes <= n, by a simple deterministic Eratosthenes sieve."""
    if n < 2:
        return []
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0] = 0
    sieve[1] = 0
    for p in range(2, math.isqrt(n) + 1):
        if sieve[p]:
            sieve[p * p : n + 1 : p] = b"\x00" * (((n - p * p) // p) + 1)
    return [x for x in range(2, n + 1) if sieve[x]]


def u_prime(p: int) -> Fraction:
    return Fraction(p, p * p - p + 1)


def z_q(q: int) -> Fraction:
    """psi(q)/psi(q^2), in the cancellation-free reduced form."""
    return Fraction(
        q * q - q + 1,
        q**4 - q**3 + q * q - q + 1,
    )


def first_family_value(q: int, p: int) -> Fraction:
    u = u_prime(p)
    z = z_q(q)
    return (1 - u) * z + u


def second_family_value(ell: int, p: int) -> Fraction:
    u = u_prime(p)
    return (1 - u) / Fraction(ell * ell - ell + 1, 1) + u


def sophie_pair_envelope(x: int) -> Fraction:
    """V(x), the decreasing real envelope at p = 2x+1."""
    return Fraction(
        2 * x**3 + 3 * x * x + x + 1,
        (x * x - x + 1) * (4 * x * x + 2 * x + 1),
    )


def tau_value(q: int) -> Fraction:
    """The displayed definition of tau(q), checked against its closed form."""
    direct = (
        (1 + Fraction((q + 1) ** 2, 2 * q**3))
        / Fraction(q * q + 3 * q + 3, 1)
        + Fraction((q + 1) ** 2, q**4)
    )
    closed = Fraction(
        4 * q**4 + 11 * q**3 + 22 * q * q + 19 * q + 6,
        2 * q**4 * (q * q + 3 * q + 3),
    )
    if direct != closed:
        raise AssertionError(f"tau closed-form mismatch at q={q}")
    return direct


def first_family_champion(q: int) -> FirstChampion:
    """Least prime p = 2kq+1; exact monotonicity makes it the maximum."""
    k = 1
    while not is_prime_u64(2 * k * q + 1):
        k += 1
    p = 2 * k * q + 1
    return FirstChampion(q=q, k=k, p=p, value=first_family_value(q, p))


def second_family_champion(q: int) -> SecondChampion:
    """Exactly certified maximum over all second-family configurations.

    The scan over ell is finite because the decreasing envelope V(ell) is
    eventually below the best value already found.  The inner scan for the
    least admissible j is not silently truncated: in the very unlikely event
    that no prime is found after 10000 values of j, the script fails rather
    than returning an uncertified maximum.  For q <= 10000 the largest least-j
    actually encountered is small (38 in this computation).
    """
    ell = next_prime(q)
    best: tuple[int, int, int, Fraction] | None = None
    scanned_ell_count = 0
    max_j_seen = 0
    previous_envelope: Fraction | None = None

    while True:
        envelope = sophie_pair_envelope(ell)
        if previous_envelope is not None and not envelope < previous_envelope:
            raise AssertionError(f"envelope monotonicity failure near ell={ell}")
        previous_envelope = envelope

        if best is not None and envelope < best[3]:
            return SecondChampion(
                q=q,
                ell=best[0],
                j=best[1],
                p=best[2],
                value=best[3],
                scanned_ell_count=scanned_ell_count,
                cutoff_ell=ell,
                cutoff_envelope=envelope,
                max_j_seen=max_j_seen,
            )

        j = 1
        while not is_prime_u64(2 * j * ell + 1):
            j += 1
            if j > 10_000:
                raise RuntimeError(
                    f"no admissible prime found for q={q}, ell={ell}, j<=10000"
                )
        p = 2 * j * ell + 1
        value = second_family_value(ell, p)
        scanned_ell_count += 1
        max_j_seen = max(max_j_seen, j)
        if best is None or value > best[3]:
            best = (ell, j, p, value)
        ell = next_prime(ell)


def competitive_second_candidates(q: int, k: int, p_a: int) -> list[CompetitiveCandidate]:
    """The paper's finite crossover candidates: j<k, least admissible ell."""
    candidates: list[CompetitiveCandidate] = []
    z_first = z_q(q)
    for j in range(1, k):
        ell = next_prime(q)
        while 2 * j * ell + 1 < p_a:
            z_second = Fraction(1, ell * ell - ell + 1)
            if not z_second < z_first:
                raise AssertionError(f"z crossover comparison failed at q={q}, ell={ell}")
            p = 2 * j * ell + 1
            if is_prime_u64(p):
                candidates.append(
                    CompetitiveCandidate(
                        j=j,
                        ell=ell,
                        p=p,
                        value=second_family_value(ell, p),
                    )
                )
                break
            ell = next_prime(ell)
    return candidates


def scan_families(limit: int = Q_LIMIT, min_q: int = MIN_Q) -> tuple[list[ScanRow], float]:
    started = time.time()
    rows: list[ScanRow] = []
    for q in primes_upto(limit):
        if q < min_q:
            continue
        first = first_family_champion(q)
        second = second_family_champion(q)
        candidates = competitive_second_candidates(q, first.k, first.p)
        competitive = max(candidates, key=lambda c: c.value, default=None)

        if first.value == second.value:
            raise RuntimeError(f"exact inter-family tie at q={q}; plotting expects a winner")
        winner = "first" if first.value > second.value else "second"
        winning_value = max(first.value, second.value)

        # Independent implementation of the finite-candidate crossover rule.
        if competitive is None or first.value > competitive.value:
            crossover_winner = "first"
        else:
            crossover_winner = "second"
        if crossover_winner != winner:
            raise AssertionError(
                f"crossover winner mismatch at q={q}: "
                f"maxima say {winner}, finite rule says {crossover_winner}"
            )
        if winner == "second":
            if competitive is None or competitive.value != second.value:
                raise AssertionError(
                    f"crossover candidate does not recover the second-family maximum at q={q}"
                )

        tau = tau_value(q)
        if not winning_value > tau:
            raise AssertionError(f"winning value does not exceed tau at q={q}")

        rows.append(
            ScanRow(
                q=q,
                first=first,
                second=second,
                competitive_second=competitive,
                winner=winner,
                winning_value=winning_value,
                tau=tau,
            )
        )
    return rows, time.time() - started


def scaled(value: Fraction, q: int) -> float:
    """Float conversion for plotting only; never used in comparisons."""
    return float(value * (q * q))


def configure_matplotlib() -> None:
    plt.rcParams.update(
        {
            "font.family": "serif",
            "font.serif": ["Cambria", "Georgia", "Times New Roman", "DejaVu Serif"],
            "mathtext.fontset": "stix",
            "axes.linewidth": 0.7,
            "axes.edgecolor": INK,
            "xtick.direction": "out",
            "ytick.direction": "out",
            "xtick.major.size": 3.0,
            "ytick.major.size": 3.0,
            "xtick.major.width": 0.7,
            "ytick.major.width": 0.7,
            "savefig.facecolor": "white",
            "figure.facecolor": "white",
        }
    )


def add_flow_box(
    ax,
    x: float,
    y: float,
    width: float,
    height: float,
    text: str,
    *,
    facecolor: str = "white",
    edgecolor: str = "#3d3d3d",
    fontsize: float = 8.0,
    linewidth: float = 0.85,
) -> FancyBboxPatch:
    box = FancyBboxPatch(
        (x - width / 2, y - height / 2),
        width,
        height,
        boxstyle="round,pad=0.035,rounding_size=0.08",
        facecolor=facecolor,
        edgecolor=edgecolor,
        linewidth=linewidth,
        mutation_scale=1.0,
    )
    ax.add_patch(box)
    ax.text(
        x,
        y,
        text,
        ha="center",
        va="center",
        fontsize=fontsize,
        color=INK,
        linespacing=1.25,
    )
    return box


def add_flow_arrow(
    ax,
    start: tuple[float, float],
    end: tuple[float, float],
    *,
    rad: float = 0.0,
    linewidth: float = 0.9,
) -> None:
    arrow = FancyArrowPatch(
        start,
        end,
        arrowstyle="-|>",
        mutation_scale=9,
        linewidth=linewidth,
        color="#435f72",
        connectionstyle=f"arc3,rad={rad}",
        shrinkA=2,
        shrinkB=2,
    )
    ax.add_patch(arrow)


def make_proof_architecture_figure(out_path: Path) -> None:
    fig, ax = plt.subplots(figsize=(6.2, 4.7), dpi=DPI)
    ax.set_xlim(0, 10)
    ax.set_ylim(0, 8)
    ax.axis("off")

    pale_blue = "#e9f0f4"
    pale_grey = "#f4f4f4"

    add_flow_box(
        ax,
        5.0,
        7.35,
        7.5,
        0.78,
        "minimal counterexample $G$: odd order, smallest prime divisor $q$\n"
        "($q=3$ in Theorem 1), $q^2\\mid n$, non-nilpotent; $r$ = largest prime divisor",
        facecolor=pale_grey,
        fontsize=7.8,
    )
    add_flow_box(
        ax,
        5.0,
        6.22,
        6.4,
        0.72,
        "Step 1. some $x\\in G$ has small cyclic index:\n"
        "$[G:\\langle x\\rangle]<2r$ at $q=3$ (in general $<qr$)",
        facecolor=pale_blue,
        fontsize=7.9,
    )

    add_flow_box(
        ax,
        2.65,
        4.92,
        3.55,
        0.84,
        "$r\\mid[G:\\langle x\\rangle]$\nindex exactly $r$; (T4) applies",
        facecolor="white",
        fontsize=7.9,
    )
    add_flow_box(
        ax,
        7.35,
        4.92,
        3.55,
        0.95,
        "$r\\nmid[G:\\langle x\\rangle]$\nSylow $r$-subgroup $P$ cyclic;\n"
        "$P\\trianglelefteq G$ by congruence + parity",
        facecolor="white",
        fontsize=7.7,
    )
    add_flow_box(
        ax,
        2.65,
        3.65,
        3.35,
        0.73,
        "(T4) exceptional case\nexcluded by the $f(r)$ chain",
        facecolor=pale_blue,
        fontsize=7.8,
    )
    add_flow_box(
        ax,
        5.0,
        2.55,
        4.35,
        0.78,
        "$P$ cyclic normal Sylow; Schur–Zassenhaus\n$G=P\\rtimes F$",
        facecolor=pale_blue,
        fontsize=8.0,
    )
    add_flow_box(
        ax,
        2.65,
        1.05,
        3.65,
        1.02,
        "(4a) $Z=F$\n$G=P\\times F$\ncontradicts minimality",
        facecolor="white",
        fontsize=7.8,
    )
    add_flow_box(
        ax,
        7.35,
        1.05,
        3.75,
        1.10,
        "(4b) $Z<F$\ncorner estimate $\\psi^\\prime\\leq(1-u)z+uc$\n"
        "$\\leq679/2623$: contradiction",
        facecolor="white",
        fontsize=7.6,
    )

    add_flow_arrow(ax, (5.0, 6.94), (5.0, 6.60))
    add_flow_arrow(ax, (4.25, 5.87), (2.95, 5.37), rad=-0.08)
    add_flow_arrow(ax, (5.75, 5.87), (7.05, 5.41), rad=0.08)
    add_flow_arrow(ax, (2.65, 4.49), (2.65, 4.04))
    add_flow_arrow(ax, (3.45, 3.42), (4.25, 2.94), rad=-0.08)
    add_flow_arrow(ax, (7.10, 4.43), (5.70, 2.95), rad=-0.12)
    add_flow_arrow(ax, (4.25, 2.15), (3.15, 1.60), rad=0.05)
    add_flow_arrow(ax, (5.75, 2.15), (6.85, 1.62), rad=-0.05)

    ax.text(
        3.60,
        3.12,
        "otherwise",
        fontsize=6.8,
        color="#435f72",
        ha="center",
        va="center",
        bbox={"facecolor": "white", "edgecolor": "none", "pad": 0.6},
    )

    fig.subplots_adjust(left=0.015, right=0.985, top=0.99, bottom=0.02)
    fig.savefig(out_path, dpi=DPI, facecolor="white", metadata={"Software": "paper/make_figures.py"})
    plt.close(fig)


def make_families_figure(rows: list[ScanRow], out_path: Path) -> None:
    qs = [r.q for r in rows]
    first_scaled = [scaled(r.first.value, r.q) for r in rows]
    second_scaled = [scaled(r.second.value, r.q) for r in rows]
    tau_scaled = [scaled(r.tau, r.q) for r in rows]
    winning_scaled = [scaled(r.winning_value, r.q) for r in rows]
    ratios = [float(r.second.value / r.first.value) for r in rows]
    winner_colors = [
        FIRST_COLOR if r.winner == "first" else SECOND_COLOR for r in rows
    ]

    fig, (ax, ax2) = plt.subplots(
        2,
        1,
        sharex=True,
        figsize=(6.2, 5.65),
        dpi=DPI,
        gridspec_kw={"height_ratios": [2.15, 1.25], "hspace": 0.09},
    )

    # Upper panel: exact scaled family maxima in faint family colours, with
    # the maximum c(q)q^2 overdrawn in saturated family colours.
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.scatter(
        qs,
        first_scaled,
        s=2.2,
        color=FIRST_COLOR,
        alpha=0.12,
        linewidths=0,
    )
    ax.scatter(
        qs,
        second_scaled,
        s=2.2,
        color=SECOND_COLOR,
        alpha=0.12,
        linewidths=0,
    )
    ax.plot(
        qs,
        tau_scaled,
        color=INK,
        linewidth=1.0,
        linestyle=(0, (4, 2)),
        zorder=3,
    )
    ax.scatter(
        qs,
        winning_scaled,
        s=3.4,
        c=winner_colors,
        alpha=0.86,
        linewidths=0,
        zorder=4,
    )
    ax.set_xlim(4.8, 10500)
    ax.set_ylim(1.15, 7000)
    ax.set_ylabel(r"$q^{2}\times$ family value", fontsize=9)
    ax.text(0.018, 0.945, "(a)", transform=ax.transAxes, fontsize=8.5, fontweight="bold", va="top")
    ax.text(
        0.985,
        0.115,
        "faint: champions;  saturated: winners",
        transform=ax.transAxes,
        fontsize=6.7,
        color="#555555",
        ha="right",
        va="center",
    )

    legend_handles = [
        Line2D([0], [0], marker="o", color="none", markerfacecolor=FIRST_COLOR,
               markersize=4.0, label="first family"),
        Line2D([0], [0], marker="o", color="none", markerfacecolor=SECOND_COLOR,
               markersize=4.0, label="second family"),
        Line2D([0], [0], color=INK, linewidth=1.0, linestyle=(0, (4, 2)),
               label=r"$\tau(q)\,q^2$"),
    ]
    ax.legend(
        handles=legend_handles,
        loc="upper left",
        bbox_to_anchor=(0.055, 0.925),
        frameon=False,
        fontsize=7.2,
        handletextpad=0.45,
        borderaxespad=0.0,
    )

    # Lower panel: the direct champion ratio.  The horizontal line at one is
    # the exact family tie line; there are no ties in this computed range.
    ax2.set_yscale("log")
    ax2.axhline(1.0, color="#555555", linewidth=0.8, linestyle="-", zorder=1)
    ax2.scatter(
        qs,
        ratios,
        s=3.8,
        c=winner_colors,
        alpha=0.86,
        linewidths=0,
        zorder=3,
    )
    ax2.set_ylim(0.34, 48)
    ax2.set_ylabel("second / first", fontsize=9)
    ax2.set_xlabel(r"smallest prime divisor $q$", fontsize=9)
    ax2.text(0.018, 0.90, "(b)", transform=ax2.transAxes, fontsize=8.5, fontweight="bold", va="top")
    ax2.text(
        0.25,
        0.055,
        "first family wins",
        transform=ax2.transAxes,
        fontsize=6.9,
        color=FIRST_COLOR,
        ha="left",
        va="center",
    )
    ax2.text(
        0.025,
        0.78,
        "second family wins",
        transform=ax2.transAxes,
        fontsize=6.9,
        color=SECOND_COLOR,
        ha="left",
        va="center",
    )

    # Shared x-axis: logarithmic because the computed primes span three
    # orders of magnitude and the small-q exceptional cases remain visible.
    ax2.set_xscale("log")
    ax2.xaxis.set_major_formatter(ScalarFormatter())
    ax2.xaxis.set_minor_locator(NullLocator())
    ax2.set_xticks([5, 10, 100, 1000, 10000])
    ax2.set_xticklabels(["5", "10", "100", "1000", "10000"])

    ax.set_yticks([2, 5, 10, 20, 50, 100, 200, 500, 1000, 2000, 5000])
    ax.set_yticklabels(["2", "5", "10", "20", "50", "100", "200", "500", "1000", "2000", "5000"])
    ax2.set_yticks([0.5, 1, 2, 5, 10, 20])
    ax2.set_yticklabels(["0.5", "1", "2", "5", "10", "20"])

    for axis in (ax, ax2):
        axis.grid(axis="y", which="major", color=GRID, linewidth=0.55)
        axis.set_axisbelow(True)
        axis.spines["top"].set_visible(False)
        axis.spines["right"].set_visible(False)
        axis.tick_params(labelsize=7.6)
        axis.yaxis.set_minor_locator(NullLocator())

    fig.subplots_adjust(left=0.095, right=0.985, top=0.975, bottom=0.105)
    fig.savefig(out_path, dpi=DPI, facecolor="white", metadata={"Software": "paper/make_figures.py"})
    plt.close(fig)


def main() -> None:
    configure_matplotlib()
    paper_dir = Path(__file__).resolve().parent

    rows, scan_seconds = scan_families()
    first_winners = [r for r in rows if r.winner == "first"]
    second_winners = [r for r in rows if r.winner == "second"]
    non_sg_first = [
        r.q for r in first_winners if not is_prime_u64(2 * r.q + 1)
    ]
    max_k = max(r.first.k for r in rows)
    max_k_qs = [r.q for r in rows if r.first.k == max_k]
    max_second_j = max(r.second.max_j_seen for r in rows)
    max_second_scan = max(r.second.scanned_ell_count for r in rows)
    min_ratio_rec = min(rows, key=lambda r: r.winning_value / r.tau)

    architecture_path = paper_dir / "fig_proof_architecture.png"
    families_path = paper_dir / "fig_families.png"
    make_proof_architecture_figure(architecture_path)
    make_families_figure(rows, families_path)

    print("figure regeneration complete")
    print(f"  exact scan: primes {MIN_Q} <= q <= {Q_LIMIT}: {len(rows)} primes")
    print(f"  scan runtime_seconds: {scan_seconds:.3f}")
    print(f"  winners: first={len(first_winners)}, second={len(second_winners)}, ties=0")
    print(f"  first-family winners other than Sophie Germain primes: {non_sg_first}")
    print(f"  max first-family index k: {max_k} at q={max_k_qs}")
    print(f"  max least-j in certified second-family scan: {max_second_j}")
    print(f"  max ell count in certified second-family scan: {max_second_scan}")
    print(
        "  minimum winning/tau ratio: "
        f"{min_ratio_rec.winning_value / min_ratio_rec.tau} "
        f"at q={min_ratio_rec.q} "
        f"(decimal {float(min_ratio_rec.winning_value / min_ratio_rec.tau):.12g})"
    )
    print(f"  wrote {architecture_path}")
    print(f"  wrote {families_path}")


if __name__ == "__main__":
    main()
