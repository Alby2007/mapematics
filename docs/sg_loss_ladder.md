# The loss ladder for the denominator (Brief 41)

This note records the Brief 41 investigation: the small-range cutover win
(Workstream 1) and the loss ladder for the truncated Selberg denominator `D`
(Workstream 2). It is upper-bound work only.

## Baseline (T0)

Constants as proved at tag `brief-40`:

| endpoint | constant | theorem |
|---|---:|---|
| all `x ≥ 2` | 64 | `piSG_le_64_of_two_le` |
| all `x ≥ 2` (intermediate) | 70 | `piSG_le_70_of_two_le` |
| all `x ≥ 2` (intermediate) | 80 | `piSG_le_80_of_two_le` |
| `x ≥ 2^99` | 30 | `piSG_le_30_of_two_pow99_le` |
| `x ≥ 2^160` | 28 | `piSG_le_28_of_two_pow160_le` |

The Brief 40 all-x cover (small range `x/10 + 6` below `2^32`, refined
remainder `y·Q₆(log y)`, proved refined denominator `L²/3 + f1·L + f0 − 4/2^k`):

| piece `(k; a, b)` | constant |
|---|---:|
| (7; 32, 33) | 63.65 |
| (7; 33, 34) | 62.69 |
| (7; 34, 35) | 63.84 ← worst |
| (8; 35, 36) | 61.33 |
| (8; 36, 38) | 63.38 |
| (9; 38, 40) | 61.71 |
| (9; 40, 42) | 60.98 |
| (10; 42, 46) | 62.81 |
| (11; 46, 51) | 62.64 |
| (13; 51, 59) | 62.28 |
| (16; 59, 72) | 62.25 |
| (21; 72, 95) | 63.15 |
| (22; 95, 99) | 61.11 |
| tail `x ≥ 2^99` | 30 (enlarged to 64 for the all-x assembly) |

The small-range contribution at the cutover `2^32` was `(32ℓ)²/10 + 6 ≈ 55.2` — non-binding.
The worst piece's attribution: main term `(bℓ)²/D_k ≈ 61.26` (96%), remainder
share `≈ 2.59` (4%). What binds the cover is `D`, not the remainder.

## Workstream 1: the small-range win (numerics)

Script: `scripts/brief41_ws1_cover.py`; raw cover: `data/brief41_ws1_covers.csv`.
The small-range cost model is exactly what the Lean wrapper
`piSG_le_of_small_range` uses: `(a₀·ℓhi)²/q + c₀` at cutover `2^a₀`. Piece
constants use the proved refined-`D` surrogate and the proved refined remainder
`Ecand_k = 2^{2k}·Q₆(2kℓhi)`, nine-digit rational `log 2` bounds.

### Results

| small range | best cutover | pieces | small | all-x |
|---|---:|---:|---:|---:|
| `x/10 + 6` (Brief 40) | `2^32` | 63.842 | 55.198 | **63.842** |
| `x/14 + 79/14` (Brief 40 Step 4) | `2^39` | 58.108 | 57.841 | **58.108** |

The reviewer's 58.1 at cutover `2^39` is confirmed to all printed digits
(58.108). At the optimum both constraints are nearly binding: pieces 58.108,
small range 57.841. The best round numeral the cover permits is **59**
(worst piece 58.108 > 58). No intermediates are useful: the gap to the
existing 64-endpoint is five numerals, and any numeral in between is a trivial
corollary of either endpoint.

Cover at cutover `2^39` (target ≈ 58.11):

| piece `(k; a, b)` | constant | main | remainder | height |
|---|---:|---:|---:|---:|
| (9; 39, 40) | 57.44 | 53.17 | 4.27 | 0.00 |
| (9; 40, 41) | 58.11 ← worst | 55.87 | 2.24 | 0.00 |
| (10; 41, 42) | 55.88 | 48.84 | 7.05 | 0.00 |
| (10; 42, 44) | 57.47 | 53.60 | 3.87 | 0.00 |
| (11; 44, 47) | 58.00 | 51.60 | 6.40 | 0.00 |
| (12; 47, 51) | 57.16 | 51.84 | 5.32 | 0.00 |
| (13; 51, 56) | 56.10 | 53.89 | 2.21 | 0.00 |
| (15; 56, 65) | 58.10 | 55.42 | 2.68 | 0.00 |
| (19; 65, 79) | 57.23 | 51.87 | 5.36 | 0.00 |
| (23; 79, 99) | 56.28 | 55.98 | 0.30 | 0.00 |
| tail `x ≥ 2^99` | 30 (enlarged) | | | |

Attribution of the worst piece `(9; 40, 41)`: main term 96.1%, divisor
remainder 3.9%, height negligible. The denominator is still the whole game.

Best `x ≥ 2^99` constant (refined remainder, proved `D`, tail 28): **29.42**,
floored by the first piece `(33; 99, 100)` = 29.424 — the best round numeral
stays 30, matching the existing endpoint. (Brief 40's cover used `(32; 99, 100)`
at 29.98; the optimizer's `(33; 99, 100)` at 29.42 is cheaper but changes no
round numeral.)

### The mod-2310 analysis (exact count)

Admissible classes: the 15 classes of 210 with `n ≢ 0, 5 (mod 11)` added —
`15·9 = 135` classes of 2310, density `135/2310 = 9/154` (derived by exact
enumeration, not assumption). The maximum excess of the admissible count over
`(9/154)x` is periodic with period 2310; exact scan over full periods gives
excess numerator `6045/2310 = 403/154 ≈ 2.617`, tight at `x ≡ 1769 (mod 2310)`
(count 106 there). Scan method cross-checked against the proved mod-210 value:
it reproduces excess numerator 345 at residue 89, i.e. exactly `23/14`. Adding
the five exceptional primes `2, 3, 5, 7, 11`:

```
piSG(x) ≤ (9/154)·x + 1173/154        c₀ = 1173/154 ≈ 7.61
```

Sweep with this small range: best all-x **55.882** at cutover `2^41`
(pieces 55.882 binding, small 54.817 just below). Improvement over the mod-210
optimum: **2.23** — the numbers show it helps by at least 1, so a Lean proof is
warranted if compile cost is acceptable. Note the slack: at cutover `2^41` any
`c₀ ≤ 8.7` still permits numeral 56; the tight constant is 7.61. Numeral at
`2^42` is impossible regardless (would need `c₀ ≤ 6.5 < 7.61`).

## Workstream 2.1: the loss ladder (numerics)

Scripts: `scripts/brief41_ladder.rs` (exact tables), `scripts/brief41_ceiling_covers.py`
(covers), independent recomputation in Rust (scratch `indep_cover.rs`).
Data: `data/brief41_ladder.csv`, `data/brief41_gapmass.csv`.

### Rung definitions

For dyadic `R = 2^k`, with `sgH(p^j) = ν(p)^j`, `ν(2) = 1/2`, `ν(p) = 2/p`:

- **D_exact** — the exact truncated Selberg denominator `Σ_{rad(n) ≤ R} sgH(n)`
  (radical expansion, summed exactly over squarefree kernels).
- **T(M, R)** — the recursion-indexed minorant: `Σ_{n ≤ MR, rad(n) ≤ R} sgH(n)`,
  computed by exact recursion over the exponent vectors of 2 and 3 with
  leaf-only attribution (each integer counted exactly once). `T(1, R) = sgHsum`.
  `T2 = T(2, R)` is the first rung with nonsquarefree mass in `(R, 2R]`.
- **sgHsum** — `Σ_{n ≤ R} sgH(n)`, the initial-segment sum (all `n`, including
  nonsquarefree).
- **HA / HB / HC** — the multiplicative minorants of the strip recursion
  (exactness at the first 1/2/3 primes respectively, per the Brief 39/40
  hierarchy; HA is the cop6-exact form actually proved).
- **proved** — the proved uniform closed form `L²/3 + f1·L + f0 − 4/2^k`,
  `f1 ≈ −0.21533`, `f0 ≈ 2.84221` (Brief 39).

### Exact table (selected k; full data in the CSV)

| k | D_exact | T2 | sgHsum | HA | proved |
|---:|---:|---:|---:|---:|---:|
| 7 | 20.34 | 13.33 | 11.81 | 11.64 | 9.61 |
| 10 | 34.44 | 23.75 | 21.51 | 20.95 | 17.36 |
| 14 | 58.21 | 42.64 | 39.39 | 37.76 | 32.14 |
| 19 | 96.14 | 74.35 | 69.80 | 65.93 | 57.82 |
| 22 | 123.27 | 97.72 | 92.40 | 86.68 | 77.07 |

These match the reviewer's reference values exactly (k=10: 34.4/21.5; k=14:
58.2/39.4; k=19: 96.1/69.8). Brute-force cross-check by independent sieve
agrees to six digits (residual differences are f64 summation-order noise
below `1e-9`, tolerance-verified).

**Algorithm.** The tables are not computed by iterating over integers. For
`D_exact` the squarefree kernels `d ≤ R` are enumerated and each contributes
`g(d) = ∏_{p|d} g(p)` exactly. For `T(M, R)` the recursion enumerates the
exponent vectors of 2 and 3 down a tree of frames `(a, b)` — at each frame the
cofactor range `(R/(2^a 3^b), MR/(2^a 3^b)]` is scanned only over integers
coprime to 6 — with **leaf-only attribution** (each integer's weight is
attributed exactly once, at the leaf frame of its exact 2- and 3-exponents;
an earlier version attributing once per frame double-counted and was
discarded). Self-check: `T(1, R)` reproduces `sgHsum(R)` exactly.
`D_rad(R) = Σ_{n : rad(n) ≤ R} sgH(n)` is confirmed equal to `D_exact`
numerically: capped enumerations (exponent vectors with `n ≤ 2^cap`) converge
to `D_exact` from below as the cap grows (k=10: 33.13 at cap `2^20`, 34.15 at
cap `2^26`, exact 34.44 — the tail is dominated by high powers of 3), and the
exact equality is the geometric-series identity `Σ_{e≥1} ν(p)^e = ν(p)/(1−ν(p)) = g(p)`.

### Ratios at consecutive rungs

| k | D/T2 | T2/sgHsum | sgHsum/HA | sgHsum/HB | sgHsum/HC | HA/proved | D/proved |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | 1.526 | 1.129 | 1.014 | 1.003 | 1.001 | 1.211 | 2.116 |
| 10 | 1.450 | 1.104 | 1.027 | 1.009 | 1.003 | 1.207 | 1.984 |
| 14 | 1.365 | 1.083 | 1.043 | 1.017 | 1.007 | 1.175 | 1.811 |
| 19 | 1.293 | 1.065 | 1.059 | 1.024 | 1.011 | 1.140 | 1.663 |
| 22 | 1.261 | 1.058 | 1.066 | 1.028 | 1.013 | 1.125 | 1.599 |

Each ratio has the larger sum in the numerator: `D_exact/T2` is the mass above
the truncation `n ≤ 2R`; `T2/sgHsum` is the nonsquarefree mass in `(R, 2R]`;
`sgHsum/HA,HB,HC` are the multiplicative-minorant losses; `HA/proved` is the
uniformisation/telescoping loss. Their product telescopes to the last column
`D_exact/proved` (verified numerically: product and direct ratio agree to all
printed digits at every k).

### Residuals `D_exact − T(M, R)` (absolute, and share of `D_exact`)

| k | M=2 | M=4 | M=8 | M=16 | M=64 |
|---:|---:|---:|---:|---:|---:|
| 10 | 10.69 (31.0%) | 8.64 (25.1%) | 6.90 (20.0%) | 5.52 (16.0%) | 3.46 (10.0%) |
| 19 | 21.79 (22.7%) | 17.69 (18.4%) | 14.22 (14.8%) | 11.43 (11.9%) | 7.24 (7.5%) |

The missing mass decays slowly in M — it is spread over scales, not
concentrated just above R. Full residuals for all k are in the CSV.

Reading: the multiplicative minorants are nearly tight (`sgHsum/HA ≤ 1.07` —
exactness at 2 and 3 costs almost nothing, the Brief 39 design choice was
correct). The two structural losses are (i) `HA/proved ≈ 1.12–1.21` — the
uniform-closed-form slack, the dominant loss below `sgHsum`; and
(ii) `D/T2 ≈ 1.26–1.53` — the nonsquarefree mass beyond `2R`, which no small
fixed truncation captures: the residual `D − T(M,R)` shrinks only slowly in M
(at k=19, `T2` leaves 22.7% of D missing, `T4` 18.4%, `T64` still 7.5%).

### Where the missing mass lives

Exact gap decomposition (`data/brief41_gapmass.csv`), share of
`D_exact − sgHsum` by divisibility class of the witness `n`:

| k | div by 4 | div by 9 | div by 25 |
|---:|---:|---:|---:|
| 10 | 32.9% | 69.0% | 23.7% |
| 19 | 30.5% | 63.5% | 23.2% |

Shares by squarefullness ratio `n/rad(n) ≥ m` (overlapping classes):

| k | m=2 | m=3 | m=4 | m=6 | m=8 |
|---:|---:|---:|---:|---:|---:|
| 10 | 99.2% | 97.2% | 92.5% | 87.8% | 84.8% |
| 19 | 91.7% | 90.1% | 86.3% | 82.5% | 80.0% |

(shares overlap — classes are not disjoint). The missing mass is dominated by
powers of 3 (`div9` 63–69%) and by highly powerful `n` (`ratio ≥ 8`, i.e.
`n/rad(n) ≥ 8`, accounts for 80–85%). This is exactly the profile the spec's
suggested 4-or-9 inclusion–exclusion extension targets.

### The 4-or-9 extension mass

The inclusion–exclusion minorant for the nonsquarefree mass in `(R, 2R]`:

```
extIE = sgHsum(R) + (1/4)(S(R/2)−S(R/4)) + (4/9)(S(2R/9)−S(R/9)) − (1/9)(S(R/18)−S(R/36))
```

captures **81.3%** of the exact nonsquarefree mass in `(R, 2R]`, uniformly over
`k = 4…20` (fixed enumeration; the first scan with a spf-only squarefree test
was buggy and discarded). Equivalently `extIE` captures the mass of `n`
divisible by 4 or by 9 exactly once each, correcting the overlap.

### The proved form vs truth — the structural slack

Fits over `k = 10…24` of the exact `sgHsum` against `c2·L² + c1·L + c0`:
`c2 = 0.37553`, `c1 = 0.19153`, residuals `±0.01`. The proved form has
`c2 = 1/3 = 0.3333`, `c1 = −0.21533`. Hence:

- **leading-coefficient gap** `0.042` — the convolution heuristic predicts
  exactly `1/3` for the full sum (`1/18` cop6), but the true cop6 leading
  coefficient is `≈ 0.0602` (fit with correction terms), i.e. **8–13% above**
  `1/18 = 0.0556`. The exact-equality recursion propagates input coefficients,
  so this gap is structural in the cop6 input chains, not in the recursion.
- **linear-coefficient gap** `0.407` — the dominant loss. The true sum carries
  a *positive* linear term (`c1 ≈ +0.19`; the cop6 component's fit is even
  larger, `c1 ≈ 0.38–0.46`) while the proved form carries `−0.215`. At the
  binding scale (`L ≈ 6.9`, `k = 10`) this gap alone costs `≈ 2.8` units of
  denominator mass, against `≈ 1.5` for the leading coefficient.

Recursion-exactness relations among the fits: full `= 2·odd`, odd `= 3·cop6`
in leading coefficients — consistent with the strip structure.

## Candidates

Per the spec, three candidate reductions, with status labels.

### R1 — capture the in-window linear term of `sgHsum` — status: **asymptotic**

Idea: improve the uniform closed form toward the true `c1 ≈ +0.19`, e.g. by
exact-equality balanced coefficients with shift, tracking chain-dependent
offsets in the cop6 telescoping instead of uniform worst-case bounds.
Numerically, capturing the linear term fully (but no extension) gives covers
at the `sgHsum` ceiling. **Ceiling even at perfect capture: 50.12**
(x/14 small range) — above 50. R1 alone mathematically cannot pass the
checkpoint; it is necessary but not sufficient.

### R2 — R1 plus the extension into nonsquarefree `n ∈ (R, 2R]` — status: **numerical**

Idea: extend the cop6 recursion stripping factors 4 or 9, inclusion–exclusion
over the overlap, capturing ≈ 81% of the nonsquarefree mass in `(R, 2R]` (the
`extIE` form above) or the full `T2` mass. Numerically this is the only
family that passes 50 at high capture. Two structural obstacles, both new:

1. **Interval lower bounds.** Every bound in the existing development is an
   initial segment `Σ_{n ≤ N}`. The extension terms are interval sums
   `Σ_{n ∈ (A, B]}`; lower-bounding them by differences of initial segments
   requires *upper* bounds on initial segments, which do not exist anywhere in
   the project (the entire machinery is one-sided). Alternatively the interval
   sums must be minorized directly by restricted structured subsets — either
   way this is a new proof layer with no infrastructure.
2. **Compounding slack.** The extension terms are themselves weighted
   convolution sums whose uniform closed forms would carry the same
   leading-coefficient and linear-term losses as the base form.

The arithmetic side is exact and friendly: `sgH(4m) = sgH(m)/4` for every `m`
(since `ν(2)² = 1/4` exactly) and `sgH(9m) = sgH(m)·(4/9)` when `3 ∤ m` — the
strip-2/strip-3 recursions already handle precisely this shape. Hence
`Σ_{n ∈ (R, 2R], 4|n} sgH(n) = (1/4)·Σ_{m ∈ (R/4, R/2]} sgH(m)`: the
extension mass *is* an initial-segment-type sgH sum at quarter scale — but
over an **interval**, and the existing machinery is one-sided. This is the
exact sense in which the obstruction is the interval/initial-segment
asymmetry and not the multiplicative bookkeeping.

### R3 — exact certificates at fixed `k` — status: **not realistic even at small k**

Idea: for the binding pieces (`k = 7…12`), certify the exact `sgHsum(2^k)` (or
`T2`) by kernel computation against rational clones of the definitions,
sidestepping the uniform-form slack entirely. Measured feasibility:

- `decide` on `(925/100 : ℚ) ≤ qsgHsum 64` (`k = 6`, 64 terms): kernel
  reduction fails — not by timeout but by getting stuck inside rational
  arithmetic on `Nat.factorization`-driven definitions.
- `decide` on even the simplest factorization-driven statistic
  (`Σ_{n ≤ 64} Ω(n)`, counting prime factors with multiplicity): kernel
  reduction fails at 64 terms, because `Nat.primeFactorsList` is defined by
  well-founded recursion, which the kernel does not reduce.
- For calibration, even the mod-2310 admissibility count (a boolean predicate,
  no factorization, no rationals) times out in the kernel at a single residue
  `r = 2309` (11 s, heartbeat limit) — kernel `Finset` filtering over a few
  thousand elements is already at the edge.

Certificates would require reflective reimplementation of factorization by
structural recursion plus kernel-efficient rational arithmetic over
`2^7 … 2^12 = 128 … 4096` terms — a research-scale infrastructure project, not
a brief. `native_decide` is forbidden. R3 is therefore recorded as measured
and rejected: **not realistic beyond — or even at — very small `k`** with the
exact definitions.

## Covers per candidate (ceiling values, exact minorants, no proof loss)

Cover optimizer as in WS1 (same piece-cost model, same nine-digit `log 2`
bounds). Small-range cost `(a₀·ℓhi)²·q + c₀` with either the proved mod-210
(`q = 1/14`, `c₀ = 79/14`) or the numerical mod-2310 (`q = 9/154`,
`c₀ = 1173/154`) density. "ρ" scales the exact minorant uniformly to model
capture fraction; `dproved` is used beyond the computed table (`k > 20`).

| candidate mass | capture ρ | best all-x ceiling | at a₀ | small range |
|---|---:|---:|---:|---|
| sgHsum only | 1.0 | 50.119 | — | x/14 |
| T2 exact | 1.0 | 44.766 | 36 | mod-2310 |
| T2 exact | 0.95 | 46.880 | 36 | mod-2310 |
| T2 exact | 0.90 | 48.838 | 38 | mod-2310 |
| T2 exact | 0.88 | 49.764 | 38 | mod-2310 |
| T2 exact | 0.87 | 50.243 | 38 | mod-2310 |
| T2 exact | 0.80 | 52.874 | 39 | mod-2310 |
| T2 exact | 0.75 | 54.817 | 41 | mod-2310 |
| extIE | 1.0 | 45.494 | 36 | mod-2310 |
| extIE | 0.9 | 49.647 | 38 | mod-2310 |
| extIE | 1.0 | 47.595 | 33 | x/14 |

Independent recomputation (Rust, separate sieve and optimizer) agrees to all
printed digits — far beyond the required three significant figures.

**The threshold is sharp: passing the checkpoint requires capture ρ ≥ 0.88 of
the T2-exact mass** (with the mod-2310 small range; with the proved x/14 small
range the threshold is higher still, since the small-range cost rises and the
cutover is pushed later).

### What capture is demonstrably achievable

The only proved construction in existence (Brief 39) captures, in the binding
window:

| k | proved/sgHsum | proved/T2 |
|---:|---:|---:|
| 7 | 0.814 | 0.721 |
| 10 | 0.807 | 0.731 |
| 14 | 0.816 | 0.754 |
| 19 | 0.828 | 0.778 |

Composition arithmetic (at k=10): even if the base capture improved to 0.85
AND the extension mass were captured at 0.85 — both far beyond anything
demonstrated — the composed `ρ_total = 0.85` gives ceiling 50.32, **above 50**.
The demonstrated base capture 0.81 with a hypothetical *zero-loss* extension
(`re = 1.0`, impossible in practice) gives `ρ = 0.828` → ceiling ≈ 51.6.
Realistic composition (`rb = 0.81`, `re = 0.6–0.8`) gives `ρ ≈ 0.79–0.81` →
ceilings 52–55.

### Margins

In the best passing-hypothetical chain (T2 exact, ρ = 1, a₀ = 36, budget
44.77) the binding pieces are already tight: `(8; 36, 37)` slack 0.075,
`(8; 37, 38)` slack 0.106 — even at *perfect* capture the optimum is a knife's
edge, and any proof loss at all pushes the cost up steeply (per the ρ-sweep:
each 5% of lost capture costs ≈ 2 cover units near the threshold).

## Minimum margins of candidate closed forms

The spec asks for the minimum numerical margin of every candidate closed form
over `k = 2…24` and where it is attained.

**The proved form** sits strictly below the exact minorants everywhere:
`sgHsum − proved` has minimum **0.225 at k=3** and grows monotonically
(4.15 at k=10); `T2 − proved` minimum **0.357 at k=2**. Validity is not the
issue — capture is.

**The closed-form shape is not the bottleneck.** Least-squares fits of
`c2·L² + c1·L + c0` to the exact masses over `k = 10…24`:

| target | c2 | c1 | c0 | worst residual over k=2…24 |
|---|---:|---:|---:|---|
| sgHsum (R1) | 0.37553 | 0.19153 | 2.154 | −0.725 at k=2 |
| T2 (R2) | 0.37627 | 0.54552 | 1.908 | −0.846 at k=2 |

Residuals stay under 0.85 across the whole range — the quadratic-plus-linear
shape fits the exact masses almost perfectly. More sharply: the **best**
uniform lower form of this shape valid over `k = 7…24` achieves value-at-`k=10`
**21.50 for sgHsum** (vs exact 21.51 — 99.96% capture) and **23.52 for T2**
(vs exact 23.75 — 99% capture). So a uniform closed form *could* capture
essentially all the exact mass — easily beating the `ρ = 0.88` threshold —
if a proof existed. The entire 0.88-vs-0.81 gap is inside the proof
technology (the recursion-exact discrete construction), not in the shape of
the closed form. This is the precise sense in which the obstruction is
mathematical rather than numerical.

**Cover-chain margins** are reported above: knife-edge even at perfect capture
(0.075 slack at the binding piece).

## Checkpoint decision

The spec's checkpoint: proceed to WS2.2 only if **at least one candidate is
proved-route** (the six-item test) **and** its cover is at most 50.

**The checkpoint fails.** Precisely:

1. Passing 50 requires capture `ρ ≥ 0.88` of the T2-exact denominator mass in
   the binding window — even granting the (unproved, kernel-infeasible by
   `decide`) mod-2310 small range.
2. The only proved construction in existence captures 0.81 of the *base* sum;
   the extension machinery does not exist (no interval lower bounds anywhere
   in the project) and would compound the same structural slack on its own
   terms. No plausible composition reaches 0.88; realistic compositions sit at
   0.79–0.83.
3. R1 (linear term) alone caps at 50.12 even with perfect capture — the
   extension is mathematically necessary, not optional.
4. R3 (certificates) is measured infeasible at any `k` with kernel reduction.

Per the spec: **Workstream 2.2 is not started; the ladder is reported as a
finished result.** Workstream 3 (large-range consequences) is conditional on
2.2 and therefore also not started.

### Exact remaining formalization obligations (for the record)

A proved-route candidate passing the checkpoint would require, at minimum:

1. `intervalCop6Lower`: for the cop6-weighted chain sums, a lower bound on
   interval sums `Σ_{n ∈ (A, B], n coprime to 6, chains constrained}` uniform
   in the ratio `B/A ∈ [1, 2]` — currently nothing of the kind exists; all
   chain bounds are initial segments. Equivalently, upper bounds for the same
   initial-segment sums (to difference them).
2. `extIE4or9`: the inclusion–exclusion identity/inequality capturing the
   `4 | n` / `9 | n` nonsquarefree mass in `(R, 2R]` — arithmetic bookkeeping,
   believed routine but nontrivial (the overlap correction must avoid
   double-counting exactly).
3. `linearTermCapture`: a cop6 input-chain analysis yielding a uniform closed
   form with linear coefficient within ≈ 0.1 of the true `+0.19` — requires
   tracking chain-dependent offsets through the telescoping (the uniform
   worst-case treatment is exactly where the 0.4 gap is lost); this is the
   research-grade step.
4. `captureComposed`: assembly of 1–3 into a uniform closed form for `T2`-type
   mass with composed capture `ρ ≥ 0.88` at `k = 7…12`, valid for all k or
   dyadically composed as in Brief 39.
5. (for the sharper covers) `mod2310smallRange`: a kernel-feasible proof of
   the mod-2310 small-range bound — `decide` is measured infeasible (heartbeat
   timeout even on a single worst-case residue), so this needs a reflective or
   recursion-structured counting argument.

Items 1 and 3 are each at least Brief-39-scale pieces of mathematics; item 3
has no known proof strategy within discrete methods. The honest mathematical
statement is that the `L²/3` uniform-form technology saturates at capture
≈ 0.81–0.83 of the truncated denominator, and the remaining slack is not
engineering but analytic-number-theoretic depth.

## Status of the small ranges

- mod-210 `x/14 + 79/14`: **proved** (`piSG_le_fourteenth_add`, Brief 40),
  used in the 59-endpoint.
- mod-2310 `(9/154)x + 1173/154`: numerically exact (density and excess
  derived, cross-validated against the proved mod-210 scan) but **not
  formalized** — kernel `decide` over the 2310 residues times out (24 s
  heartbeat at `whnf` for the full scan; 11 s even for the single worst-case
  residue `r = 2309`). A feasible proof needs a recursion-structured or
  reflective counting argument; cost-benefit is unfavorable for the ≤ 3-point
  endpoint gain and it is recorded as future work.
