# Brief 40 Step 1: the divisor-remainder study

Status of every inequality here uses the labels *numerical*, *asymptotic*,
*proved-route*, *proved* exactly as the brief defines them. Nothing on this
page is called proved except where Step 2 has discharged it.

## Exact `S6` scan

`scripts/brief40_s6_sieve.rs` (original code written for this repository, no
external source) computes `S6(y) = Σ_{d ≤ y, squarefree} 6^{ω(d)}` exactly by a
parallel segmented sieve. Output in `data/brief40_s6_table.csv`, `y = 2^j` for
`j = 8 … 32`. The scan took minutes on 12 cores; `2^38` was not attempted —
the segmented sieve is linear in `y` and `2^38` is 64 times the `2^32` work.
The scan is evidence only; the formal proof does not depend on it.

Reviewer cross-check (exact agreement at all three reviewer values):

| y | crude / exact | reviewer's rounded value |
|---:|---:|---:|
| 2^10 | 510.275 | ≈ 510 |
| 2^16 | 1284.979 | ≈ 1 285 |
| 2^25 | 2754.951 | ≈ 2 755 |

The ratio crude/exact grows roughly linearly in `log y` through the scan
(reaching 3983 at `2^32`), consistent with the missing `1/5!` times the Euler
product. The Euler-product constant `C = ∏_p (1 − 1/p)^6 (1 + 6/p) ≈ 0.002`
remains a heuristic observation only; nothing below uses it.

## Candidate A (baseline)

`B(y) = y (log y + 1)^5`, the existing proved bound. Status: *proved*
(Brief 33, `sum_squarefree_six_pow_primeFactors_card_le`). Recomputed margins
against exact `S6` are the ratios in the scan table (510–3983 in the window).

## Candidate B (restore the `1/5!`) — CHOSEN

**Exact proposed inequality.** For all real `y ≥ 1`:

```text
S6(y) ≤ T₆(y) ≤ y · Q₆(log y),
Q₆(x) = x⁵/120 + (5/24) x⁴ + (5/3) x³ + 5 x² + 5 x + 1
```

where `T₆(y) = Σ_{n ≤ y} τ₆(n)` and `τ₆(n)` counts ordered factorisations of
`n` into six positive integer factors.

**Constants.** Every coefficient is an explicit rational: `1/120`, `5/24`,
`5/3`, `5`, `5`, `1`. There are no unspecified lower-order terms.

**Range.** All real `y ≥ 1`. No cutoff. At `y = 1` both sides equal 1. Every
`k` in the cover therefore satisfies the range condition automatically.

**Status: proved-route.** The full argument:

*Step 0.* For squarefree `d`, `τ₆(d) = 6^{ω(d)}` (each prime factor of `d`
chooses one of the six slots). Hence
`S6(y) = Σ_{d sqfree} τ₆(d) ≤ Σ_{d ≤ y} τ₆(d) = T₆(y)`.
Already in the library: `tauSix_eq_six_pow_primeFactors_card_of_squarefree`.

*Step 1.* The weighted harmonic sums. For `j ≥ 0` and real `y ≥ 1` write

```text
W_j(y) := Σ_{1 ≤ d ≤ y} (1/d) (log(y/d))^j
```

Then `W_j(y) ≤ (log y)^{j+1}/(j+1) + (log y)^j`. Proof, fully discrete, no
integrals:

- for `d ≥ 2`, `log(d/(d−1)) = −log(1 − 1/d) ≥ 1/d`, from mathlib's
  `log x ≤ x − 1` applied at `x = 1 − 1/d`;
- for `A > B ≥ 0` and natural `j`,
  `A^{j+1} − B^{j+1} = (A − B)(A^j + A^{j−1}B + … + B^j) ≥ (j+1) B^j (A − B)`,
  pure algebra (geometric factorisation; each of the `j+1` terms is `≥ B^j`);
- applying this with `A = log(y/(d−1))`, `B = log(y/d)` and
  `A − B = log(d/(d−1)) ≥ 1/d`:

```text
(1/d)(log(y/d))^j ≤ [ (log(y/(d−1)))^{j+1} − (log(y/d))^{j+1} ]/(j+1)
```

- summing `d = 2 … ⌊y⌋` telescopes the right-hand side to
  `[(log y)^{j+1} − (log(y/⌊y⌋))^{j+1}]/(j+1) ≤ (log y)^{j+1}/(j+1)`;
  the `d = 1` term contributes `(log y)^j`.

*Step 2.* The convolution induction. `τₖ = 1 * τₖ₋₁` gives, by rearrangement
of the finite double sum,

```text
Tₖ(y) = Σ_{d ≤ y} Tₖ₋₁(y/d)
```

Base `T₁(y) = ⌊y⌋ ≤ y`, so `Q₁(x) = 1`. Induction step: if
`Tₖ₋₁(u) ≤ u·Qₖ₋₁(log u)` for all `u ≥ 1`, then

```text
Tₖ(y) ≤ Σ_{d ≤ y} (y/d) Qₖ₋₁(log(y/d))
      = y · Σ_i q_{k−1,i} W_i(y)
      ≤ y · Σ_i q_{k−1,i} [ (log y)^{i+1}/(i+1) + (log y)^i ]
```

so the coefficients propagate by `q_{k,m} = q_{k−1,m−1}/m + q_{k−1,m}`
(out-of-range indices read as zero). Iterating from `q_{1,0} = 1`:

| k | Qₖ coefficients (x⁰ … x^{k−1}) |
|---|---|
| 1 | 1 |
| 2 | 1, 1 |
| 3 | 1, 2, 1/2 |
| 4 | 1, 3, 3/2, 1/6 |
| 5 | 1, 4, 3, 2/3, 1/24 |
| 6 | 1, 5, 5, 5/3, 5/24, 1/120 |

The leading coefficient is `1/(k−1)!` at each stage — the `1/5!` is restored
by the induction itself, not fitted.

*Step 3.* Brute-force confirmation (evidence only): exact enumeration of
`τ₆` and squarefree `6^ω` up to `y = 200 000` gives `min B(y)/T₆(y) = 1.000`
(equality at `y = 1`) and `min B(y)/S6(y) = 1.000` over the range; the window
ratios in the exact scan are:

| y | B(y)/S6(y) exact |
|---:|---:|
| 2^14 | 32.8 |
| 2^20 | 45.9 |
| 2^26 | 58.0 |
| 2^32 | 69.0 |

Minimum numerical margin over the scan: `min(B/S6 − 1) = 0` at `y = 1`
(equality), and `≥ 17.6` throughout the cover window `y ≥ 2^14`. The bound is
comfortably feasible, not barely surviving.

**Auxiliary lemmas still needed** (each stated precisely):

1. `one_div_le_log_ratio`: for natural `d ≥ 2`, `(1/d : ℝ) ≤ log(d/(d−1))`.
2. `pow_succ_sub_factor`: for reals `A ≥ B ≥ 0` and natural `j`,
   `(j+1) * B^j * (A − B) ≤ A^{j+1} − B^{j+1}`.
3. `weighted_harmonic_le` (the `W_j` bound above), for `j = 0, 1, 2, 3, 4`
   — a single parametric theorem is fine.
4. `tauSix_convolution`: `Σ_{n ≤ y} τ₆(n) = Σ_{d ≤ y} T₅(⌊y/d⌋)` — the
   finite rearrangement, building on the existing `positiveMulTupleLE`
   machinery in `SharpenedError.lean` (the head-coordinate fiber recursion
   `card_positiveMulTupleLE_succ_le_sum` is already the combinatorial form).
5. The induction assembly `sum_tauSix_le_refined`: `T₆(y) ≤ y·Q₆(log y)` for
   real `y ≥ 1`.
6. `sum_squarefree_six_pow_le_refined`: `S6(y) ≤ y·Q₆(log y)` from 5 and the
   existing squarefree equality.

**The resulting cover** appears below; it uses precisely this inequality and
nothing else.

## Candidate C (extract small primes) — not chosen

Extracting `e | 210` needs residue-class chains mod 210 in the style of
Brief 39's coprime-to-6 machinery, run inside the convolution induction —
substantially more formalisation than candidate B, whose induction uses no
residue classes at all. The checkpoint instructs the simplest candidate that
meets the criterion; candidate B meets it, so C is recorded as a possible
later refinement only. Its expected additional gain in the window is a
constant factor in the divisor-remainder term, which the attribution shows is
already down to 4% of the worst piece — the marginal value is small.

## `F_B(k)` table

`F_B(k) = Ecrude_k / Ecand_k` with `Ecand_k = B(2^{2k})`, per the brief's
definition. Full table in `data/brief40_fb.csv`.

| k | F_B(k) | k | F_B(k) |
|---:|---:|---:|---:|
| 7 | 30.5 | 15 | 55.5 |
| 8 | 34.5 | 20 | 65.4 |
| 9 | 38.2 | 25 | 72.7 |
| 10 | 41.6 | 30 | 78.3 |

`min_{7 ≤ k ≤ 30} F_B(k) = 30.495` at `k = 7`. The values are per-`k` local
quantities and the optimiser uses `Ecand_k` per piece, never a uniform `F`.

## Covers (candidate B, proved-route)

Optimiser: `scripts/brief40_cover_study.py`, using the proved refined
denominator surrogate of Brief 39 and `Ecand_k` per piece. Output
`data/brief40_covers.csv`, attribution `data/brief40_attribution.csv`.

Best all-x constant: **63.842** at cutover `a₀ = 32` (small-range part 55.2,
non-binding). Cover:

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

**Constant attribution of the worst piece** `(7; 34, 35) = 63.842`:

| component | value | share |
|---|---:|---:|
| main term `(bℓ)²/D` | 61.256 | 95.9% |
| divisor remainder `Ecand·(bℓ)²/2^a` | 2.586 | 4.1% |
| height `(2^k+1)(bℓ)²/2^a` | ≈ 0.000 | 0.0% |

The divisor-remainder term is no longer the binding constraint; the main term
(denominator `D`) is. Further remainder improvements cannot move the all-x
constant much below this cover's value — consistent with the reviewer's
`F = 1000 → ≈ 47` saturation row being far away, since at `F ≈ 30–78` the
remainder share is already small.

`x ≥ 2^99` with candidate-B error (tail unchanged at 40): pieces
`(33; 99, 116) = 39.6`, `(40; 116, 143) = 39.8`, `(45; 143, 160) = 38.4` —
the endpoint stays at 40 until Step 3 lowers the tail.

## Independent recomputation

`scripts/brief40_cover_independent.rs` reimplements the optimiser from first
principles in Rust (no shared code). Result: best all-x constant **63.842**
at cutover `a₀ = 32`, identical cover, agreeing with the Python optimiser to
all printed digits (in particular to 3 significant figures).

## Checkpoint decision

1. Candidate B is *proved-route*: explicit inequality, explicit rational
   constants, range `y ≥ 1`, written-out proof, auxiliary lemmas listed. ✓
2. All-x constant **63.842 ≤ 70**. ✓
3. Independent recomputation agrees. ✓
4. Remaining formalisation obligations: the six lemmas listed under
   candidate B, then the packaging chain of Step 2. ✓

**Decision: proceed to Step 2 with candidate B.** It is the simplest
candidate (no special primes at all, a single induction) and meets every
criterion. Candidate C is not needed.

## Formalisation outcome (Steps 2–4)

The candidate-B bound was formalised exactly as proposed, with one deviation
in form but not in content: the packaged polynomial `Q₆` is the unshifted
`x⁵/120 + 5x⁴/24 + 5x³/3 + 5x² + 5x + 1` (the Step 1 cover was recomputed
with exactly this polynomial before the checkpoint, so no numbers changed).
The range is every `y ≥ 1`; no cutoff was needed, because the induction base
`card_positiveMulTupleLE_one_le` is exact at level 1.

- `SophieGermain/SharpenedErrorRefined.lean`:
  `sum_squarefree_six_pow_primeFactors_card_le_refined` — proved.
- `SophieGermain/SharperUpperBoundRefined.lean`: the sieve interface, with
  `sgRemPoly6` naming the polynomial so the error stays a single atom in
  linear arithmetic.
- `SophieGermain/RefinedInterval40.lean`, `AllX40.lean`: the fixed-interval
  packaging and the all-x endpoints **64** (intermediates 70, 80). The worst
  piece is `(7; 34, 35)` at 63.84 with the tight rational `log 2` bounds,
  matching the Step 1 optimiser value 63.842 — the surrogate instances are
  exact rational arithmetic, so the numerical cover and the proved cover
  agree to all digits.
- `SophieGermain/RefinedTail.lean`: the refined `2^160` tail at **28**
  (quadratic-only coefficient `a = 13/40`, main `(29/10)²/(13/40) ≤ 26`,
  total `26 + 1 + 1`) and the `x ≥ 2^99` endpoint at **30** (nine refined
  pieces, worst `(32; 99, 100)` at 29.98).
- `SophieGermain/SmallRange210.lean`: the optional mod-210 count
  `piSG x ≤ x/14 + 79/14`, exact-count constant derived per residue
  (tight at `x ≡ 89 (mod 210)`); not used in any cover, since the small
  range is not the binding constraint (40.8 vs pieces at 63.8).
