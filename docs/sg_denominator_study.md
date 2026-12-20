# Brief 39 Step 1: denominator feasibility study

Upper-bound context only. Everything on this page is numerical evidence or
asymptotic heuristics; the only statements labelled *proved* anywhere in the
project are the Lean theorems themselves. The status labels below use exactly
the three words *numerical*, *asymptotic*, *proved*.

## Exact D and the candidate sums

`scripts/brief39_denominator.rs` recomputes, from scratch with a smallest-prime-factor
sieve up to `2^24`:

- `D_exact(R) = Σ_{d ≤ R, squarefree} g(d)` with `g(2) = 1`, `g(p) = 2/(p−2)`,
  the exact truncated Selberg denominator for `z ≥ R`;
- `sgHsum(R) = Σ_{n ≤ R} sgH(n)`;
- `HA/HB/HC(R) = Σ_{n ≤ R} h(n)` for the three candidate multiplicative
  minorants of `sgH` (exact at the small primes indicated, `τ`-type
  `(j+1)/p^j` at the rest).

Output: `data/brief39_denominator_tables.csv`. The exact values reproduce the
reviewer's table (`k = 8: 24.797`, `12: 45.607`, `16: 72.300`, `20: 104.823`,
`22: 123.267`). The minorant property is visible in the data: every candidate
column sits below `sgHsum`, which sits below `D_exact`.

Confirmation against Lean's `truncatedSelbergDenominator` is **not possible**
by evaluation: it is a noncomputable real-valued definition (an
`ArithmeticFunction ℝ` sum), so neither `#eval` nor `norm_num` can evaluate
it. The exact comparison is therefore numerical only.

## Candidate closed forms (`c₂ (kℓ)² + c₁ (kℓ) + c₀`, all `k ≥ 0`)

| candidate | exact at | c₂ | c₁ | c₀ | status | min margin (k) | margins at k = 22, 23, 24 |
|---|---|---|---|---|---|---|---|
| A | 2, 3 | 1/3 | 2/5 | 2/5 | *numerical* | 0.600 (k = 0) | 2.66, 2.73, 2.80 |
| B | 2, 3, 5 | 0.345 | 2/5 | 2/5 | *numerical* | 0.600 (k = 0) | 3.15, 3.34, 3.54 |
| C | 2, 3, 5, 7 | 0.35 | 2/5 | 2/5 | *numerical* | 0.600 (k = 0) | 3.30, 3.55, 3.80 |

Each form holds at every tested `k = 0…24`; the minimum margin and its `k` are
in the table (full data in `data/brief39_fits.csv`). For A the margins are
still increasing at the top of the scan; this is comfortable but not evidence
beyond `k = 24`.

*Asymptotic* labels: the leading-coefficient estimate from the scan (fitting
`H(2^k)/(kℓ)² ≈ c₂ + b/(kℓ)` on `k = 16…24`) is `0.325` for A, `0.345` for B,
`0.354` for C, and `0.376` for the exact `D`. Independently, a convolution
heuristic predicts the leading coefficient of A's sum exactly: the odd `τ/n`
sum has leading coefficient `1/8` (since `Σ_{n≤x} τ(n)/n ~ (log x)²/2` and the
2-adic convolution multiplies by `Σ (a+1)/2^a = 4`); removing the factor at 3
divides by `Σ (b+1)/3^b = 9/4`, giving `1/18` for the coprime-to-6 sum; the
exact 2,3 convolution then multiplies by `(Σ 2^{-a})(Σ (2/3)^b) = 2·3 = 6`,
giving `6/18 = 1/3`. So the fitted `c₂ = 1/3` for A is *asymptotic*-compatible
in the sense that its leading coefficient matches the expected growth
coefficient `1/3` exactly. Nothing here is *proved*; that is Step 2's job.

## Covers (`fixedDyadicIntervalConstantClean` with `D_k` replaced by the forms)

The cover optimiser (`scripts/brief39_cover_study.py`) minimises the maximum
piece constant over integer partitions of `[a₀, 99)`, with the small-range
counting bound `x/10 + 6` below `2^{a₀}` and the same nine-digit rational
bounds on `ℓ` that Lean uses. Output: `data/brief39_covers.csv`.

| form | best all-x constant | cutover a₀ | small-range part | best `x ≥ 2^99` |
|---|---:|---:|---:|---:|
| clean (Brief 36 D) | 86.8 | 41 | 86.8 | 41.7 |
| A | **78.7** | 38 | 75.4 | 40.0 |
| B | 76.7 | 38 | 75.4 | 40.0 |
| C | 75.9 | 38 | 75.4 | 40.0 |

The `x ≥ 2^99` values are floored at 40 because the `2^160` tail is unchanged;
the refined pieces inside `[99, 160)` are all below 40 for every candidate.
For comparison, re-proving the `2^160` tail with the refined denominator would
give a main coefficient about `(29/10)²/(1/3) ≈ 25.2` plus error and height
terms (about 2), i.e. a tail near 28 — planning information only, not part of
the cover decision.

Candidate A's cover (worst pieces in parentheses):

```text
small x < 2^38:   (38ℓ)²/10 + 6 ≈ 75.4
k on [a,b):       (7;38,39) 77.9   (7;39,40) 78.7*   (8;40,41) 75.2
                  (8;41,43) 75.9   (9;43,46) 77.5    (10;46,50) 75.6
                  (11;50,58) 77.6  (14;58,72) 78.0   (19;72,99) 78.4
x ≥ 2^99:         48 ≤ 78.7 (the existing tail; refined 2^99 pieces are lower)
```

## Constant attribution

`data/brief39_attribution.csv` splits the worst piece of each cover into main
term `(bℓ)²/D_k`, divisor-remainder term, height term, and the small-range
counting contribution. For candidate A's worst piece `(k; a, b) = (7; 39, 40)`:

| part | value | share |
|---|---:|---:|
| main term `(bℓ)²/D_k` | 75.45 | 95.9% |
| divisor remainder `(2^k)²(2kℓ+1)⁵(bℓ)²/2^a` | 3.22 | 4.1% |
| height `(2^k+1)(bℓ)²/2^a` | ≈ 0.0001 | ~0% |
| total piece | 78.67 | |
| small-range counting contribution `(38ℓ)²/10 + 6` | 75.38 | 95.8% of the all-x constant |

The loss from the rational bounds `0.6931471803 ≤ ℓ ≤ 0.6931471808` is below
`10⁻³` everywhere (the nine-digit bounds are tight). Two observations: the main
term dominates every piece, so the denominator improvement translates almost
directly into the constant; and the small-range counting bound contributes
nearly as much as the worst sieve piece, so further improvement would also need
a better small-range input, not only a better `D`.

## Error-term sensitivity (information only, for planning Brief 40)

Same optimiser, candidate A, with the error term `R²(2 log R + 1)^e`:

| e | best all-x constant |
|---:|---:|
| 5 (status quo) | 78.7 |
| 4 | 65.0 |
| 3 | 53.8 |
| 2 | 42.5 |

This is not to be formalised in Brief 39.

## Checkpoint decision

**Proceed with candidate A** — the simplest candidate (fewest special primes:
2 and 3 only), whose all-x constant 78.7 is at most 85. Candidates B and C
give only 2–3 points more and each costs an additional special prime in the
formalisation. The form to prove in Step 2 is

```text
D(z, 2^k) ≥ (kℓ)²/3 + 2(kℓ)/5 + 2/5        for all k ≥ 0, 2^k ≤ z,
```

status *numerical* at this point, with minimum margin 0.60 over the scan and
increasing margins at the top of it. The target all-x constant for Step 3 is
the cover constant 78.7, to be proved as a numeral endpoint (79 or as the
cover allows), with the cover above.

## Step 2/3 outcome and deviations (added at Step 4)

The refined denominator bound was formalised in `lean/PsiQ2/SophieGermain/DenominatorRefined.lean`
and applied in `RefinedInterval.lean`/`AllX.lean`. Deviations from the Step 1 plan, all forced
by the exact-recursion machinery:

1. **Coefficients are explicit real expressions, not rationals.** The strip-3 exact recursion
   `sgHOddSum N = sgHCop6Sum N + (2/3)·sgHOddSum (N/3)` is solved by exact-equality matching of
   the quadratic, linear and constant coefficients. Because the floor conversion needs a padded
   shift `s = log(10/3) > log 3`, the linear and constant coefficients inherit `log`-terms:
   `g1 = 3t1 − (2/3)s`, `g0 = 3t0 + s²/3 − 2·g1·s`, and the strip-2 fixed point gives
   `f1 = 2g1 − (2/3)log 2 ≈ −0.2153`, `f0 ≈ 2.8422`. The leading coefficient `1/3` is exactly
   rational. The theorem is stated with these explicit real coefficients.
2. **Shape and range.** The proved theorem keeps the geometrically decaying correction term:
   `D(z,2^k) ≥ (kℓ)²/3 + f1(kℓ) + f0 − 4/2^k` for `k ≥ 2` (not all `k ≥ 0`). The correction is
   preserved exactly by the strip-2 recursion and is negligible in the cover window
   (`4/2^7 = 0.031` at the smallest `k` used). All covers use only `k ≥ 7`.
3. **Achieved all-x constant 84 against the Step 1 numerical 78.7.** The Step 1 covers used the
   *exact* `D` values (or exact-candidate closed forms). The formalised construction is a uniform
   closed-form minorant, and its within-window values sit below the exact recursion: for example
   at `k = 7` the proved form gives `≈ 9.61` against the exact `≈ 9.99`. The loss is structural —
   the exact-equality solution absorbs none of the slack that the true sums develop — plus the
   padded floor conversion. The worst cover piece is `(7; 39, 40)` at `≈ 83.2` with the tight
   rational `log 2` bounds; the margins to 84 are documented per piece below. The engineering
   criterion (all-x constant at most 85) is met. Closing the remaining gap to 78.7 would need a
   construction that captures in-window slack, not just asymptotic-exact coefficients — a
   possible Brief 40 direction, alongside the error-exponent sensitivity of Step 1.
4. **The `x ≥ 2^99` endpoint improves to 40 as planned**, using refined pieces
   `(30; 99, 106)`, `(33; 106, 117)`, `(38; 117, 134)`, `(45; 134, 160)` inside the dyadic tail
   and the existing `piSG_le_40_of_two_pow160_le` from `2^160`. The `2^160` tail itself was not
   re-proved, as permitted.

Cover used for `piSG_le_84_of_two_le` (surrogate-accurate values, tight `log 2` bounds):

| piece `(k; a, b)` | constant | margin to 84 |
|---|---:|---:|
| small `x < 2^38` (`x/10 + 6`) | 75.38 | 8.62 |
| (7; 38, 39) | 82.18 | 1.82 |
| (7; 39, 40) | 83.23 | 0.77 |
| (8; 40, 41) | 80.44 | 3.56 |
| (8; 41, 43) | 81.64 | 2.36 |
| (9; 43, 45) | 80.19 | 3.81 |
| (9; 45, 48) | 80.24 | 3.76 |
| (10; 48, 53) | 81.42 | 2.58 |
| (12; 53, 62) | 82.49 | 1.51 |
| (15; 62, 78) | 83.15 | 0.85 |
| (19; 78, 99) | 81.52 | 2.48 |
| `x ≥ 2^99` (existing 48) | 48 | 36 |

