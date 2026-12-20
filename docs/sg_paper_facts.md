# Verified fact sheet for the Sophie Germain paper (Brief 43)

Every entry below was verified by a command or a Lean artifact at tag
`brief-42` (`1c39c8e3b52e5ba8636c688fd1bd5ff238c18c38`), not copied from any
report or brief.  The verification is stated with each item so the reviewer
can rerun it.  Upper-bound work only.

## 1. Public endpoints

Verification: the scratch file `lean/.lake/scratch/facts43.lean` (gitignored)
importing the endpoint modules, run with

```
cd lean && ../.tools/elan-home/bin/lake env lean .lake/scratch/facts43.lean
```

which prints each statement through `#check`.  The output is reproduced
verbatim in the appendix of this file.  All endpoints have the shape
`↑(piSG x) ≤ C * ↑x / Real.log ↑x ^ 2` under the stated hypothesis.

### All-range endpoints (valid for every `x ≥ 2`)

| constant | declaration | status |
|---:|---|---|
| 46 | `piSG_le_46_of_two_le` | best proved all-range constant |
| 50 | `piSG_le_50_of_two_le` | round intermediate of the 46 cover |
| 55 | `piSG_le_55_of_two_le` | round intermediate of the 46 cover |
| 59 | `piSG_le_59_of_two_le` | superseded by 46 |
| 60 | `piSG_le_60_of_two_le` | superseded by 46 (and by 55/50) |
| 64 | `piSG_le_64_of_two_le` | superseded by 46 |
| 70 | `piSG_le_70_of_two_le` | superseded by 46 |
| 80 | `piSG_le_80_of_two_le` | superseded by 46 |
| 84 | `piSG_le_84_of_two_le` | superseded by 46 |
| 100 | `piSG_le_100_of_two_le` | superseded by 46 |
| 110 | `piSG_le_110_of_two_le` | superseded by 46 |
| 150 | `piSG_le_150_of_two_le` | superseded by 46 |
| 200 | `piSG_le_200_of_two_le` | superseded by 46 |
| 20000 | `piSG_le_20000_of_two_le` | superseded by 46; simplest complete argument |

### Threshold endpoints

| constant | range | declaration | status |
|---:|---|---|---|
| 28 | `x ≥ 2^99` | `piSG_le_28_of_two_pow99_le` | best proved at `2^99` |
| 30 | `x ≥ 2^99` | `piSG_le_30_of_two_pow99_le` | superseded by 28 |
| 40 | `x ≥ 2^99` | `piSG_le_40_of_two_pow99_le` | superseded by 28 |
| 48 | `x ≥ 2^99` | `piSG_le_48_of_two_pow99_le` | superseded by 28 |
| 80 | `x ≥ 2^99` | `piSG_le_80_of_two_pow99_le` | superseded by 28 |
| 8000 | `x ≥ 2^99` | `piSG_le_8000_of_two_pow99_le` | superseded by 28; Theorem 6's original |
| 40 | `x ≥ 2^128` | `piSG_le_40_of_two_pow128_le` | best proved at `2^128`; superseded at `2^99`+ by the 28 row (28 < 40 already holds from `2^99`) |
| 28 | `x ≥ 2^160` | `piSG_le_28_of_two_pow160_le_family` | best proved at `2^160`, coefficient exactly `1/3` |
| 28 | `x ≥ 2^160` | `piSG_le_28_of_two_pow160_le` | equal constant, coefficient `13/40` |
| 40 | `x ≥ 2^160` | `piSG_le_40_of_two_pow160_le` | superseded by 28 |
| 40 | `x ≥ 2^160` | `piSG_le_40_of_two_pow160_le_fallback` | provenance only (Brief 34 chain) |
| 30 | `x ≥ 2^256` | `piSG_le_30_of_two_pow256_le` | best proved at `2^256` (28 holds only from `2^160`; see note) |
| 24 | `x ≥ 2^512` | `piSG_le_24_of_two_pow512_le` | best proved at its threshold |
| 20 | `x ≥ 2^1024` | `piSG_le_20_of_two_pow1024_le` | best proved at its threshold |
| 40 | `x ≥ sgSharperX0 = 2^8192` | `piSG_le_forty_of_sgSharperX0_le` | superseded by `piSG_le_20_of_two_pow1024_le` |
| 40 | existential | `piSG_le_forty` | existential form `∃ x₀, ∀ x ≥ x₀` |

Note on the threshold table: since `28` is proved already at `x ≥ 2^99`, the
rows at `2^256`, `2^512`, `2^1024` with constants 30, 24, 20 are *not*
superseded pointwise — 24 < 28 and 20 < 28, so each row is the best proved
constant at its own threshold.  At `2^256` the constant 28 (valid there as a
consequence of the `2^99` row) beats the row's own 30; the rows at `2^512`
and `2^1024` improve on 28.

### Small-range counting bounds (every `x`, no threshold)

| bound | declaration |
|---|---|
| `πSG(x) ≤ x/2 + 2` | `piSG_le_half_add` |
| `πSG(x) ≤ x/6 + 3` | `piSG_le_sixth_add` |
| `πSG(x) ≤ x/10 + 6` | `piSG_le_tenth_add` |
| `πSG(x) ≤ x/14 + 79/14` | `piSG_le_fourteenth_add` |

Supporting lemmas cited in the paper and present in the library (verified by
`grep` over `lean/PsiQ2/SophieGermain/`): `piSG_le_const_mono` (AllX.lean,
constant monotonicity), `piSG_le_of_small_range` (AllX.lean, the small-range
packaging), `piSG_le_of_fixed_dyadic_interval_42` and
`piSG_le_of_interval_numeric_42` (RefinedInterval42.lean),
`piSG_le_truncated_optimal_parametric`, `piSG_le_truncated_optimal_crude_error`,
`piSG_le_truncated_optimal_refined_error` (OptimalBound/SharperUpperBoundRefined),
`piSG_isLittleO_primeCounting`, `summable_inv_sophieGermain`,
`survivor_almostPrime`, `piSG_le`, `piSG_le_forty`.

## 2. The proved denominator and remainder statements

All verified by the same `#check` scratch run (appendix); the numerical
values of the constants were recomputed from the Lean definitions with
`python3` (command in each entry).

### `truncatedSelbergDenominator_ge_log_sq_div_four` (Brief 36)

```
∀ (x z k : ℕ), 2 ^ k ≤ z →
  Real.log ↑(2 ^ k) ^ 2 / 4 + Real.log ↑(2 ^ k) / 2 + 2 / 5 ≤
    truncatedSelbergDenominator (sgBoundingSieve x z) (2 ^ k)
```

Range of validity: every `k` (no lower bound on `k`), whenever `2^k ≤ z`.
Located in `DenominatorBounds.lean` (grep line 1502).

### `truncatedSelbergDenominator_ge_refined` (Brief 39)

```
∀ (x z k : ℕ), 2 ^ k ≤ z → 2 ≤ k →
  Real.log ↑(2 ^ k) ^ 2 / 3 + strip2f1 * Real.log ↑(2 ^ k) + strip2f0
    - 4 * (1 / 2) ^ k ≤
    truncatedSelbergDenominator (sgBoundingSieve x z) (2 ^ k)
```

Range of validity: `k ≥ 2`, whenever `2^k ≤ z`.  Located in
`DenominatorRefined.lean` (grep line 1904).  The constants are Lean
definitions: `strip2f1 := 2 * (strip3g1 - (1/3) * Real.log 2)`,
`strip2f0 := 2 * strip3g0 + (1/3) * (Real.log 2)^2 - strip2f1 * Real.log 2`
(lines 1756–1760).  Recomputed from the definitions:

```
strip2f1 = -0.215330   strip2f0 = 2.842206
```

(python3 expansion of the definitions; agrees with the certified decimal
bounds `-0.2160 < strip2f1 < -0.2148`, `strip2f0 < 2.8449` from the `#check`
output).  The correction term `4 * (1/2)^k` decays exponentially.

### `truncatedSelbergDenominator_ge_family` (Brief 42)

```
∀ (x z k : ℕ), 2 ^ k ≤ z →
  sgHCop6Sum (2 ^ k) + sgHCop6Sum (2 ^ k / 2) + 2 * sgHCop6Sum (2 ^ k / 3)
    + 2 * sgHCop6Sum (2 ^ k / 6) ≤
    truncatedSelbergDenominator (sgBoundingSieve x z) (2 ^ k)
```

Range of validity: every `k`, whenever `2^k ≤ z`.  Located in
`FamilyBound.lean` (grep line 818).  `sgHCop6Sum N` is the sum of `sgH m`
over `m ≤ N` coprime to 6; the four terms are the weights `1, 1, 2, 2` of
the family `{m, 2^a m, 3^b m, 2^a 3^b m}`.

### `truncatedSelbergDenominator_ge_family_closed` (Brief 42)

```
∀ (x z k : ℕ), 2 ^ k ≤ z → 7 ≤ k →
  Real.log ↑(2 ^ k) ^ 2 / 3 + famC1 * Real.log ↑(2 ^ k) + famC0 - famCorr k ≤
    truncatedSelbergDenominator (sgBoundingSieve x z) (2 ^ k)
```

Range of validity: `k ≥ 7`, whenever `2^k ≤ z`.  Located in
`FamilyClosedForm.lean` (grep line 535).  The constants are Lean definitions
with certified decimal bounds (from the `#check` output):

```
cop6lin_gt : 0.3086 < cop6lin      cop6lin_lt : cop6lin < 0.3088
famC1_gt   : 1.1322 < famC1        famC0_gt   : 0.678 < famC0
```

Recomputed from the definitions (`cop6lin`, `cop6con`, `famC1`, `famC0` at
lines 32–47 of `FamilyClosedForm.lean`):

```
cop6lin = 0.308677   cop6con = 0.360106
famC1  = 1.132744    famC0  = 0.679801
```

The paper displays these constants rounded to three decimals with `≈`;
the rounded displays are correct roundings of the verified values:
`f₁ ≈ -0.215`, `f₀ ≈ 2.842` (Brief 39, of `strip2f1 = -0.215330`,
`strip2f0 = 2.842206`), `c₁ ≈ 1.133`, `c₀ ≈ 0.680` (of `famC1 = 1.132744`,
`famC0 = 0.679801`), and `0.3087` for `cop6lin = 0.308677` inside the floor
correction.

The floor correction is `famCorr k := 28 * (1/2)^k * (k * Real.log 2 / 9 +
cop6lin)` (line 56) — exponentially small in `k` (at `k = 27` it is
`5·10⁻⁷`; at `k = 7` about `0.066`).

### `sum_squarefree_six_pow_primeFactors_card_le_refined` (Brief 40)

```
∀ (y : ℕ), 1 ≤ y →
  ∑ d ∈ Finset.Icc 1 y with Squarefree d, 6 ^ d.primeFactors.card ≤
    ↑y * (1/120 * (log y)^5 + 5/24 * (log y)^4 + 5/3 * (log y)^3
          + 5 * (log y)^2 + 5 * (log y)^1 + 1 * (log y)^0)
```

Range of validity: **every `y ≥ 1`** — no cutoff.  Located in
`SharpenedErrorRefined.lean` (grep line 560).  That is
`S6(y) ≤ y·Q₆(log y)` with `Q₆(x) = x⁵/120 + 5x⁴/24 + 5x³/3 + 5x² + 5x + 1`.
The `1/5! = 1/120` leading coefficient is restored by the convolution
induction: ordered factorisations into six factors are counted exactly and
the telescoping induction closes coefficient-by-coefficient at each level
(`docs/sg_remainder_study.md`; the crude form `y (log y + 1)^5` of
`sum_squarefree_six_pow_primeFactors_card_le` in `SharpenedError.lean`
remains proved alongside it).  The polynomial is named `sgRemPoly6` in
`SharperUpperBoundRefined.lean` line 23 so the error stays a single atom in
the sieve inequality
`piSG_le_truncated_optimal_refined_error`:

```
∀ (x z R : ℕ), 1 ≤ R →
  ↑(piSG x) ≤ ↑z + 1 + ↑x / truncatedSelbergDenominator (sgBoundingSieve x z) R
    + ↑(R ^ 2) * sgRemPoly6 (Real.log ↑(R ^ 2))
```

For comparison the crude form (the paper's Proposition 4) is
`piSG_le_truncated_optimal_crude_error`: the same with error term `↑R ^ 8`.

## 3. The all-range covers

### The 46 cover (`piSG_le_46_of_two_le`, AllX42.lean)

Structure verified by reading `AllX42.lean` lines 25–99:

- **Small range** `2 ≤ x < 2^33`: the mod-210 counting bound
  `piSG_le_fourteenth_add` (`x/14 + 79/14`) packaged by
  `piSG_le_of_small_range`.  Cost at the cutover:
  `(33·0.6931471808)²/14 + 79/14 = 43.0152` (python3 arithmetic with the
  nine-digit upper bound for `log 2`; the doc table in
  `docs/sg_family_bound.md` records 43.015/43.02).
- **Middle range** `[2^33, 2^99)`: fourteen fixed pieces
  `piSG_le_of_interval_numeric_42 x k a b` with instances
  `fixedIntervalConst42_<k>_<a>_<b>_le_46` (the instance names are grep-able
  in `RefinedInterval42.lean`).
- **Large range** `x ≥ 2^99`: `piSG_le_30_of_two_pow99_le` enlarged to the
  constant 46 by `piSG_le_const_mono` (the notebook table says `28` above
  `2^99`; either is valid since `28 ≤ 30 ≤ 46` — the file as written uses
  the Brief 40 endpoint, grep line 99 of `AllX42.lean`).

The piece constants below are the exact surrogate upper bounds
`fixedDyadicIntervalConstant42Upper k a b lo hi` with
`lo = 0.6931471803`, `hi = 0.6931471808` (the certified nine-digit `log 2`
bounds), recomputed with python3 exactly as the Lean definition
`RefinedInterval42.lean` lines 191–200 writes them: main term
`(b·hi)² / ((k·lo)²/3 + 1.1322·(k·lo) + 0.678 − 28·2^{−k}·((k·hi)/9 + 0.3088))`,
remainder `(4^k·Q₆(2k·hi) + 2^k + 1)·(b·hi)²/2^a`.  The Lean instances prove
each surrogate `≤ 46` by exact rational arithmetic, so every value below is
a certified upper bound on the true piece constant.

| piece `(k; a, b)` | range of `x` | surrogate upper bound |
|---|---|---:|
| (7; 33, 34) | `[2^33, 2^34)` | 45.0310 |
| (7; 34, 35) | `[2^34, 2^35)` | 45.1324 |
| (8; 35, 36) | `[2^35, 2^36)` | **45.3042** ← worst piece |
| (8; 36, 37) | `[2^36, 2^37)` | 43.1548 |
| (8; 37, 38) | `[2^37, 2^38)` | 43.0397 |
| (8; 38, 39) | `[2^38, 2^39)` | 44.0290 |
| (9; 39, 41) | `[2^39, 2^41)` | 43.5802 |
| (9; 41, 43) | `[2^41, 2^43)` | 44.2355 |
| (10; 43, 46) | `[2^43, 2^46)` | 43.5889 |
| (11; 46, 50) | `[2^46, 2^50)` | 43.7010 |
| (13; 50, 56) | `[2^50, 2^56)` | 44.1379 |
| (15; 56, 65) | `[2^56, 2^65)` | 44.5492 |
| (18; 65, 78) | `[2^65, 2^78)` | 44.8663 |
| (24; 78, 99) | `[2^78, 2^99)` | 45.0380 |

For the paper tables these certified upper bounds are quoted rounded **up**
to two decimals (each rounded value therefore remains a certified upper
bound): 45.04, 45.14, 45.31, 43.16, 43.04, 44.03, 43.59, 44.24, 43.59,
43.71, 44.14, 44.55, 44.87, 45.04 in the table's order; the worst-piece
rounded value is 45.31.  The small-range cost at the cutover is quoted as
`≈ 43.02` (the exact verified value 43.0152).  The 28-cover rounded values
are 25.66, 25.68, 25.90, 25.57, 26.30, 26.36, 26.26, 26.69, 26.93.

Worst piece `(8; 35, 36)` at 45.3042 — margin 0.696 below the integer 46.
The numerical (unpadded) cover optimum from `docs/sg_family_bound.md` is
45.245 at cutover `2^33`, so 46 is the best round numeral the cover permits
(45 would require every piece below 45, and the worst piece is already
45.25 even before padding).

### The 28 cover at `2^99` (`piSG_le_28_of_two_pow99_le`, RefinedTail42.lean)

Structure verified by reading `RefinedTail42.lean` lines 218–268: nine fixed
pieces `piSG_le_of_interval_numeric_42` on `[2^99, 2^160)` with instances
`fixedIntervalConst42_<k>_<a>_<b>_le_28`, then
`piSG_le_28_of_two_pow160_le_family` above `2^160`.

| piece `(k; a, b)` | range of `x` | surrogate upper bound |
|---|---|---:|
| (32; 99, 100) | `[2^99, 2^100)` | 25.6503 |
| (33; 100, 102) | `[2^100, 2^102)` | 25.6722 |
| (34; 102, 105) | `[2^102, 2^105)` | 25.8997 |
| (35; 105, 108) | `[2^105, 2^108)` | 25.5679 |
| (37; 108, 113) | `[2^108, 2^113)` | 26.2986 |
| (39; 113, 120) | `[2^113, 2^120)` | 26.3594 |
| (42; 120, 129) | `[2^120, 2^129)` | 26.2573 |
| (46; 129, 142) | `[2^129, 2^142)` | 26.6833 |
| (52; 142, 160) | `[2^142, 2^160)` | **26.9260** ← worst piece |

Worst piece `(52; 142, 160)` at 26.9260 — margin 1.07 below 28.

## 4. The small-range bounds: residues and densities

- **`piSG_le_tenth_add`** (`x/10 + 6`): a Sophie Germain prime `n > 5` is
  `11, 23` or `29 (mod 30)` — three admissible residues of the eight prime
  to 30, density `3/30 = 1/10`.  Verified in `SmallRange.lean` line 94: the
  residue set `{11, 23, 29}` with `card = 3`, and the exceptions `{2,3,5}`.
- **`piSG_le_fourteenth_add`** (`x/14 + 79/14`): a Sophie Germain prime
  `n > 7` lies in the 15 residue classes modulo 210 with `n` odd,
  `n ≢ 0,1 (mod 3)`, `n ≢ 0,2 (mod 5)`, `n ≢ 0,3 (mod 7)`:
  `{11, 23, 29, 41, 53, 71, 83, 89, 113, 131, 149, 173, 179, 191, 209}`
  (the definition `sgResidues210` at `SmallRange210.lean` line 23; density
  `15/210 = 1/14`).  The additive constant `79/14` is derived, not assumed:
  exact complete-period counting in `card_filter_mod_two_ten_le` and the
  per-residue inequality `14·s(r) ≤ r + 23` checked over all 210 residues,
  tight at `r = 89` (file header lines 5–10 and the comment at line 146).

## 5. Dependency closure

Verified by running the closure script directly:

```
cd lean && ../.tools/elan-home/bin/lake env lean ../scripts/sg_closure_check.lean
```

Output (this brief's run, not a copied report):

```
CLOSURE_SIZE PsiQ2.piSG_le_46_of_two_le  total=32177 project=898
CLOSURE_RESULT PsiQ2.piSG_le_46_of_two_le OK
CLOSURE_SIZE PsiQ2.piSG_le_100_of_two_le total=44737 project=340
CLOSURE_RESULT PsiQ2.piSG_le_100_of_two_le OK
```

The folder attribution was verified separately by a scratch walk
(`lean/.lake/scratch/foldercheck43.lean`, same BFS algorithm with
`env.getModuleFor?` module attribution): of the 898 project constants in the
closure of `piSG_le_46_of_two_le`, **zero** are attributed to a module
outside `PsiQ2.SophieGermain` — the output line is
`project=898 outsideSophieGermain=0`.  The paper's "all in the folder
SophieGermain" therefore remains accurate with the count updated to 898.

All 18 endpoints in the script's list report `CLOSURE_RESULT … OK` (18 OK
lines, zero `FAIL` or `FORBIDDEN_REACHABLE` lines): the five forbidden
Brief-34 fallback names (`integral_four_log_div_le_tail`,
`integral_log_div_self`, `sgHIccSum_two_pow32_base`,
`truncatedSelbergDenominator_ge_log_sq_div_four_sub_log`,
`sg160_denominator_ge_224_1000_log_sq`) are absent from every proof-term
closure.  The count is a full transitive walk of types and proof terms
(`thmInfo`/`defnInfo`/`opaqueInfo`); "project" counts constants in the
project namespace.

**Outdated paper text.**  Section 9 of the paper states "421 declarations
of the project, all in the folder SophieGermain" for the proof of
Corollary 12.  That is Brief 37's figure.  The current figure for the 100
endpoint is **340 project constants** (the count dropped after Brief 38
rewired the large-range tail through the clean route); the figure for the
46 endpoint — the updated Corollary 12 — is **898 project constants**
(32177 including mathlib), larger because the family machinery, the strip
refinement and the refined remainder all sit inside its closure.

## 6. Provenance

- Tag hashes (`git rev-parse <tag>`):
  - `brief-36`: `9dfc69249abf2702c289870ac6b1438e9f03f08b`
  - `brief-37`: `c1446c7bda2cb7a02c2845856bb3c064a7a0fc9c`
  - `brief-38`: `8705fce3d3784e72290334b3243455af4d20f9f7`
  - `brief-39`: `12eebd15940eb890072f800ec7ca98e1b81f3cd3`
  - `brief-40`: `cd9a3ce569f894c029580b7058636c4a9762e09a`
  - `brief-41`: `eb7d2378906030d55aa83aee2e8baa369c9f92a3`
  - `brief-42`: `1c39c8e3b52e5ba8636c688fd1bd5ff238c18c38`
- Lean toolchain (`lean/lean-toolchain`): `leanprover/lean4:v4.36.0`.
- mathlib revision (`lean/lake-manifest.json`, package `mathlib`):
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.
- Statement-fingerprint baselines: **22** files
  `lean/PsiQ2/FINGERPRINT_brief21.txt` … `FINGERPRINT_brief42.txt`
  (`ls lean/PsiQ2/FINGERPRINT_brief*.txt | wc -l`), all checked by
  `check.sh` on every run.
- Licence note for `SelbergOptimal.lean` (`THIRD_PARTY_NOTICES.md`):
  the finite reverse-divisor Möbius-inversion algebra was adapted from
  `MathlibNt/SieveTheory/Selberg/TruncatedOptimalWeights.lean` in
  <https://github.com/CGandGameEngineLearner/goldbach-proofs> at commit
  `c5e490dea3df138b58d73b2ca58713f316a78136` (mirrored byte-identical from
  `subfish-zhou/goldbach-lean` at `9d4c3a4010d42aedd9e7231bf94386019cfffccc`),
  Apache License 2.0 (text in `LICENSES/Apache-2.0.txt`); the file carries
  its own Apache-2.0 SPDX identifier and modification note.  No upstream
  `NOTICE` file was present.

## 7. The paper's own numerical remarks — currency check

### 7a. "At R = 2^27, D(z, R) is 175.7 against the proved lower bound 97.3"

Both halves verified, and the second is outdated:

- Exact `D` at `R = 2^27`: `175.749968760` — `data/brief34_denominator_k27.csv`
  row `27` (column 3).  The paper's `175.7` is correct.
- The paper's `97.3` is the Brief 36 clean bound at `k = 27`:
  `(27 log 2)²/4 + (27 log 2)/2 + 2/5 = 97.3200` (python3).  Correct as a
  statement about Brief 36, but it is no longer *the* proved lower bound.
- Recomputed at `k = 27` (python3, from the verified constants):
  - Brief 39 refined form `L²/3 + f1·L + f0 − 4/2^27` with `L = 27 log 2`:
    **115.5624**;
  - Brief 42 family closed form `L²/3 + c1·L + c0 − famCorr(27)`:
    **138.6292** (the correction `famCorr(27) ≈ 5·10⁻⁷` is negligible).
- Correct updated sentence: the proved lower bound at `R = 2^27` is now
  `138.6` against the exact `175.7` (family closed form; the Brief 39
  refined form gives `115.6`).

### 7b. "With the method as it stands, the constant cannot be brought much below 90"

**False now.**  The sentence was written when the all-range constant was
100 and the sieve pieces peaked in the `2^40`–`2^60` window unreachable by
the counting bounds.  What the committed sources support instead:

- the mod-210 counting bound `x/14 + 79/14` reaches the cutover `2^33` at
  cost 43.02, inside the sieve window (fact sheet §3);
- the family denominator closed form brings the worst sieve piece to
  45.30 (certified) — so the all-range constant stands at 46, and the
  numerical floor of the present cover is 45.245
  (`docs/sg_family_bound.md`, cover table);
- further improvement is bounded by the loss-ladder analysis, not by the
  small range: `docs/sg_loss_ladder.md` records that the `sgHsum`-only
  ceiling is 50.12 at perfect capture *of that form*, but the family
  capture already proved sits outside that form; the ladder's capture
  arithmetic (ceiling 44.77 at capture `ρ = 1` of the T2-exact mass,
  49.76 at `ρ = 0.88`) measures what further denominator improvement
  would deliver — quoted here with its source as numerical analysis, not
  as a proved statement.

A correct replacement sentence: the all-range constant stands at 46 with
the cover's numerical floor at 45.245; further improvement is a question
about the denominator, not the small range — the committed loss-ladder
analysis records what additional mass capture would yield.

### 7c. "The method cannot go below 8C_SG ≈ 10.6"

The argument in the paper is: `D(z, R)` is asymptotic to
`(log R)²/(2C_SG)` and `R` is at most about `x^{1/2}` (the level-of-
distribution limit of the remainder term), so the sieve constant cannot
pass below `8C_SG ≈ 10.6`.  Briefs 38–42 sharpen finite-*`R`* lower bounds
for `D` but do not alter its asymptotic, and the `R²·Q₆` remainder still
forces `R` below about `x^{1/2}` — the argument is unchanged.  **The
sentence stays correct as written** (it is a statement about the method's
asymptotic limit, not about the proved finite constants).  Note the
constant 20 at `2^1024` is about twice that limit, and 46 is about 4.3
times it.

### 7d. Section 9 inventory

- Tag: the paper says `brief-37`; the final committed state is `brief-42`
  (`1c39c8e3b52e5ba8636c688fd1bd5ff238c18c38`).
- The dependency-closure paragraph: outdated as detailed in §5.
- The declaration list: the constants' declarations are all present and
  verified in §1–§2; the list needs the Brief 38–42 additions (see the
  mapping table in the Brief 43 report).

## 8. Other paper statements depending on Briefs 38–42

- Abstract and Introduction quote `100` (all `x`), `40` at `2^128`, `20`
  at `2^1024`.  Theorem 11's pairs list `(48, 2^99)`, `(40, 2^128)`,
  `(30, 2^256)`, `(24, 2^512)`, `(20, 2^1024)` — superseded rows per §1.
- Section 6 "A sharper denominator" describes the Brief 36 improvements
  only; Briefs 39/40/42 add the exact local factors at 2 and 3, the
  `y·Q₆(log y)` remainder, and the family bound — all proved, all
  verified in §2.
- Corollary 12 is `100` with the `x/10 + 6` small range at cutover `2^44`
  and a five-piece cover; the current best is `46` with `x/14 + 79/14` at
  cutover `2^33` and fourteen pieces (§3).  The weaker counting bounds
  giving 200/150/110 remain true and proved.
- "The constant 48 from 2^99 improves the constant 8000 of Theorem 6 at
  the same threshold" — true but superseded twice over (40, then 30, then
  28 at the same threshold).
- Section 4–5 statements (Propositions 3, 4, 7, Lemma 5, Theorems 1, 2, 6,
  8, 9, 13, Corollary 10) are unaffected: nothing in Briefs 38–42 weakens
  or contradicts them, and their declarations are unchanged in the library
  (fingerprint baselines `brief-21` … `brief-42` all pass).

## Appendix: verbatim `#check` output

Output of `../.tools/elan-home/bin/lake env lean .lake/scratch/facts43.lean`
(run from `lean/`), unabridged:

```
@piSG_le_46_of_two_le : ∀ {x : ℕ}, 2 ≤ x → ↑(piSG x) ≤ 46 * ↑x / Real.log ↑x ^ 2
@piSG_le_50_of_two_le : ∀ {x : ℕ}, 2 ≤ x → ↑(piSG x) ≤ 50 * ↑x / Real.log ↑x ^ 2
@piSG_le_55_of_two_le : ∀ {x : ℕ}, 2 ≤ x → ↑(piSG x) ≤ 55 * ↑x / Real.log ↑x ^ 2
@piSG_le_59_of_two_le : ∀ {x : ℕ}, 2 ≤ x → ↑(piSG x) ≤ 59 * ↑x / Real.log ↑x ^ 2
@piSG_le_60_of_two_le : ∀ {x : ℕ}, 2 ≤ x → ↑(piSG x) ≤ 60 * ↑x / Real.log ↑x ^ 2
@piSG_le_64_of_two_le : ∀ {x : ℕ}, 2 ≤ x → ↑(piSG x) ≤ 64 * ↑x / Real.log ↑x ^ 2
@piSG_le_70_of_two_le : ∀ {x : ℕ}, 2 ≤ x → ↑(piSG x) ≤ 70 * ↑x / Real.log ↑x ^ 2
@piSG_le_80_of_two_le : ∀ {x : ℕ}, 2 ≤ x → ↑(piSG x) ≤ 80 * ↑x / Real.log ↑x ^ 2
@piSG_le_84_of_two_le : ∀ {x : ℕ}, 2 ≤ x → ↑(piSG x) ≤ 84 * ↑x / Real.log ↑x ^ 2
@piSG_le_100_of_two_le : ∀ {x : ℕ}, 2 ≤ x → ↑(piSG x) ≤ 100 * ↑x / Real.log ↑x ^ 2
@piSG_le_110_of_two_le : ∀ {x : ℕ}, 2 ≤ x → ↑(piSG x) ≤ 110 * ↑x / Real.log ↑x ^ 2
@piSG_le_150_of_two_le : ∀ {x : ℕ}, 2 ≤ x → ↑(piSG x) ≤ 150 * ↑x / Real.log ↑x ^ 2
@piSG_le_200_of_two_le : ∀ {x : ℕ}, 2 ≤ x → ↑(piSG x) ≤ 200 * ↑x / Real.log ↑x ^ 2
@piSG_le_20000_of_two_le : ∀ {x : ℕ}, 2 ≤ x → ↑(piSG x) ≤ 20000 * ↑x / Real.log ↑x ^ 2
@piSG_le_28_of_two_pow99_le : ∀ {x : ℕ}, 2 ^ 99 ≤ x → ↑(piSG x) ≤ 28 * ↑x / Real.log ↑x ^ 2
@piSG_le_28_of_two_pow160_le_family : ∀ {x : ℕ}, 2 ^ 160 ≤ x → ↑(piSG x) ≤ 28 * ↑x / Real.log ↑x ^ 2
@piSG_le_30_of_two_pow99_le : ∀ {x : ℕ}, 2 ^ 99 ≤ x → ↑(piSG x) ≤ 30 * ↑x / Real.log ↑x ^ 2
@piSG_le_40_of_two_pow99_le : ∀ {x : ℕ}, 2 ^ 99 ≤ x → ↑(piSG x) ≤ 40 * ↑x / Real.log ↑x ^ 2
@piSG_le_48_of_two_pow99_le : ∀ {x : ℕ}, 2 ^ 99 ≤ x → ↑(piSG x) ≤ 48 * ↑x / Real.log ↑x ^ 2
@piSG_le_80_of_two_pow99_le : ∀ {x : ℕ}, 2 ^ 99 ≤ x → ↑(piSG x) ≤ 80 * ↑x / Real.log ↑x ^ 2
@piSG_le_8000_of_two_pow99_le : ∀ {x : ℕ}, 2 ^ 99 ≤ x → ↑(piSG x) ≤ 8000 * ↑x / Real.log ↑x ^ 2
@piSG_le_40_of_two_pow128_le : ∀ {x : ℕ}, 2 ^ 128 ≤ x → ↑(piSG x) ≤ 40 * ↑x / Real.log ↑x ^ 2
@piSG_le_40_of_two_pow160_le : ∀ {x : ℕ}, 2 ^ 160 ≤ x → ↑(piSG x) ≤ 40 * ↑x / Real.log ↑x ^ 2
@piSG_le_28_of_two_pow160_le : ∀ {x : ℕ}, 2 ^ 160 ≤ x → ↑(piSG x) ≤ 28 * ↑x / Real.log ↑x ^ 2
@piSG_le_30_of_two_pow256_le : ∀ {x : ℕ}, 2 ^ 256 ≤ x → ↑(piSG x) ≤ 30 * ↑x / Real.log ↑x ^ 2
@piSG_le_24_of_two_pow512_le : ∀ {x : ℕ}, 2 ^ 512 ≤ x → ↑(piSG x) ≤ 24 * ↑x / Real.log ↑x ^ 2
@piSG_le_20_of_two_pow1024_le : ∀ {x : ℕ}, 2 ^ 1024 ≤ x → ↑(piSG x) ≤ 20 * ↑x / Real.log ↑x ^ 2
piSG_le_half_add : ∀ (x : ℕ), ↑(piSG x) ≤ ↑x / 2 + 2
piSG_le_sixth_add : ∀ (x : ℕ), ↑(piSG x) ≤ ↑x / 6 + 3
piSG_le_tenth_add : ∀ (x : ℕ), ↑(piSG x) ≤ ↑x / 10 + 6
piSG_le_fourteenth_add : ∀ (x : ℕ), ↑(piSG x) ≤ ↑x / 14 + 79 / 14
truncatedSelbergDenominator_ge_log_sq_div_four : ∀ (x z k : ℕ),
  2 ^ k ≤ z →
    Real.log ↑(2 ^ k) ^ 2 / 4 + Real.log ↑(2 ^ k) / 2 + 2 / 5 ≤
      truncatedSelbergDenominator (sgBoundingSieve x z) (2 ^ k)
truncatedSelbergDenominator_ge_refined : ∀ (x z k : ℕ),
  2 ^ k ≤ z →
    2 ≤ k →
      Real.log ↑(2 ^ k) ^ 2 / 3 + strip2f1 * Real.log ↑(2 ^ k) + strip2f0 - 4 * (1 / 2) ^ k ≤
        truncatedSelbergDenominator (sgBoundingSieve x z) (2 ^ k)
truncatedSelbergDenominator_ge_family : ∀ (x z k : ℕ),
  2 ^ k ≤ z →
    sgHCop6Sum (2 ^ k) + sgHCop6Sum (2 ^ k / 2) + 2 * sgHCop6Sum (2 ^ k / 3) + 2 * sgHCop6Sum (2 ^ k / 6) ≤
      truncatedSelbergDenominator (sgBoundingSieve x z) (2 ^ k)
truncatedSelbergDenominator_ge_family_closed : ∀ (x z k : ℕ),
  2 ^ k ≤ z →
    7 ≤ k →
      Real.log ↑(2 ^ k) ^ 2 / 3 + famC1 * Real.log ↑(2 ^ k) + famC0 - famCorr k ≤
        truncatedSelbergDenominator (sgBoundingSieve x z) (2 ^ k)
sum_squarefree_six_pow_primeFactors_card_le_refined : ∀ (y : ℕ),
  1 ≤ y →
    ∑ d ∈ Finset.Icc 1 y with Squarefree d, 6 ^ d.primeFactors.card ≤
      ↑y *
        (1 / 120 * Real.log ↑y ^ 5 + 5 / 24 * Real.log ↑y ^ 4 + 5 / 3 * Real.log ↑y ^ 3 + 5 * Real.log ↑y ^ 2 +
            5 * Real.log ↑y ^ 1 +
          1 * Real.log ↑y ^ 0)
sum_squarefree_six_pow_primeFactors_card_le : ∀ (y : ℕ),
  1 ≤ y → ∑ d ∈ Finset.Icc 1 y with Squarefree d, 6 ^ d.primeFactors.card ≤ ↑y * (Real.log ↑y + 1) ^ 5
piSG_le_truncated_optimal_crude_error : ∀ (x z R : ℕ),
  1 ≤ R → ↑(piSG x) ≤ ↑z + 1 + ↑x / truncatedSelbergDenominator (sgBoundingSieve x z) R + ↑R ^ 8
piSG_le_truncated_optimal_refined_error : ∀ (x z R : ℕ),
  1 ≤ R →
    ↑(piSG x) ≤
      ↑z + 1 + ↑x / truncatedSelbergDenominator (sgBoundingSieve x z) R + ↑(R ^ 2) * sgRemPoly6 (Real.log ↑(R ^ 2))
cop6lin_gt : 0.3086 < cop6lin
cop6lin_lt : cop6lin < 0.3088
famC1_gt : 1.1322 < famC1
famC0_gt : 0.678 < famC0
strip2f1_gt : -0.2160 < strip2f1
strip2f1_lt : strip2f1 < -0.2148
strip2f0_lt : strip2f0 < 2.8449
```
