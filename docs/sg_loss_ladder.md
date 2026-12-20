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

The small-range contribution at the cutover `2^32` was 49.2 — non-binding.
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

*(The ladder tables, candidates and covers are added below as Workstream 2
proceeds.)*
