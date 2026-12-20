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

*(The ladder tables, candidates and covers are added below as Workstreams 1
and 2 proceed.)*
