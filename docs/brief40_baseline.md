# Brief 40 baseline record (T0)

Frozen at the start of Brief 40, tag `brief-39` (`12eebd1`).

- All-x constant: **84** (`piSG_le_84_of_two_le`).
- `x ≥ 2^99` constant: **40** (`piSG_le_40_of_two_pow99_le`).

Per-piece breakdown of the 84 cover (surrogate-accurate values, tight rational
`log 2` bounds, from `docs/sg_denominator_study.md`):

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
