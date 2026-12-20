# The denominator family bound (Brief 42)

This note records the Brief 42 investigation: the four-term family lower bound
for the truncated Selberg denominator obtained by stripping the powers of 2
and 3 at constant radical cost. It is upper-bound work only.

## Baseline (T0)

Constants as proved at tag `brief-41`:

| endpoint | constant | theorem |
|---|---:|---|
| all `x ≥ 2` | 59 | `piSG_le_59_of_two_le` |
| all `x ≥ 2` (round intermediate) | 60 | `piSG_le_60_of_two_le` |
| all `x ≥ 2` | 64 | `piSG_le_64_of_two_le` |
| `x ≥ 2^99` | 30 | `piSG_le_30_of_two_pow99_le` |
| `x ≥ 2^160` | 28 | `piSG_le_28_of_two_pow160_le` |

The Brief 41 all-x cover (small range `x/14 + 79/14` below `2^39`, refined
remainder `y·Q₆(log y)`, proved refined denominator `L²/3 + f1·L + f0 − 4/2^k`)
had worst piece `(9; 40, 41)` at ≈ 58.11, main-term share 96.1%: the
denominator is the whole game. The Brief 41 loss ladder reported that the
extension beyond `n ≤ R` needed interval lower bounds with no existing
machinery. Brief 42 attacks instead the family obtained by stripping the
powers of 2 and 3 at constant radical cost, which needs none.

## The family identity (framing)

Write `n = 2^a · 3^b · m` with `gcd(m, 6) = 1`. Then
`rad(n) ≤ 2^{[a≥1]} · 3^{[b≥1]} · m`, so `rad(n) ≤ R` whenever
`m ≤ R/(2^{[a≥1]} 3^{[b≥1]})` — for every `a, b ≥ 0`, however large.
With `sgH(2^a) = 2^{-a}` and `sgH(3^b) = (2/3)^b` the geometric sums are
`Σ_{a≥1} 2^{-a} = 1` and `Σ_{b≥1} (2/3)^b = 2`, giving

```text
D(R) ≥ C(R) + C(R/2) + 2·C(R/3) + 2·C(R/6)
```

with `C(N) = Σ_{m ≤ N, gcd(m,6)=1} sgH(m)` and floored arguments. Every term
is an initial segment of the coprime-to-6 sum — exactly what the existing
machinery lower-bounds. Total weight 6, leading coefficient `6/18 = 1/3`.

*(Step 1 tables and analysis are added below as the step proceeds.)*
