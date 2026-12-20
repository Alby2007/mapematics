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

## Step 1: the three quantities, verification, closed form, cover

Scripts: `scripts/brief42_family.rs` (exact tables), `scripts/brief42_cover.py`
(cover), independent recomputation in Rust (scratch `indep42.rs`).
Data: `data/brief42_family.csv`.

### The cop6 closed form coefficients

From `cop6TauSum_ge_log_sq_div_eighteen_add_linear` (`DenominatorRefined.lean`,
valid for `N ≥ 11`), chained through `sum_cop6_tau_div_le_sgHCop6Sum`:

```text
C(N) ≥ T(N) = (log N)²/18 + t1·log N + t0
t1 = 2/5 − (log 7 + log 11)/18 + 3/20 = +0.308677
t0 = ((log 7)² + (log 11)²)/36 − (log 5)/15 + 81/400 = +0.360106
```

The linear coefficient of the cop6 input is **positive** — the loss that
Brief 41 documented in the strip-2/strip-3 composition enters through the
large recursion shifts (`≈ 17.3` there), which the family's constant-size
shifts (`≈ 6.5`) largely avoid.

### Three quantities, k = 2…24 (selected; full data in the CSV)

| k | D_exact | F_exact | F_proved | F_exact/D | F_proved/F_exact | F_proved/D | proved today/D |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 7 | 20.34 | 17.25 | 13.98 | 0.848 | 0.810 | 0.687 | 0.472 |
| 10 | 34.44 | 29.69 | 24.54 | 0.862 | 0.826 | 0.712 | 0.504 |
| 14 | 58.21 | 51.24 | 43.06 | 0.880 | 0.840 | 0.740 | 0.552 |
| 19 | 96.14 | 86.35 | 73.41 | 0.898 | 0.850 | 0.764 | 0.601 |
| 22 | 123.27 | 111.79 | 95.47 | 0.907 | 0.854 | 0.774 | 0.625 |

All five reviewer rows reproduce exactly (k=7: 20.34/17.25/13.98; k=10:
34.44/29.69/24.54; k=14: 58.21/51.24/43.06; k=19: 96.14/86.35/73.41; k=22:
123.27/111.79/95.47). The last column is today's proved uniform form for
comparison: the family with the *same* proved cop6 input captures 69–77% of
the exact denominator where the strip recursion captured 47–63%.
`F_proved/F_exact ≈ 0.81–0.85` is the cop6 approximation loss the Lean
theorem inherits — the same input loss as before, but the family loses
nothing further to recursion shifts.

### Independent verification (Step 1.2)

Brute-force enumeration of every `n ≤ 2^24` (spf sieve, per-element
factorisation), for `k = 8, 10, 12, 14, 16`:

- the brute-force family sum equals the analytic family decomposition
  restricted to the same population **exactly** (difference 0.000000 at all
  five k) — two independent computations of the same quantity;
- **zero** family members with `rad(n) > R` — the family is a valid subset of
  the radical expansion;
- **zero collisions** in the `(a,b,m) ↦ 2^a 3^b m` reindexing on the sampled
  range — consistent with unique factorisation;
- the radical identity `D(R) = Σ_{rad(n) ≤ R} sgH(n)` reconfirmed by
  capped convergence (k=10: brute-force 33.96 at cap `2^24` against exact
  34.44, the tail being high powers of small primes, as in Brief 41).

Enumeration cutoff: cap `2^24`; the largest 2-exponent occurring in the
radical set is 24 (`2^24` itself), and the analytic truncation error at the
cap is reported per k (0.10 at k=8 rising to 1.73 at k=16) — the truncation
is exact for the comparison because both sides are truncated to the *same*
population `n ≤ 2^24`.

### The closed form

Composing the four shifted copies of `T` exactly — `T(R)` unshifted,
`T(R/2)` shifted by `log 2` weight 1, `T(R/3)` by `log 3` weight 2,
`T(R/6)` by `log 6` weight 2 — with `S1 = log 2 + 2 log 3 + 2 log 6 = 6.4739`
and `S2 = (log 2)² + 2(log 3)² + 2(log 6)²`:

```text
P(k) = L²/3 + c1·L + c0 − 20/2^k,     L = k·log 2
c1 = 6·t1 − S1/9 = +1.132744
c0 = 6·t0 + S2/18 − t1·S1 = +0.679801
```

The linear coefficient is not only positive but large — compare the proved
form today (`−0.215`). The floors enter as follows: `⌊R/2⌋ = R/2` exactly;
`⌊R/3⌋ ≥ (R−2)/3` and `⌊R/6⌋ ≥ (R−5)/6` (fractional parts bounded by `2/3`
and `5/6`); since `T` is increasing on `N ≥ 11` a lower bound on the argument
suffices, and `log(1 − c/R) ≥ −2c/R` makes the resulting loss exponentially
small in k. Measured floor loss against the exact floored values: 0.043 at
k=7, 0.0088 at k=10, below `20/2^k` throughout `k = 7…24` (the correction
absorbs it with slack: minimum slack 0.000 at k≥14, i.e. the correction is
essentially exact beyond k=10 and conservative only at k=7–9, slack 0.113 at
k=7). Valid for `k ≥ 7`, when all four floored arguments are at least 21 ≥ 11.

### The cover

Cover machinery identical to Brief 41 (`scripts/brief41_ws1_cover.py` cost
model): piece cost `(b·ℓhi)²/P(k) + (Ecand_k + 2^k + 1)(b·ℓhi)²/2^a`, small
range `x/14 + 79/14` at `(a₀·ℓhi)²/14 + 79/14`, nine-digit `log 2` bounds.

| cutover | pieces | small range | all-x |
|---|---:|---:|---:|
| `2^32` | 46.928 | 40.785 | 46.928 |
| **`2^33` | **45.245** | 43.015 | **45.245** |
| `2^34` | 45.245 | 45.315 | 45.315 |

**Best all-x constant 45.245 at cutover `2^33`** — the reviewer's "about 45
near `2^33`" confirmed. Best round numeral: **46**. Independent recomputation
in Rust (separate constants, separate optimiser) gives 45.245 at `2^33` —
agreement to all printed digits, far beyond three significant figures.

Cover at `2^33` (budget 45.245):

| piece `(k; a, b)` | cost | main | remainder |
|---|---:|---:|---:|
| (7; 33, 34) | 44.93 | 40.05 (89.1%) | 4.88 |
| (7; 34, 35) | 45.03 | 42.44 (94.3%) | 2.59 |
| (8; 35, 36) | 45.245 ← worst | 36.34 (80.3%) | 8.90 |
| (8; 36, 37) | 43.09 | 38.39 | 4.70 |
| (8; 37, 38) | 42.97 | 40.49 | 2.48 |
| (8; 38, 39) | 43.96 | 42.65 | 1.31 |
| (9; 39, 41) | 43.54 | 39.06 | 4.49 |
| (9; 41, 43) | 44.19 | 42.96 | 1.23 |
| (10; 43, 46) | 43.56 | 41.45 | 2.11 |
| (11; 46, 50) | 43.68 | 41.87 | 1.81 |
| (13; 50, 56) | 44.13 | 39.70 | 4.43 |
| (15; 56, 65) | 44.54 | 41.86 | 2.68 |
| (18; 65, 78) | 44.86 | 43.82 | 1.04 |
| (24; 78, 99) | 45.03 | 42.13 | 2.90 |
| small range below `2^33` | 43.02 | | |
| tail `x ≥ 2^99` | (enlarged) | | |

The worst piece `(8; 35, 36)` is tight at exactly 45.245 — remainder share
19.7%, unusually high: at `k = 8` in the low-`2^35` range the divisor
remainder `Ecand` still costs visibly. The next pieces have slack 1–2, so the
cover is genuinely floored here.

Large range with the new denominator (old tail 28): the `[2^99, 2^160)` pieces
drop to **25.44** (worst `(33; 99, 100)`), so the `x ≥ 2^99` endpoint becomes
tail-bound at 28 until Step 4 re-proves the tail. The positive linear term
lifts the quadratic-only coefficient at `k = 57` from `13/40 = 0.325` to an
effective `0.3624` — main coefficient `(29/10)²/0.3624 ≈ 23.2` against 25.9.

### Information only: stripping 5 as well

Exact family sum with `n = 2^a 3^b 5^c m`, `gcd(m, 30) = 1`, geometric weight
`Σ_{c≥1}(2/5)^c = 2/3` (8 terms):

| k | F5_exact | F23_exact | D | F5/D | F23/D |
|---:|---:|---:|---:|---:|---:|
| 7 | 18.67 | 17.25 | 20.34 | 0.918 | 0.848 |
| 10 | 31.80 | 29.69 | 34.44 | 0.923 | 0.862 |
| 14 | 54.24 | 51.24 | 58.21 | 0.932 | 0.880 |
| 19 | 90.48 | 86.35 | 96.14 | 0.941 | 0.898 |
| 22 | 116.59 | 111.79 | 123.27 | 0.946 | 0.907 |

Stripping 5 adds 4–5 points of capture uniformly. The cover ceiling with an
*exact* coprime-to-30 minorant (perfect capture — itself needing a proved
cop30 minorant with its own input losses) is ≈ **43.0** at `2^33`. Planning
information for a possible Brief 43; nothing here is formalised.

## Checkpoint

1. the three quantities and the independent radical enumeration agree — YES
   (exact agreement, zero violations, zero collisions);
2. the all-x constant from the closed form `P(k)` is at most 50 — YES, 45.245;
3. the headline numbers survive the independent recomputation — YES (45.245
   both ways);
4. the exact remaining formalisation obligations — listed below.

**The checkpoint passes.** Step 2 proceeds.

### Remaining formalisation obligations (exact)

1. `sum_sgH_finset_le_truncatedSelbergDenominator` — for a finite `S` with
   `rad(n) ≤ R` for all members, `Σ_{n ∈ S} sgH(n) ≤ truncatedSelbergDenominator`,
   via power blocks at a uniform exponent `M` covering all exponents occurring
   in `S` (the comparison `sgRadPowerSum_le_sgSelbergTerms` is already
   M-uniform). Generalises the existing Icc version.
2. `sgRad_family_le` — the key radical bound: for `m` coprime to 6,
   `sgRad (2^a 3^b m) ≤ 2^{[a≥1]} 3^{[b≥1]} · m` (and the primorial-divisibility
   side conditions), via `sgRad_primeFactors`, coprimality, and `sgRad_le_of_pos`.
3. `family_triple_inj` — injectivity of `(a, b, m) ↦ 2^a · 3^b · m` on the
   index set with `m` coprime to 6 (unique factorisation).
4. `sum_family_eq` — the exact finite value of `Σ_{n ∈ S_A(R)} sgH(n)` in the
   grouped form `C(R) + (1−2^{−A})C(⌊R/2⌋) + 2(1−(2/3)^A)C(⌊R/3⌋) +
   2(1−2^{−A})(1−(2/3)^A)C(⌊R/6⌋)`, using `sgH_isMultiplicative` and
   `sgH_prime_pow` for the weight split.
5. `truncatedSelbergDenominator_ge_family_cutoff` — the per-cutoff bound
   combining 1–4.
6. `truncatedSelbergDenominator_ge_family` — the passage to the full
   coefficients `1, 1, 2, 2`, route (a) limit preferred.
7. `truncatedSelbergDenominator_ge_family_closed` — the closed form
   `L²/3 + c1·L + c0 − 20/2^k` for `k ≥ 7`, composing with
   `cop6TauSum_ge_log_sq_div_eighteen_add_linear` and
   `sum_cop6_tau_div_le_sgHCop6Sum`, with exact floor handling.
8. Fixed-interval packaging, surrogate instances, endpoints (Step 3).

## Formalisation outcome (Steps 2–4)

All eight obligations are closed; the brief completed as planned.

**Step 2** (`SophieGermain/FamilyBound.lean`).  The finite-set power-block
transfer `sum_sgH_finset_le_truncatedSelbergDenominator` uses a uniform
exponent `max M 1` (sidestepping the zero-exponent empty-block edge case).
Injectivity is by the 2- and 3-adic factorization exponents with `m` coprime
to 6; since `sgH` is completely multiplicative, no coprimality side condition
is needed for multiplication by nonzero powers.  The geometric sums evaluate
exactly: `Σ_{a=1}^A (1/2)^a = 1 − (1/2)^A` and
`Σ_{b=1}^A (2/3)^b = 2(1 − (2/3)^A)`.  The passage `A → ∞` closed by
**route (a)**, the limit argument (`tendsto_pow_atTop_nhds_zero_of_lt_one`
plus `le_of_tendsto`), giving
`truncatedSelbergDenominator_ge_family` with the full coefficients
`1, 1, 2, 2`.

**Step 3** (`SophieGermain/FamilyClosedForm.lean`, `RefinedInterval42.lean`,
`AllX42.lean`).  The closed form

```
D(2^k) ≥ (log 2^k)²/3 + famC1·(log 2^k) + famC0 − famCorr k      (k ≥ 7)
```

with `famC1 ≈ 1.132744` positive, `famC0 ≈ 0.679801`, and
`famCorr k = 28·2^{−k}·((k log 2)/9 + t1)` — the correction is cruder than
the `20/2^k` numerics envelope because the formal proof bounds the slope
factor `(t + u)/18 + t1` uniformly by `(k log 2)/9 + t1`; the decaying
`2^{−k}` makes the difference negligible already at `k = 7` (0.19 against
a denominator of size ≥ 35).  The floors enter through
`log(1 − x) ≥ −x/(1−x)` with `x = 2/2^k` and `x = 5/2^k`; the division by
two is exact.  Decimal bounds: `cop6lin ∈ (0.3086, 0.3088)`,
`famC1 > 1.1322`, `famC0 > 0.678` — the last is weaker than the true
`0.6798` because the independent interval relaxation of the logs caps at
`0.6784`; the difference is negligible for the cover.  Fourteen surrogate
instances at numeral 46, worst piece `(8; 35, 36)` at exactly `45.3042`
(margin `0.696`); small range `(33ℓ)²/14 + 79/14 ≈ 43.02`.  Endpoints:
`piSG_le_46_of_two_le`, `piSG_le_50_of_two_le`, `piSG_le_55_of_two_le`.

**Step 4** (`SophieGermain/RefinedTail42.lean`).  With the positive linear
term the quadratic-only tail coefficient is `1/3` *exactly* — the absorption
step of Brief 40 (`a = 13/40`) is unnecessary because
`famC1·u − u/9 + (famC0 − cop6lin) ≥ 0` already dominates since
`28·2^{−k} ≤ 1` for `k ≥ 5`.  Main `(29/10)²/(1/3) = 25.23 ≤ 26`, total
`26 + 1 + 1 = 28` as before.  The nine pieces on `[2^99, 2^160)` with the
family denominator cost `25.7–26.9` (worst `(46; 129, 142)` at `26.68`), so
`piSG_le_28_of_two_pow99_le` — the large-range constant falls from `30` to
`28`, tail-capped; the pieces themselves would permit `27` if the tail's
error-and-height analysis ever improves below `27`.
