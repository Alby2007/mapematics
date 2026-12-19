# Brief 26: extremal-family transition data

## Exact rules used

Write

```
u(x) = x/(x^2 - x + 1),
Z(q) = q^2 - q + 1,
W(q) = q^4 - q^3 + q^2 - q + 1,
R(q) = Z(q)/W(q).
```

If `k = k(q)` is the least positive integer with `p_A = 2kq + 1` prime,
the family-A candidate is

```
A(q,p_A) = u(p_A) + (1-u(p_A)) R(q)
         = ((p_A-1)^2 Z(q) + p_A W(q)) / ((p_A^2-p_A+1) W(q)).
```

For `1 <= j < k`, let `ell_j` be the smallest prime `ell > q` such that
`p = 2j ell + 1` is prime and `p < p_A`, if one exists.  Its family-B value is

```
S(ell,p) = u(p) + (1-u(p))/(ell^2-ell+1)
         = ((p-1)^2 + p(ell^2-ell+1)) /
           ((p^2-p+1)(ell^2-ell+1)).
```

The scan compares these fractions by integer cross-multiplication.  No floating
point is used to decide winners, ties, or margins.  Primality is tested by
deterministic Miller--Rabin for the range occurring here; all candidate primes
are below `341,550,071,728,321`.

The independent brute-force check scans, for each `ell`, every progression
member `2j ell + 1 < p_A` until the first prime and takes the largest value.
It therefore does not use the candidate-list reduction to one value per `j`.

## Proved in Lean

The following statements are formalized:

* the finite candidate theorem `configMax_eq_candidates`;
* strict family-A victory for index one, `configMax_eq_familyA_of_sophieGermain`;
* the exact index-two transition `familyB_wins_iff_of_index_two` for `q >= 29`;
* strict separation, hence no maximum tie, in index two, `no_tie_of_index_two`;
* the checks that `q = 7` and `q = 13` are index-two family-A cases;
* the `j = 1` sufficient transition `familyB_wins_of_sg_prime_le` for indices
  `2 <= k <= 6`, with the uniform sufficient bound `q >= 12`;
* strict monotonicity in the cyclic prime within each fixed family, so two
  family-A configurations cannot tie and two family-B configurations with the
  same acting prime `ell` cannot tie;
* `infinite_sophieGermain_of_forall_sgCondition`.

The finite candidate theorem is stated as an attained disjunction together with
the universal upper bound already contained in `IsConfigMax`; this is the
proof-relevant form of the displayed maximum formula.

## Scan headline

* bound: every prime `5 <= q <= 10,000,000`;
* number of primes: `664577`;
* runtime of the recorded run: `519.743` seconds;
* winner distribution: family A `56032`, family B `608545`;
* primes of index one: `56030`;
* primes of index at least two: `608547`;
* largest index observed: `k = 117`;
* brute-force cross-check: `667` primes below
  `5000`, with `0` mismatches.

The scan output is `data/brief26_transition.csv`; its exception rows are exactly
the rows required for unusual cases.

## Winners

Family A wins precisely in the following situations in the scanned range:

1. `k(q) = 1`; or
2. one of the two exceptional index-two primes `q = 7` and `q = 13`.

Equivalently, after the first transition at `q = 17`, family B wins for every
prime in the range.  In detail:

```
q = 7,  k = 2, winner A(q,29),    second B(11,23)
q = 13, k = 2, winner A(q,53),    second B(23,47)
```

No winning family-B configuration with `j >= 2` occurs.  Thus every observed
family-B winner is `(ell_1, 2 ell_1 + 1)`, where `ell_1` is the next Sophie
Germain prime above `q`.

## Ties and margins

No exact tie between the top two candidates occurs in the scan.

The smallest relative margin between first and second is at `q = 7`:

```
best   = A(7,29)
second = S(11,23)
margin = 46190792/1775370519
       ≈ 0.0260175504244.
```

For index two, the Lean development proves strict separation rather than merely
observing it.  Outside index two, exact cross-family ties are not yet proved
impossible in general.

## Approach to a second transition

For the displayed sufficient threshold, the raw maximum of

```
ell_1 / (k q - 2(k^2 - 1))
```

over `k >= 2` is `11/8` at `q = 7`.  This is one of the two small family-A
cases.  Restricting to the range of the proved index-two theorem, `q >= 29`,
the maximum is

```
53/80 = 0.6625   at q = 43, k = 2, ell_1 = 53.
```

Thus the scan does not come close to a return transition to family A after the
first transition.

## General-index threshold calculation

The general threshold constant derived algebraically is

```
delta_{j,k} = 2(k^2 - j^2)/j.
```

For `j = 1`, the endpoint is `k q - 2(k^2 - 1)`.  The largest positive real
roots of the endpoint comparison at that exact endpoint are:

| k | endpoint subtraction `2(k^2-1)` | largest positive root |
|---:|---:|---:|
| 2 | 6  | 2.6037962367455596 |
| 3 | 16 | 4.96758314774464 |
| 4 | 30 | 7.194751151426536 |
| 5 | 48 | 9.34355453568936 |
| 6 | 70 | 11.44722500357267 |

These root computations explain the uniform scale `q0(k) ≈ 2k`.  Lean
formalizes the sufficient theorem for `2 <= k <= 6` with the convenient
uniform bound `q >= 12` (larger than all five individual cutoffs).  The
all-`k` calculation is documented algebraically but is not formalized as a
single two-variable certificate in this brief.

## Distribution of the index k

| k | primes |
|---:|---:|
| 1 | 56030 |
| 2 | 53708 |
| 3 | 90840 |
| 4 | 38241 |
| 5 | 48912 |
| 6 | 60220 |
| 7 | 32212 |
| 8 | 23766 |
| 9 | 42299 |
| 10 | 22058 |
| 11 | 19380 |
| 12 | 28108 |
| 13 | 13245 |
| 14 | 14328 |
| 15 | 24567 |
| 16 | 7552 |
| 17 | 7890 |
| 18 | 12832 |
| 19 | 5884 |
| 20 | 6949 |
| 21 | 10041 |
| 22 | 4090 |
| 23 | 3477 |
| 24 | 5979 |
| 25 | 3281 |
| 26 | 2564 |
| 27 | 4175 |
| 28 | 2090 |
| 29 | 1853 |
| 30 | 3711 |
| 31 | 1088 |
| 32 | 1164 |
| 33 | 2107 |
| 34 | 825 |
| 35 | 1202 |
| 36 | 1137 |
| 37 | 582 |
| 38 | 490 |
| 39 | 955 |
| 40 | 504 |
| 41 | 352 |
| 42 | 719 |
| 43 | 256 |
| 44 | 254 |
| 45 | 535 |
| 46 | 173 |
| 47 | 142 |
| 48 | 279 |
| 49 | 157 |
| 50 | 158 |
| 51 | 181 |
| 52 | 85 |
| 53 | 72 |
| 54 | 143 |
| 55 | 78 |
| 56 | 57 |
| 57 | 90 |
| 58 | 39 |
| 59 | 34 |
| 60 | 81 |
| 61 | 43 |
| 62 | 29 |
| 63 | 54 |
| 64 | 16 |
| 65 | 23 |
| 66 | 38 |
| 67 | 12 |
| 68 | 13 |
| 69 | 27 |
| 70 | 9 |
| 71 | 2 |
| 72 | 19 |
| 73 | 2 |
| 74 | 6 |
| 75 | 8 |
| 76 | 4 |
| 77 | 5 |
| 78 | 11 |
| 79 | 5 |
| 80 | 3 |
| 81 | 2 |
| 82 | 4 |
| 83 | 1 |
| 84 | 10 |
| 85 | 1 |
| 88 | 1 |
| 90 | 1 |
| 91 | 2 |
| 92 | 1 |
| 93 | 1 |
| 95 | 1 |
| 107 | 1 |
| 117 | 1 |

## Tie investigation

The proved monotonicity rules out ties inside either fixed one-parameter
family.  In addition, there is a short modular obstruction for the most
important cross-family case, the Sophie Germain pair `(ell, 2ell+1)`:

* if `ell > 3` and `2ell+1` are prime, then both are congruent to `2 mod 3`;
* consequently `9` divides the unreduced family-B denominator
  `(p^2-p+1)(ell^2-ell+1)`, while `3` does not divide its numerator;
* `Phi_6(x) = x^2-x+1` is never divisible by `9`, and
  `Phi_10(q) = q^4-q^3+q^2-q+1` is never divisible by `3`;
* hence `9` never divides the unreduced family-A denominator.

Cross-multiplication therefore rules out an exact tie between family A and a
Sophie-Germain-pair family-B value.  This argument does not yet cover family-B
values with multiplier `j >= 2`, and the general cross-family tie question
remains unproved.  The scan found no exact ties.
