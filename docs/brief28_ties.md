# Cross-family ties: Brief 28 status

This note continues the general tie problem from Brief 27: compare an arbitrary
family-A value `A(q,p)` with an arbitrary family-B value `S(ell,p')`, without
assuming that `(ell,p')` is a Sophie Germain pair.  It separates what is now
formalised from what remains open.

## Three-adic valuation classification

Brief 27 used the exact valuation `-2` of a Sophie Germain pair.  For a general
family-B configuration the valuation is not constant, but it is still
constrained.  The theorem

```
padicValRat_three_familyB_eq_neg_two_or_nonneg
```

proves that `v_3(S(ell,p'))` is either exactly `-2` or nonnegative.  In
particular it is never `-1`.

On the family-A side,

```
padicValRat_three_familyA_eq_neg_one_of_mod_two
```

proves that if `q ≡ p ≡ 2 (mod 3)`, then `v_3(A(q,p)) = -1`.  Consequently

```
familyA_ne_familyB_of_mod_two_three_adic
```

excludes every cross-family tie in that congruence class, with no size or index
hypothesis on `ell` and `p'`.

## The deficit identity

Both configuration values have a simple deficit from `1`:

```
1 - A(q,p) = q^3 (q-1) (p-1)^2 / (Phi10(q) Phi6(p)),
1 - S(ell,p') = ell (ell-1) (p'-1)^2 / (Phi6(ell) Phi6(p')).
```

These identities are formalised as `one_sub_qConfigValue_eq` and
`one_sub_sgConfigValue_eq`.  Equality of the two configuration values therefore
implies the exact cross-multiplied identity in
`familyA_eq_familyB_imp_cross_mul`.

That identity gives a strong `q`-adic necessary condition.  Since `q | p-1`,
the family-A deficit numerator contributes at least `q^5`.  The family-A
denominator is coprime to `q`: `Phi10(q) ≡ 1 (mod q)`, while `p ≡ 1 (mod q)`
implies `Phi6(p) ≡ 1 (mod q)`.  If `q` divides neither `ell` nor `ell-1`,
those coprime factors can be removed and equality implies

```
q^5 | (p'-1)^2,   hence   q^3 | p'-1.
```

This is

```
familyA_eq_familyB_imp_q_cube_dvd_pred.
```

## A wide no-tie range

For odd primes in the range `q < ell < 2q`, the two coprimality conditions on
`ell` hold automatically.  In a genuine family-B configuration, `2ell | p'-1`.
Since `q^3` and `2ell` are coprime, a tie would force

```
2 ell q^3 | p'-1.
```

Thus `p' >= 2ell q^3 + 1`.  Equivalently, if `p' = 2j ell + 1`, a tie forces
`j >= q^3`.  The formal contrapositive is

```
familyA_ne_familyB_of_between_and_index_lt_cube:
q < ell < 2q,  j < q^3  ==>  A(q,p) != S(ell,2j ell+1).
```

This does not prove the unrestricted no-tie statement, but the excluded range
is very wide: all configurations with small progression index, including every
Sophie Germain pair in the usual transition range, are covered.

## Five-adic and Phi6-prime attempts

No independent five-adic obstruction was found.  Prime divisors of a `Phi6`
value are `3` or congruent to `1 mod 3`, so `5` never divides either factor of
a family-B denominator.  A five-adic asymmetry can therefore come only from
`5 | Phi10(q)`, which is part of the existing Phi10-prime route rather than an
independent mechanism.  Away from that case both sides can have five-adic valuation
zero, so combining three- and five-adic valuations does not close the remaining
cases.

The same obstruction applies to other possible `Phi6`-prime arguments.  The
prime divisors of `Phi10(q)` that are `2 mod 3` are already covered by Brief
27's route two whenever they are not cancelled by `p-1`.  The difficult cases
are those in which every such prime is cancelled, or all available Phi10 prime
divisors are `1 mod 3` and can occur in family-B denominators.

## Exact finite scan

The script `scripts/brief28_tie_scan.py` compares reduced rational values
exactly.  In the range

```
5 <= q <= 2000,   p = 2kq+1 prime,   p <= 10^7,
5 <= ell <= 5000, p' = 2j ell+1 prime, p' <= 10^7,
```

it enumerates 1,039,746 family-A configurations and 1,114,641 family-B
configurations.  All family-A values in the scan were distinct, and there were
no exact cross-family ties.  The summary is `data/brief28_tie_scan.csv`; the
empty witness file is `data/brief28_tie_witnesses.csv`.  This is finite-range
evidence only.

## What remains open

The unrestricted statement that no family-A value equals any family-B value is
still unproved.  The principal missing cases are large progression indices
`j >= q^3`, configurations with `ell` outside `(q,2q)`, and cases in which the
Phi10-prime valuation route is unavailable or cancelled.  No tie is known.
