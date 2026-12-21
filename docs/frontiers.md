# The exact frontier of the Step-1 method

> **Status: superseded as the current frontier.** This note records the
> original `NT(q)` frontier of the Step-1 method (Briefs 25–27 era). The
> current frontier is the weaker index condition `IC(q)` documented in
> `docs/frontiers_v4.md`; `NT(q)` still suffices as a hypothesis
> (`generalQ_sharp_of_NT_or_IC`) but is no longer the boundary of the method.
> The content below is retained unchanged for provenance.

For an odd prime `q`, write

```
T(q) = (q + 3) / (4 q (q + 2))
```

for the uniform Step-1 threshold, and let `c(q)` be the largest value of the
two restricted configuration families.  The group-theoretic part of the sharp
general-`q` theorem uses exactly one numerical input: `T(q) < c(q)`.  Once
that inequality is available, maximality and the parametric classification give
the sharp upper bound and its equality classification without further
arithmetic input.  This is formalised as `generalQ_sharp_of_threshold`.

## The exact numerical criterion

Define

```
NT(q) := SGCondition(q)
         ∨ ((q + 2) is prime ∧ (4q + 9) is prime).
```

The second clause is the smallest possible index-two family-B pair
`(ℓ, p') = (q + 2, 4q + 9)`.  For prime `q ≥ 11`, Lean now proves

```
T(q) < c(q)  ↔  NT(q)
```

as `configMax_gt_threshold_iff`.  Consequently the sharp theorem is available
exactly under this numerical condition (`generalQ_sharp_of_NT`).

The proof is exhaustive over the two configuration families:

- a family-A configuration with progression index `1` or `2` is above the
  threshold, while index `3` is already below it and larger indices are smaller;
- a Sophie Germain pair `(ℓ, 2ℓ + 1)` is above the threshold up to the odd
  endpoint `ℓ = 2q - 1`, while the curve at `ℓ = 2q + 1` is below it;
  the strict-interval cutoff itself is sharp: for `q >= 20`, a Sophie
  Germain prime exactly at `2q - 1` can lose to the index-two pair
  `(q + 2, 4q + 9)`;
- an index-two pair `(ℓ, 4ℓ + 1)` is above the threshold at the first possible
  odd modulus `ℓ = q + 2`, but below it from `ℓ = q + 4` onward;
- index three is below the threshold already at `(q + 2, 6q + 13)`, and larger
  indices are smaller still.

Each comparison is an exact rational-function certificate.  After clearing
positive denominators, the relevant polynomial is either positive-coefficient
or becomes positive-coefficient after the indicated small shift (`q = 10 + t`
for the family-A index-three certificate and `q = 5 + t` for the positive
index-two certificate).

## What is proved unconditionally

The group theory, the reduction to the single inequality `T(q) < c(q)`, and
the equivalence with `NT(q)` are unconditional for prime `q ≥ 11`.  For every
prime `11 ≤ q ≤ 1000`, the previously certified `SGCondition` cases imply
`NT(q)`, so the sharp theorem remains unconditional in that finite range.

## What is open

No universal proof of `NT(q)` or `SGCondition(q)` is claimed.  Indeed Lean
also proves `infinite_sophieGermain_of_forall_NT`: if `NT(q)` held for every
prime `q ≥ 5`, then there would be infinitely many Sophie Germain primes.
The argument uses primes `q ≡ 1 (mod 15)`: for such primes, `3 | 2q + 1`,
`5 | 4q + 1`, and `3 | q + 2`, so all explicit alternatives are composite and
the interval alternative must supply a Sophie Germain prime in `(q, 2q)`.
Thus the universal frontier statement is at least as difficult as the open
infinitude problem for Sophie Germain primes.

## What is only observed in data

A direct scan of the 78,496 primes `5 ≤ q < 1,000,000` found:

- `SGCondition(q)` holds for all 78,496 of them;
- the extra `(q + 2, 4q + 9)` clause holds for 1,261 primes;
- in every one of those 1,261 cases, `SGCondition(q)` already holds.

Thus no prime below one million was observed where `NT(q)` holds but
`SGCondition(q)` fails.  These are observations only; they are not part of
the logical input to the Lean theorems.
