# The v4 frontier: from Sophie Germain primes to the index condition

This note records the status of the weakened numerical input used by the
general-`q` theorem.  It is a status document, not a proof of any remaining
arithmetic hypothesis.

## The group-theoretic input

Brief 25–27 used Step 1′, which required a cyclic subgroup of index below
`4r`.  The v4 argument widens this to index below `qr`.  Write

```
tau(q) = (1 + (q+1)^2/(2q^3))/(q^2+3q+3) + (q+1)^2/q^4.
```

If the maximal configuration value `c(q)` satisfies `tau(q) < c(q)`, then:

1. for every largest prime divisor `r`, some element generates a cyclic
   subgroup of index below `qr`;
2. if `r` divides that index, minimality of the prime divisors forces the
   index to be exactly `r`, returning to the earlier Theorem 3.1 route;
3. otherwise a Sylow `r`-subgroup is cyclic.  Either it is normal, or Burnside
   transfer applies and the non-normal case is estimated by splitting its
   elements into central elements, generators of Sylow subgroups, and other
   non-central elements.  The generators see conjugacy index exactly `n_r`;
   this removes the extra factor of `n_r` from the dominant term and gives
   `psi'(G) <= tau(q)`.

Thus the whole sharp theorem is reduced to the single numerical inequality
`tau(q) < c(q)`.  In Lean this is `generalQ_sharp_of_tau`; it includes both the
bound and the `IsGeneralQExtremal` equality classification.

## The index condition

The principal arithmetic input is now

```
IC(q) := 2 * primeIndex q + 2 <= q,
```

where `primeIndex q` is the least positive `k` for which `2kq+1` is prime.
Equivalently, the least prime congruent to `1 mod 2q` is small enough for the
family-A configuration to beat `tau(q)`.  The uniform certificate
`tau_lt_familyA_of_index` proves that `2k+2 <= q` suffices, so
`tau_lt_configMax_of_IC` and `generalQ_sharp_of_IC` follow.

The older frontier `NT(q)` still suffices: `T(q) > tau(q)` for `q >= 8`, so
`generalQ_sharp_of_NT_or_IC` covers either hypothesis.  Family-B
configurations can also beat `tau(q)`: in qualitative terms, a prime `ell`
slightly above `q` with a small prime `p' = 1 mod 2ell` gives another route.
This is not needed for the formal family-A theorem and has not been developed
beyond that observation.

## Proved formally

- Step 1″, `step1_index_lt_q_mul_r`.
- The refined non-normal estimate, `psiRatio_le_of_nonnormal_cyclic_sylow`,
  and its uniform consequence `psiRatio_le_tau`.
- The v4 parametric bound and equality frameworks.
- `generalQ_sharp_of_tau` for every prime `q >= 5`.
- The uniform family-A certificate `tau_lt_familyA_of_index`.
- `generalQ_sharp_of_IC` and `generalQ_sharp_of_NT_or_IC`.
- Finite certificates `ic_of_le` for every prime `5 <= q <= 10000`, and hence
  the unconditional finite-range theorem `generalQ_sharp_of_le_N`.

## Open

`IC(q)` for every prime `q` is open.  It is a Linnik-type statement about the
least prime in one residue class, of strength roughly “the least prime is below
`q^2`”.  Unlike the earlier `NT` frontier, no implication from the universal
form of `IC` to the infinitude of Sophie Germain primes is known.  Heuristic
expectations are much stronger than the required bound, but this document makes
no claim about GRH or about unconditional almost-all-`q` results.

## Observed in data only

The scan `scripts/brief28_ic_scan.rs` reached `q <= 100000000`.  It examined
5,761,453 primes `q >= 5`; no failure of `IC` was found.  The largest observed
index was `k=142`, at `q=73342163`; the largest observed `(2k+2)/q` was `6/7`,
at `q=7`; and the largest observed `p_A/(q log^2 q)` was approximately
`1.159510403222796`, at `q=19`.  These are computations, not proofs outside
their finite range.

The exact scan `scripts/brief28_ctau_scan.py`, using the Brief 26
finite-candidate rule for `c(q)`, reached `q <= 1000000`.  The minimum observed
ratio `c(q)/tau(q)` was `5529337331/4154700187` (about `1.33086313864505`), at
`q=7`.  Again this is finite-range data, not an asymptotic statement.
