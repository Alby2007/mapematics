


## Refutation registry (Part F requirement)

| refutation | witness | citation |
|---|---|---|
| `Ideal.Quotient.isDomain_iff_prime` weakened | trivial quotient I = top over ZMod 2/4 and trivial ring | census tier 2, `rw [Ideal.isPrime_iff]; tauto`; Brief-11 pos27 mechanism |
| `isOfFinOrder_of_finite` finite-dropped | zero element of monoid-with-zero (ZMod 2, ZMod2xZMod2, Multiplicative probes) | census tier 2, `simp [isOfFinOrder_iff_pow_eq_one]` |
| `orderOf_dvd_natCard` finite-dropped (2 duplicate rows) | x = 0 in ZMod n (n<=8) and 2x2 matrices over ZMod 2 | census tier 2, `rw [orderOf_zero]; norm_num` family |
| `Polynomial.dvd_C_mul` field to commring+domain | Z[X]: p = C 2, q = X, a = 2 | agent tier pos0, `lean/generalise_v4/agent/pos000.lean` |

All tier-2 refutations verified: unique instantiations recompile standalone,
correct arity, faithful to frozen weakened statements (test-enforced).

## Claims ledger v2 (A4 split)

**compiles** (the Lean is right): all four census refutation instantiations
(20 verified blocks), the three tier-1 exact? closures, the pos0 Z[X]
counterexample, the pos1 partial proof path up to its incomplete step.

**meaningful** (non-trivial, non-cosmetic, non-degenerate, absent upstream):
NONE newly proved-general in this brief. The two FiniteField tier-1 hits are
already-in-mathlib (not absent) and vacuous-by-Wedderburn as mathematics;
`degree_pos_of_irreducible` is already-in-mathlib. Refutations are not
generalisations. Only `meaningful` results may be called generalisations —
this brief contributes zero new ones, which is itself the census's honest
signal: in the automated-reach region of the pool, mathlib's weakenings are
either already there or broken on tiny structures, and the residue (109/116)
needs the agent tier that the time budget did not reach.
