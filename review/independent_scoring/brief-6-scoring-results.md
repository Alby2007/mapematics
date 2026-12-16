# Brief 6 scoring results (independent)

Scored 2026-12-16 by Claude on Devin's frozen Brief 6 outputs (repo commit f1cadc5, pre-rewrite hash), against brief-6-bridge-gold.md.

## Correspondences: rank of gold items in the combined ranking (842 entries, essentially the mathlib signal)

| gold | best rank | declaration |
|---|---|---|
| 1 Fundamental Theorem of Galois Theory (order iso) | 363 | IsGalois.intermediateFieldEquivSubgroup |
| 2 Gal(E/F) order = [E:F] | 3 | IsGaloisGroup.card_eq_finrank (IsGalois.card_aut_eq_finrank itself not a candidate) |
| 3 multiplicative group of finite field cyclic | not ranked | aligned in the concept layer (instIsCyclicUnitsOfFinite) and Lean-verified, but instance-shaped, so the detector misses it |
| 4 tower law | 10 | Algebra.IsAlgebraic.finrank_mul_finrank (Module.finrank_mul_finrank itself not a candidate) |
| 5 extension is a vector space | n/a | definitional |
| 6 normal subgroups ~ normal extensions | 364 | IsGalois.normalAutEquivQuotient |
| 7 solvable by radicals ~ solvable group | not ranked | |
| 8 F[x]/p field iff p irreducible | not ranked | AdjoinRoot.instField is a boundary instance |
| 9 Z_p field | not ranked | ZMod.instField boundary instance |
| 10 finite-field Galois group cyclic / Frobenius | not ranked as such | FiniteField.instIsCyclicAlgEquivOfFinite exists (instance); Frobenius lemmas rank 22+ |
| 11 subfields of GF(p^n) ~ divisors of n | 487 | FiniteField.card_algHom_of_finrank_dvd |
| 12 degree of algebraic element = degree of minimal polynomial | 523+ | |
| 13 Artin: [E : E^G] = |G| | 1 | FixedPoints.finrank_eq_card |

Top 20: 3 gold items (Artin, Galois order = degree, tower law), crowded by duplicates (4 IsGaloisGroup variants), separable/inseparable degree products, Kummer-theory entries (valid, not in gold), and 2 junk entries (Basis.le_span'', Basis.ofRankEqZero_apply).
Reading: the detector finds "invariant equalities" well, misses order isomorphisms (rank 363/364) and anything stated as an instance or property transfer (cyclic, solvable, is a field). The textbook signal found only 2 candidates, neither gold.

## Analogies (fields_analogy statement detector, 141,680 pairs)
New-discipline gold analogies: subspace~subgroup 2,600; kernel of linear map~kernel 4,999; field automorphisms~automorphism 4,738; subfield~subring 8,237; linear transformation~homomorphism 39,506; basis~generating set 61,881. None in the top 1,000. The statement detector's group/ring success doesn't extend to linear algebra or fields, even within one author: those chapters aren't written in parallel wording.

## Dependencies
field -> linear algebra: 0/9 confirmed vs null 13.3% at hop 3. Devin calls it "a strong hint"; with 9 edges, P(0/9 | 13%) is about 0.29, so it's not significant. The linear algebra alignment also has false nones (linear-transformation, direct sum, dual basis all labelled none or "outside scope" though LinearMap, DirectSum and Module.Basis.dualBasis exist as boundary nodes). The linear-transformation row carries a stale justification mentioning "the group extraction scope".

## Reviews
- Fields to mathlib (review/alignment_sample_fields.claude.md): 28/40 (70%). Confidence >= 0.85: 18/21 (86%). Main patterns: relative vs absolute algebraic closure confusion (3 items), wrong lemma where the exact one is in the data (3), a result mapped to a definition (1), a false absence claim (Transcendental exists), and a coverage note that narrows Judson's claim.
- Ernst to Judson v2 (review/alignment_sample_ernst_judson_v2.claude.md): 29/30 (97%), up from 17/30. The Part A matching rules worked.

## Lean audit (fields, 15 files)
- splitting-field-uniqueness is marked verified_full but checks SplittingField ≃ SplittingFieldAux, an internal implementation equivalence, not uniqueness of splitting fields up to isomorphism (Polynomial.IsSplittingField.algEquiv is the right shape). Unfaithful.
- galois-group-order-equals-degree is verified_full but assumes IsGalois in place of Judson's "splitting field of a polynomial with no repeated roots". The hypothesis audit should have flagged it.
- tower-law is verified_full but doesn't check "K is a finite extension of F".
- Fundamental theorem of Galois theory, minimal polynomial and Galois characterizations are honestly partial. The multiplicative-group-cyclic check is faithful.

## E2 (rerun)
Consensus 60.0% vs null 3.0% at hop 1, Judson-only 57.4%, Ernst-only 18.4%, all with nulls. Agreement robust after cleanup (80 consensus edges).
