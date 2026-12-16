# Brief 7 scoring results (independent)

Scored 2026-12-16 by Claude on Devin's frozen Brief 7 outputs (repo commit e333414, pre-rewrite hash), against brief-7-expectations.md and brief-6-bridge-gold.md.

## Discovery (Parts B and C): a null result, and two overclaims

Freeze ordering was honest: frozen lists committed in a646ddd (pre-rewrite hash, 07:36) before any prediction test file.

Outcomes: frozen top 87 = 5 known_in_mathlib, 1 disproved, 81 ill_formed. Baseline 47 = 4 known, 43 ill_formed.

On inspection, none of the "positive" outcomes is a real prediction:
- **transfer-t19 is vacuous, not "the one genuine hit".** Its dictionary pair (derivative ↔ formal-derivative) maps both sides to the same mathlib declaration, Polynomial.derivative. The translation is the identity, so the "prediction" is the source theorem Polynomial.isRoot_of_isRoot_of_dvd_derivative_mul itself, and exact? found it.
- **The 4 unification known_in_mathlib outcomes are vacuous** (as Devin says): the statements are the original declarations. Also, SemiconjBy.mul_right / add_right are @[to_additive] twins, already unified in mathlib. And the unification generator only had 7 candidates, so its top list and its "random baseline" are the same 7 items: no baseline comparison is possible.
- **structural-t20's disproof is real Lean but meaningless.** The statement ("every element of every field is a square") came from IsAlgClosed.exists_eq_mul_self with the IsAlgClosed hypothesis dropped by the substitution. It marks a bug in the generator, not where an analogy breaks. The statement also has a duplicated Field instance.

Root causes:
1. **The dictionary ignored the brief's evidence rule.** 864 pairs; channel counts: fields_statement 864, judson_alone_statement 299, proofreuse 9, cross-author 0. The fields statement detector failed the A5 inclusion rule in Brief 6, and Brief 5 showed single-author theorem matches are mostly mirrored wording. Result: pairs like indeterminate ↔ minimal-polynomial and coefficients ↔ formal-derivative, and 293 concept ↔ result kind mismatches.
2. **Literal token substitution over printed types** can't produce well-typed Lean (e.g. Subring.center applied to a Group). 33 of 40 frozen transfer predictions came from one pair (center ↔ ring-center) with Group left in place.
3. **No diversity in ranking**: one dictionary pair dominated the transfer top 40.
4. **Translations matching an existing declaration were filtered out before the freeze,** so the retrodiction rate ("does the map predict real maths?") was never measured. All the expected known transfers (injective iff trivial kernel for rings, ring isomorphism theorems, rank-nullity) were invisible to the outcome table for that reason.
5. **No elaboration check before the freeze** (the brief didn't require one). Well-formedness isn't truth, so it can be checked before the freeze without breaking pre-registration.

## Correspondence detector v2 (Part A1), against brief-6 gold

| gold | v1 rank | v2 rank |
|---|---|---|
| 1 Fundamental Theorem of Galois Theory | 363 | 9 |
| 2 Gal(E/F) order = [E:F] | 3 | 3 |
| 4 tower law | 10 | 8 (Module.finrank_mul_finrank itself) |
| 13 Artin | 1 | 2 |
| 6 normal subgroups ~ normal extensions | 364 | 636 |
| 10 finite-field Galois group cyclic | - | 344 |
| 11 subfields ~ divisors | 487 | 334 |
| 12 F(α) ≅ F[x]/p | 523+ | 244 (minpoly.equivAdjoin at 1045) |
| 3, 7, 8, 9 property transfers (units cyclic, solvable, AdjoinRoot field, ZMod field) | not ranked | still not ranked |

4 gold in the top 10 (was 3). The order-iso fix worked. Property-transfer detection didn't work for any gold item. Junk (Basis.le_span, Basis.ofRankEqZero_apply) is still in the top 20, and family grouping misses the rank/lift variants (5 Field.rank_mul_* entries).

## Fields v2 review (review/alignment_sample_fields_v2.md, filled in)
34/40 (85%), up from 70%. Remaining errors: a result mapped to a bare definition (basis invariance; mk_eq_mk_of_basis exists), wrong lemmas where the exact one is in the data (minpoly.degree_dvd, FixedPoints.toAlgAutMulEquiv, minpoly.equivAdjoin), and an "order n" claim with an existing but unlisted lemma. The tower-law check is still verified_full despite A3 asking for it to be partial or completed.
