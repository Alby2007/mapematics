# Brief 5 scoring results (independent)

Scored 2026-12-16 by Claude on Devin's frozen Brief 5 outputs (repo commit fa3c613, pre-rewrite hash), against brief-4-analogy-gold.md.

## E3: rank of gold analogy pairs in the statement detector, per run

Ranks out of n pairs. Random placement would put a pair around n/2.

| gold pair | Judson alone (n=57,800) | Ernst alone (n=23,895) | Judson groups x Ernst rings (n=20,060) | Ernst groups x Judson rings (n=68,850) |
|---|---|---|---|---|
| A1 subgroup ~ subring | 2059 | 109 | 89 | 386 |
| A2 normal subgroup ~ ideal | 132 | 112 | 81 | 511 |
| A3 quotient group ~ quotient ring | 83 | 998 | 126 | 2659 |
| A4 group hom ~ ring hom | 66 | 20 | 44 | 20 |
| A5 kernel ~ kernel | 1 | 1 | 2 | 1 |
| A6 isomorphism | 67 | 4 | 9 | 3 |
| A7 First Isomorphism Theorem | 5 | 52 | 319 | 46 |
| A8 canonical homomorphism | 8 | 212 | 276 | 15 |
| B10 Correspondence Theorem | 2 | n/a | n/a | 1416 |
| B11 Second / Third Isomorphism | 3 / 4 | n/a | n/a | 848 / 267 |
| B14 cyclic subgroup ~ principal ideal | 6496 | 5991 | 7439 | 7610 |
| B16 abelian ~ commutative ring | 1679 | 200 | 546 | 5576 |
| C19 simple group ~ field | 3193 | n/a | 1139 | n/a |

Gold pairs in the top 10 / top 30: Judson alone 6 / 6; Ernst alone 2 / 3; cross runs 2 / 2 and 2 / 4.

Reading: the statement detector survives the change of author for the core definitions (kernel, isomorphism, homomorphism, subgroup/subring, normal subgroup/ideal all stay in roughly the top 0.5% of pairs across authors). The theorem-level matches that dominated Judson's own top 10 (isomorphism theorems, correspondence theorem) drop to ranks 46 to 1,416 across authors, so those were largely the author's mirrored wording. Devin's "finds the isomorphism-theorem pairs" across authors is an overstatement.

mathlib detector: no gold pair in the top 30 of any run, despite passing its null. Combined ranking is worse than statement alone in every run. Passing a generic null doesn't mean a detector finds analogies.

Proof-reuse detector (Judson only, 9 pairs): its top 4 are all tier A gold (kernel 1, canonical 2, first isomorphism theorem 3, quotient 4).

## E2: book agreement
73 consensus edges vs a null mean of 15.4 (max 26): robust. Confirmation table: consensus 56.2%, Judson-only 55.6%, Ernst-only 14.7%. findings-5 states this honestly (prediction half-right); Devin's chat summary overstated it. Caveat: those rates are within 3 hops, with no null reported for them. Earlier headline metrics were hop-1 with a null.

## Reviews
- Ernst to mathlib (review/alignment_sample_ernst.claude.md): 30/40 (75%). Confidence >= 0.85: 26/33 (79%). Two justifications still contain the placeholder "check exact mathlib name at assembly"; both wrong.
- Ernst to Judson book-to-book (review/alignment_sample_ernst_judson.claude.md): 17/30 (57%). Patterns: theorems matched to definitions and labelled exact (4), different statements matched as "related" (5), build-up inheritance producing nonsense matches for practice problems (3), generality label (1).

## Lean audit (Ernst, 14 files)
- ernst-ring-first-isomorphism-theorem witness adds a Surjective hypothesis Ernst doesn't have: unfaithful. RingHom.quotientKerEquivRange is the faithful match.
- Both witness files have an empty Ernst-statement comment (the faithfulness anchor rule is broken).
- Ernst rows use plain "verified": the Brief 4 full/partial split wasn't applied. Ring arithmetic identities (2 of 6 claims), cancellation (one side) and prime order (checks IsCyclic, not isomorphic to Z_p) are partial.
