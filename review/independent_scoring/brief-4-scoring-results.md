# Brief 4 scoring results (independent, against brief-4-analogy-gold.md)

Scored 2026-12-16 by Claude on Devin's frozen Brief 4 outputs (repo commit 0566d9c, pre-rewrite hash). Ranks are out of 57,800 group/ring concept pairs (6,896 for the mathlib detector).

## E2 analogies: rank of each gold pair per detector

| gold pair | statement | structural | combined | mathlib |
|---|---|---|---|---|
| A1 subgroup ~ subring | 2059 | 15561 | 7049 | - |
| A2 normal subgroup ~ ideal | 132 | 6 | 38 | - |
| A3 quotient group ~ quotient ring | 83 | 14396 | 1326 | 2052 |
| A4 group hom ~ ring hom | 66 | 15011 | 622 | - |
| A5 kernel ~ kernel (incl. "kernel is normal/ideal") | 1 | 20918 | 2009 | 1428 |
| A6 isomorphism | 67 | 16859 | 16795 | 5278 |
| A7 First Isomorphism Theorem | 5 | 26976 | 2473 | 1136 |
| A8 canonical homomorphism | 8 | 5949 | 27 | 409 |
| B10 Correspondence Theorem | 2 | 14320 | 9 | - |
| B11 Second Isomorphism Theorem | 3 | 25131 | 1516 | - |
| B11 Third Isomorphism Theorem | 4 | 9935 | 1 | - |
| B14 cyclic subgroup ~ principal ideal | 6496 | 18419 | 28298 | 6155 |
| B15 Z subgroups cyclic ~ Z is a PID | 5972 | 28910 | 15238 | 111 |
| B16 abelian ~ commutative ring | 1679 | 13610 | 3271 | - |
| B17 trivial subgroup ~ trivial ideals | 386 | 9543 | 139 | - |
| C19 simple group ~ field | 3193 | 18241 | 12542 | - |
| C21 order ~ characteristic | 9795 | 13744 | 8206 | - |
| (valid, missing from gold) center ~ ring center | 13 | 49025 | 14120 | 504 |
| (valid, missing from gold) hom properties | 26 | 25629 | 4817 | 1392 |

A9 (cosets), B12, B13, B18, C20 not scorable: no matching concept on one side.

Summary:
- Statement detector: 5 distinct gold analogies in its top 10, 6 in its top 30 (plus 2 valid ones the gold list missed). Strong on theorems Judson wrote in parallel wording, weak on definitions. Likely inflated by single-author mirroring.
- Structural detector: null, agrees with Devin's null model. normal~ideal at rank 6 is a hub-degree coincidence (hubs pair with hubs throughout its top 30).
- mathlib detector: no gold pair in the top 30. The top is dominated by trivial shared axioms (mul_assoc, zero_add). Needs rarity weighting.
- Combined: worse than statement alone (3 gold in top 30), because the structural detector that failed its null was still included.
- Tier C: no hits from any detector.

## E1 dependencies (Judson side)
6 of 9 expected found: ring axioms -> group, quotient ring -> quotient group, characteristic -> order (the only mathlib-confirmed one), Z_n ring -> Z_n group, kernel (ring) -> kernel normal (group), roots of unity / cyclic (found in reverse, as a forward reference). Missing: ideal -> subgroup, ring hom -> group hom, units -> group.

Key observation: 4 of Judson's 11 cross-discipline edges are tier A analogies (first isomorphism theorem, quotient, canonical hom, kernel), proved "as for groups". In the textbook, analogies appear as proof dependencies; mathlib develops them separately, which explains the 1/9 cross-confirmation. Judson cross-discipline proof edges as an analogy detector: 4/11 tier A.

## Ring alignment review (review/alignment_sample_ring.claude.md)
25/40 right (62%). Confidence >= 0.85: 18/25 (72%), against 23/23 for group theory v3. Main cause: the unity convention. Judson's rings, subrings and ring homs don't require 1; mathlib's do. The core concepts were all labelled exact at 0.95 although NonUnitalRing/NonUnitalSubring exist, and the agent states the convention itself under ring-unity. Other errors: 4 false absence/scope claims, 4 bundled statements labelled exact, 2 results realized by a definition or projection, 1 different statement. Excluding the unity and generality-label items, high-confidence precision is 22/25 (88%).
