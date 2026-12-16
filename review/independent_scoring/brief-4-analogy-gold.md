# Brief 4 holdout: group/ring theory connections (released after scoring)

Released 2026-12-16 after Briefs 4 and 5 were scored. Written before any Brief 4 output existed (2026-12-15) and kept away from the agent until then.

Concept names are given by meaning, not by the agent's concept ids, because those didn't exist yet. When scoring, match by meaning.

## E2: analogies (same role in each field, neither built from the other)

### Tier A: core. Any working detector should rank most of these highly.
1. subgroup ↔ subring
2. normal subgroup ↔ ideal (both are exactly the kernels of homomorphisms)
3. quotient group G/N ↔ quotient ring R/I
4. group homomorphism ↔ ring homomorphism
5. kernel of a group homomorphism ↔ kernel of a ring homomorphism
6. group isomorphism ↔ ring isomorphism
7. First Isomorphism Theorem (groups) ↔ First Isomorphism Theorem (rings)
8. canonical/natural homomorphism G → G/N ↔ canonical homomorphism R → R/I
9. cosets gN ↔ cosets r + I

### Tier B: standard. A good detector should find several.
10. Correspondence Theorem (groups) ↔ Correspondence Theorem (rings), if Judson states the ring version
11. Second/Third Isomorphism Theorems (groups) ↔ ring versions, if stated
12. maximal normal subgroup with G/N simple ↔ maximal ideal with R/M a field
13. direct product of groups ↔ direct product of rings
14. cyclic subgroup ⟨a⟩ ↔ principal ideal ⟨a⟩
15. "every subgroup of Z is cyclic" ↔ "Z is a principal ideal domain" (or PID in general)
16. abelian group ↔ commutative ring
17. trivial subgroup {e} ↔ zero ideal {0}
18. Z_n as a group ↔ Z_n as a ring

### Tier C: subtle. Finding any of these would be impressive.
19. simple group ↔ field (as "no nontrivial normal subgroups/ideals", for commutative rings)
20. Cayley's theorem (group embeds in permutations) ↔ ring embeds in its endomorphism ring, if Judson has it
21. order of an element ↔ characteristic of a ring (as an analogy; it's also a dependency, see below)

### Post-hoc additions (added 2026-12-16 after Brief 4 scoring; count separately, since they weren't pre-registered)
22. center of a group ↔ center of a ring (found by the Brief 4 statement detector at rank 13)
23. basic homomorphism properties (identity and inverses preserved) ↔ ring homomorphism properties (rank 26)

### Not analogies (should NOT count as hits)
- Pairs that are really dependencies (below) presented as analogies
- Same word, different idea: "unit" vs "identity", "order of a group" vs "order of a polynomial"/"degree"
- Lagrange's theorem ↔ anything in ring theory (there is no real ring analogue in Judson)

## E1: expected cross-discipline dependencies (ring theory built on group theory)
1. ring → abelian group (addition forms an abelian group)
2. ideal → (additive) subgroup / normal subgroup
3. quotient ring → quotient group / cosets of the additive subgroup
4. ring homomorphism → group homomorphism (of the additive groups)
5. group of units U(R) → group
6. characteristic → order of an element (additive order of 1)
7. Z_n ring → Z_n group / integers mod n
8. kernel of a ring homomorphism → kernel of a group homomorphism
9. polynomial ring facts that use group facts (e.g. roots of unity forming a cyclic group), if present

## Brief 5 use
Reused for Brief 5's Ernst-alone and cross-author rankings, matching concepts by meaning. Ernst covers groups up to the First Isomorphism Theorem and rings up to maximal and prime ideals, so tier B items on PIDs, direct products and Z_n may not be scorable there.

## How to score
- For each detector and the combined ranking: precision@10 and @30 against tiers A+B, recall of tier A in the top 30, and any tier C hits.
- Compare against the detector's own null model.
- E1: recall of the expected dependencies among the cross-discipline edges (Judson side and mathlib side separately).
