# Brief 15 — candidates for review

This sheet lists every surviving threshold statement with **no located literature**,
one per family (a family is one mathematical fact: same invariant, property and
constant across hypotheses, reported at its strongest hypothesis). Companion data:
`data/threshold_atlas/evidence_packages.json` (extremals, near-misses, coverage),
`docs/findings-15.md` §5-6 for method and the map comparison.

**Ground rules, restated.** Nothing here is claimed new. These are questions the data
puts, not theorems. Every statement survived falsification on 29,662 groups (orders up
to ~2000 plus isoclinism stress products) with an exactly-reproduced constant — and
every constant is sharp within that window by construction, since the extremal groups
attain it while failing the conclusion. Survival is not evidence of truth: section 5
of the findings documents three families that survive all data yet are false in
general (explicit counterexamples at order 384). Treat each entry as a conjecture
with an evidence package, prioritised by coverage and by how cleanly a literature
attack route is visible.

Total: **75 candidate families** (of 153 surviving families; 20 known, 55 implied, 3 refuted).

## psi_ratio — normalized sum of element orders psi'(G) = psi(G)/psi(C_n) (15 families)

### psi_ratio 1. `psi_ratio(G) > 15/43` implies `d_le2`

- strongest hypothesis: `none`; variants: none, even_order, smallest_prime_2, p_group, nilpotent, solvable, supersolvable
- witnesses in window: 567 groups; extremal (boundary, failing the conclusion): SmallGroup(8,5), SmallGroup(24,15), SmallGroup(40,14)
- threshold stable under train+extended recompute: True
- literature search: The flagship candidate. psi' > 15/43 > 1/3 lands inside the Palfy-Simonyi classification (arXiv:2610.27846), so the truth is decidable by inspection of their tables — but it is not immediate: their corollary only gives a cyclic subgroup of index <= 4, which does not bound generation by 2, and the two-parameter family C3^(b-1):(C3:C2^a) must be checked parameter by parameter. The extremal C2xC2xC2 (8,5) sits exactly at 15/43 and needs 3 generators; strict inequality excludes it. The full extremal set in-window is the coprime family at orders 8m (m odd): consistent with C2^3 x Cm sharing both psi' = 15/43 (psi' is invariant under coprime cyclic factors) and 3-generatedness. Searched: 'sum of element orders generation', 'psi large 2-generated', Iorio-Trombetti M-groups (psi' > 19/43). Nothing located bounding d(G) from psi'.

### psi_ratio 2. `psi_ratio(G) > 99/301` implies `metabelian`

- strongest hypothesis: `none`; variants: none, even_order, smallest_prime_2, solvable
- witnesses in window: 672 groups; extremal (boundary, failing the conclusion): SmallGroup(24,3), SmallGroup(120,15), SmallGroup(168,22)
- threshold stable under train+extended recompute: True
- literature search: Just below 1/3, outside the Palfy-Simonyi range. 99/301 appears as a bound value inside a Palfy-Simonyi proof but not as a classification constant. Extremals (24,3) = SL(2,3)-ish and order-120/168 groups. Nothing located.

### psi_ratio 3. `psi_ratio(G) > 85/301` implies `nil_class_le2`

- strongest hypothesis: `odd_order`; variants: odd_order, smallest_prime_3
- witnesses in window: 147 groups; extremal (boundary, failing the conclusion): SmallGroup(21,1), SmallGroup(105,1), SmallGroup(231,1)
- threshold stable under train+extended recompute: True
- literature search: same constant as the `nilpotent` entry above — 85/301 is exactly psi'(C7:C3) = g_3(7) in the Herzog-Longobardi-Maj g-function framework (Prop 2.2 of the odd-order paper, arXiv:1905.12291). The shape suggests an unstated theorem: 'odd non-nilpotent G has psi' <= g_q(p1) for its smallest primes'. HLM's published bounds are for non-cyclic groups under order-structure constraints, not non-nilpotent ones — the implication is not mechanical. Nothing located as stated.

### psi_ratio 4. `psi_ratio(G) > 85/301` implies `nilpotent`

- strongest hypothesis: `odd_order`; variants: odd_order, smallest_prime_3
- witnesses in window: 147 groups; extremal (boundary, failing the conclusion): SmallGroup(21,1), SmallGroup(105,1), SmallGroup(231,1)
- threshold stable under train+extended recompute: True
- literature search: 85/301 is exactly psi'(C7:C3) = g_3(7) in the Herzog-Longobardi-Maj g-function framework (Prop 2.2 of the odd-order paper, arXiv:1905.12291). The shape suggests an unstated theorem: 'odd non-nilpotent G has psi' <= g_q(p1) for its smallest primes'. HLM's published bounds are for non-cyclic groups under order-structure constraints, not non-nilpotent ones — the implication is not mechanical. Nothing located as stated.

### psi_ratio 5. `psi_ratio(G) > 85/301` implies `normal_sylow_min`

- strongest hypothesis: `smallest_prime_3`; variants: smallest_prime_3
- witnesses in window: 62 groups; extremal (boundary, failing the conclusion): SmallGroup(21,1), SmallGroup(105,1), SmallGroup(231,1)
- threshold stable under train+extended recompute: True
- literature search: same constant as the `nilpotent` entry above — 85/301 is exactly psi'(C7:C3) = g_3(7) in the Herzog-Longobardi-Maj g-function framework (Prop 2.2 of the odd-order paper, arXiv:1905.12291). The shape suggests an unstated theorem: 'odd non-nilpotent G has psi' <= g_q(p1) for its smallest primes'. HLM's published bounds are for non-cyclic groups under order-structure constraints, not non-nilpotent ones — the implication is not mechanical. Nothing located as stated.

### psi_ratio 6. `psi_ratio(G) > 43/183` implies `d_le2`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 516 groups; extremal (boundary, failing the conclusion): SmallGroup(18,4), SmallGroup(90,8), SmallGroup(126,14)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### psi_ratio 7. `psi_ratio(G) > 2621/13021` implies `abelian`

- strongest hypothesis: `smallest_prime_5`; variants: smallest_prime_5
- witnesses in window: 19 groups; extremal (boundary, failing the conclusion): SmallGroup(125,4)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### psi_ratio 8. `psi_ratio(G) > 79/547` implies `d_le2`

- strongest hypothesis: `odd_order`; variants: odd_order, smallest_prime_3
- witnesses in window: 179 groups; extremal (boundary, failing the conclusion): SmallGroup(27,5), SmallGroup(135,5), SmallGroup(189,13)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### psi_ratio 9. `psi_ratio(G) > 331/2331` implies `nil_class_le2`

- strongest hypothesis: `smallest_prime_5`; variants: smallest_prime_5
- witnesses in window: 22 groups; extremal (boundary, failing the conclusion): SmallGroup(55,1)
- threshold stable under train+extended recompute: True
- literature search: same constant as the `nilpotent` entry above — 331/2331 = psi'(C11:C5) = g_5(11), same shape as 85/301 with smallest prime 5. Nothing located as stated.

### psi_ratio 10. `psi_ratio(G) > 331/2331` implies `nilpotent`

- strongest hypothesis: `smallest_prime_5`; variants: smallest_prime_5
- witnesses in window: 22 groups; extremal (boundary, failing the conclusion): SmallGroup(55,1)
- threshold stable under train+extended recompute: True
- literature search: 331/2331 = psi'(C11:C5) = g_5(11), same shape as 85/301 with smallest prime 5. Nothing located as stated.

### psi_ratio 11. `psi_ratio(G) > 331/2331` implies `normal_sylow_min`

- strongest hypothesis: `smallest_prime_5`; variants: smallest_prime_5
- witnesses in window: 22 groups; extremal (boundary, failing the conclusion): SmallGroup(55,1)
- threshold stable under train+extended recompute: True
- literature search: same constant as the `nilpotent` entry above — 331/2331 = psi'(C11:C5) = g_5(11), same shape as 85/301 with smallest prime 5. Nothing located as stated.

### psi_ratio 12. `psi_ratio(G) > 211/1617` implies `metabelian`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 642 groups; extremal (boundary, failing the conclusion): SmallGroup(60,5)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### psi_ratio 13. `psi_ratio(G) > 205/1641` implies `metabelian`

- strongest hypothesis: `supersolvable`; variants: supersolvable
- witnesses in window: 2057 groups; extremal (boundary, failing the conclusion): SmallGroup(54,8)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### psi_ratio 14. `psi_ratio(G) > 269/3641` implies `metabelian`

- strongest hypothesis: `p_group`; variants: p_group, nilpotent
- witnesses in window: 725 groups; extremal (boundary, failing the conclusion): SmallGroup(128,137)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### psi_ratio 15. `psi_ratio(G) > 621/13021` implies `d_le2`

- strongest hypothesis: `smallest_prime_5`; variants: smallest_prime_5
- witnesses in window: 25 groups; extremal (boundary, failing the conclusion): SmallGroup(125,5)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

## cp — commuting probability cp(G) = k(G)/|G| (6 families)

### cp 1. `cp(G) > 1/3` implies `d_le2`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 372 groups; extremal (boundary, failing the conclusion): SmallGroup(18,4), SmallGroup(36,7), SmallGroup(36,13)
- threshold stable under train+extended recompute: True
- literature search: cp > 1/3 forces supersolvable (BMNS 2006) but generation rank is uncontrolled in the literature. Extremal (18,4). Nothing located.

### cp 2. `cp(G) > 5/21` implies `nil_class_le2`

- strongest hypothesis: `odd_order`; variants: odd_order, smallest_prime_3
- witnesses in window: 194 groups; extremal (boundary, failing the conclusion): SmallGroup(21,1), SmallGroup(63,1), SmallGroup(63,3)
- threshold stable under train+extended recompute: True
- literature search: Martinez 2023 thm A gives nilpotency at exactly this constant; whether class <= 2 follows is not in the literature. Rusin's classification only reaches 11/32. Extremal C7:C3 — the non-nilpotent boundary group.

### cp 3. `cp(G) > 5/27` implies `metabelian`

- strongest hypothesis: `supersolvable`; variants: supersolvable
- witnesses in window: 5776 groups; extremal (boundary, failing the conclusion): SmallGroup(54,8), SmallGroup(108,11), SmallGroup(108,28)
- threshold stable under train+extended recompute: True
- literature search: Under supersolvable hypothesis. Nothing located; extremals order 54/108.

### cp 4. `cp(G) > 5/32` implies `metabelian`

- strongest hypothesis: `p_group`; variants: p_group, nilpotent
- witnesses in window: 2762 groups; extremal (boundary, failing the conclusion): SmallGroup(128,928), SmallGroup(128,929), SmallGroup(128,930)
- threshold stable under train+extended recompute: True
- literature search: Sits below Rusin 1979's classification boundary 11/32 — his methods stop there because order-8 derived subgroups enter. Extremals are order-128 groups with |G'| = 16 and derived length 3 (e.g. (128,928)-(128,937)). Searched: 'commuting probability p-groups metabelian', Rusin, Heffernan-MacHale-NiShe. Nothing located.

### cp 5. `cp(G) > 7/55` implies `nil_class_le2`

- strongest hypothesis: `smallest_prime_5`; variants: smallest_prime_5
- witnesses in window: 24 groups; extremal (boundary, failing the conclusion): SmallGroup(55,1)
- threshold stable under train+extended recompute: True
- literature search: Same shape at smallest prime 5, extremal C11:C5. Nothing located.

### cp 6. `cp(G) > 13/150` implies `metabelian`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 713 groups; extremal (boundary, failing the conclusion): SmallGroup(150,5)
- threshold stable under train+extended recompute: True
- literature search: Under cubefree. Nothing located; extremal (150,5).

## orders_ratio — spectrum density eta(G)/tau(n), element-order values over divisors of n (22 families)

*Invariant-level literature note.* No threshold literature located for the spectrum-density invariant eta(G)/tau(n) at any value. Literature on groups with few element orders and on exponent-zero frequency exists but is not ratio-normalized; see the per-family notes.

### orders_ratio 1. `orders_ratio(G) > 13/14` implies `abelian`

- strongest hypothesis: `none`; variants: none, even_order, smallest_prime_2, solvable, supersolvable
- witnesses in window: 255 groups; extremal (boundary, failing the conclusion): SmallGroup(192,1)
- threshold stable under train+extended recompute: True
- literature search: No spectrum-density threshold literature located at any value. Extremal (192,1) has exponent = order without being cyclic and realizes 13 of 14 divisors. Related but distinct literature: groups with few element orders, Thompson-type problems — none ratio-to-divisor-count normalized.

### orders_ratio 2. `orders_ratio(G) > 13/14` implies `cyclic`

- strongest hypothesis: `none`; variants: none, even_order, smallest_prime_2, solvable, supersolvable
- witnesses in window: 255 groups; extremal (boundary, failing the conclusion): SmallGroup(192,1)
- threshold stable under train+extended recompute: True
- literature search: same constant as the `abelian` entry above — No spectrum-density threshold literature located at any value. Extremal (192,1) has exponent = order without being cyclic and realizes 13 of 14 divisors. Related but distinct literature: groups with few element orders, Thompson-type problems — none ratio-to-divisor-count normalized.

### orders_ratio 3. `orders_ratio(G) > 13/14` implies `nil_class_le2`

- strongest hypothesis: `none`; variants: none, even_order, smallest_prime_2, solvable, supersolvable
- witnesses in window: 255 groups; extremal (boundary, failing the conclusion): SmallGroup(192,1)
- threshold stable under train+extended recompute: True
- literature search: same constant as the `abelian` entry above — No spectrum-density threshold literature located at any value. Extremal (192,1) has exponent = order without being cyclic and realizes 13 of 14 divisors. Related but distinct literature: groups with few element orders, Thompson-type problems — none ratio-to-divisor-count normalized.

### orders_ratio 4. `orders_ratio(G) > 13/14` implies `nilpotent`

- strongest hypothesis: `none`; variants: none, even_order, smallest_prime_2, solvable, supersolvable
- witnesses in window: 255 groups; extremal (boundary, failing the conclusion): SmallGroup(192,1)
- threshold stable under train+extended recompute: True
- literature search: same constant as the `abelian` entry above — No spectrum-density threshold literature located at any value. Extremal (192,1) has exponent = order without being cyclic and realizes 13 of 14 divisors. Related but distinct literature: groups with few element orders, Thompson-type problems — none ratio-to-divisor-count normalized.

### orders_ratio 5. `orders_ratio(G) > 13/14` implies `normal_sylow_min`

- strongest hypothesis: `even_order`; variants: even_order, smallest_prime_2
- witnesses in window: 127 groups; extremal (boundary, failing the conclusion): SmallGroup(192,1)
- threshold stable under train+extended recompute: True
- literature search: same constant as the `abelian` entry above — No spectrum-density threshold literature located at any value. Extremal (192,1) has exponent = order without being cyclic and realizes 13 of 14 divisors. Related but distinct literature: groups with few element orders, Thompson-type problems — none ratio-to-divisor-count normalized.

### orders_ratio 6. `orders_ratio(G) > 7/8` implies `abelian`

- strongest hypothesis: `p_group`; variants: p_group, nilpotent
- witnesses in window: 70 groups; extremal (boundary, failing the conclusion): SmallGroup(128,160), SmallGroup(128,161), SmallGroup(128,162)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### orders_ratio 7. `orders_ratio(G) > 7/8` implies `cyclic`

- strongest hypothesis: `p_group`; variants: p_group, nilpotent
- witnesses in window: 70 groups; extremal (boundary, failing the conclusion): SmallGroup(128,159), SmallGroup(128,160), SmallGroup(128,161)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### orders_ratio 8. `orders_ratio(G) > 7/8` implies `nil_class_le2`

- strongest hypothesis: `p_group`; variants: p_group, nilpotent
- witnesses in window: 70 groups; extremal (boundary, failing the conclusion): SmallGroup(128,161), SmallGroup(128,162), SmallGroup(128,163)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### orders_ratio 9. `orders_ratio(G) > 5/6` implies `abelian`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 214 groups; extremal (boundary, failing the conclusion): SmallGroup(12,1), SmallGroup(20,1), SmallGroup(28,1)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### orders_ratio 10. `orders_ratio(G) > 5/6` implies `cyclic`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 214 groups; extremal (boundary, failing the conclusion): SmallGroup(12,1), SmallGroup(20,1), SmallGroup(28,1)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### orders_ratio 11. `orders_ratio(G) > 5/6` implies `nil_class_le2`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 214 groups; extremal (boundary, failing the conclusion): SmallGroup(12,1), SmallGroup(20,1), SmallGroup(28,1)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### orders_ratio 12. `orders_ratio(G) > 5/6` implies `nilpotent`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 214 groups; extremal (boundary, failing the conclusion): SmallGroup(12,1), SmallGroup(20,1), SmallGroup(28,1)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### orders_ratio 13. `orders_ratio(G) > 3/4` implies `abelian`

- strongest hypothesis: `squarefree`; variants: squarefree
- witnesses in window: 157 groups; extremal (boundary, failing the conclusion): SmallGroup(6,1), SmallGroup(10,1), SmallGroup(14,1)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### orders_ratio 14. `orders_ratio(G) > 3/4` implies `cyclic`

- strongest hypothesis: `squarefree`; variants: squarefree
- witnesses in window: 157 groups; extremal (boundary, failing the conclusion): SmallGroup(6,1), SmallGroup(10,1), SmallGroup(14,1)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### orders_ratio 15. `orders_ratio(G) > 3/4` implies `nil_class_le2`

- strongest hypothesis: `squarefree`; variants: squarefree
- witnesses in window: 157 groups; extremal (boundary, failing the conclusion): SmallGroup(6,1), SmallGroup(10,1), SmallGroup(14,1)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### orders_ratio 16. `orders_ratio(G) > 3/4` implies `nilpotent`

- strongest hypothesis: `squarefree`; variants: squarefree
- witnesses in window: 157 groups; extremal (boundary, failing the conclusion): SmallGroup(6,1), SmallGroup(10,1), SmallGroup(14,1)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### orders_ratio 17. `orders_ratio(G) > 5/7` implies `metabelian`

- strongest hypothesis: `none`; variants: none, even_order, smallest_prime_2, solvable
- witnesses in window: 795 groups; extremal (boundary, failing the conclusion): SmallGroup(192,204)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### orders_ratio 18. `orders_ratio(G) > 5/7` implies `supersolvable`

- strongest hypothesis: `none`; variants: none, even_order, smallest_prime_2, solvable
- witnesses in window: 795 groups; extremal (boundary, failing the conclusion): SmallGroup(192,203), SmallGroup(192,204)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### orders_ratio 19. `orders_ratio(G) > 3/5` implies `metabelian`

- strongest hypothesis: `supersolvable`; variants: supersolvable
- witnesses in window: 1681 groups; extremal (boundary, failing the conclusion): SmallGroup(162,12), SmallGroup(162,14), SmallGroup(162,44)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### orders_ratio 20. `orders_ratio(G) > 5/9` implies `d_le2`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 599 groups; extremal (boundary, failing the conclusion): SmallGroup(36,7), SmallGroup(100,7), SmallGroup(180,16)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### orders_ratio 21. `orders_ratio(G) > 5/9` implies `supersolvable`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 599 groups; extremal (boundary, failing the conclusion): SmallGroup(36,3), SmallGroup(180,8), SmallGroup(225,3)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### orders_ratio 22. `orders_ratio(G) > 1/3` implies `solvable`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 734 groups; extremal (boundary, failing the conclusion): SmallGroup(60,5), SmallGroup(180,19)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

## nsub_ratio — normality degree |N(G)|/|L(G)| (normal subgroups over all subgroups) (14 families)

*Invariant-level literature note.* nsub_ratio is exactly Tarnauceanu's normality degree ndeg(G) = |N(G)|/|L(G)| (arXiv:1312.1427). Located: ndeg = 1 iff Dedekind; every real in [0,1] is a limit of normality degrees — which constrains what sharpness can mean — but no threshold-classification theorem was located for any constant below. Searched: exact constants 3/76, 13/16, 7/64, 10/27, 2/59 — nothing.

### nsub_ratio 1. `nsub_ratio(G) > 13/16` implies `nil_class_le2`

- strongest hypothesis: `none`; variants: none, even_order, smallest_prime_2, solvable, supersolvable
- witnesses in window: 598 groups; extremal (boundary, failing the conclusion): SmallGroup(192,1)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### nsub_ratio 2. `nsub_ratio(G) > 13/16` implies `nilpotent`

- strongest hypothesis: `none`; variants: none, even_order, smallest_prime_2, solvable, supersolvable
- witnesses in window: 598 groups; extremal (boundary, failing the conclusion): SmallGroup(192,1)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### nsub_ratio 3. `nsub_ratio(G) > 13/16` implies `normal_sylow_min`

- strongest hypothesis: `even_order`; variants: even_order, smallest_prime_2
- witnesses in window: 432 groups; extremal (boundary, failing the conclusion): SmallGroup(192,1)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### nsub_ratio 4. `nsub_ratio(G) > 2/3` implies `nil_class_le2`

- strongest hypothesis: `p_group`; variants: p_group, nilpotent
- witnesses in window: 233 groups; extremal (boundary, failing the conclusion): SmallGroup(32,15)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### nsub_ratio 5. `nsub_ratio(G) > 5/8` implies `abelian`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 283 groups; extremal (boundary, failing the conclusion): SmallGroup(12,1), SmallGroup(60,1), SmallGroup(84,3)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### nsub_ratio 6. `nsub_ratio(G) > 5/8` implies `nil_class_le2`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 283 groups; extremal (boundary, failing the conclusion): SmallGroup(12,1), SmallGroup(60,1), SmallGroup(84,3)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### nsub_ratio 7. `nsub_ratio(G) > 5/8` implies `nilpotent`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 283 groups; extremal (boundary, failing the conclusion): SmallGroup(12,1), SmallGroup(60,1), SmallGroup(84,3)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### nsub_ratio 8. `nsub_ratio(G) > 13/34` implies `d_le2`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 338 groups; extremal (boundary, failing the conclusion): SmallGroup(36,7), SmallGroup(180,16), SmallGroup(252,23)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### nsub_ratio 9. `nsub_ratio(G) > 10/27` implies `metabelian`

- strongest hypothesis: `none`; variants: none, even_order, smallest_prime_2, solvable
- witnesses in window: 1646 groups; extremal (boundary, failing the conclusion): SmallGroup(216,3)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### nsub_ratio 10. `nsub_ratio(G) > 10/27` implies `supersolvable`

- strongest hypothesis: `none`; variants: none, even_order, smallest_prime_2, solvable
- witnesses in window: 1646 groups; extremal (boundary, failing the conclusion): SmallGroup(216,3)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### nsub_ratio 11. `nsub_ratio(G) > 1/3` implies `supersolvable`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 356 groups; extremal (boundary, failing the conclusion): SmallGroup(36,3), SmallGroup(180,8), SmallGroup(252,10)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### nsub_ratio 12. `nsub_ratio(G) > 7/64` implies `metabelian`

- strongest hypothesis: `p_group`; variants: p_group, nilpotent
- witnesses in window: 2669 groups; extremal (boundary, failing the conclusion): SmallGroup(128,937)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### nsub_ratio 13. `nsub_ratio(G) > 3/76` implies `solvable`

- strongest hypothesis: `none`; variants: none, even_order, smallest_prime_2
- witnesses in window: 6891 groups; extremal (boundary, failing the conclusion): SmallGroup(120,5)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### nsub_ratio 14. `nsub_ratio(G) > 2/59` implies `solvable`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 719 groups; extremal (boundary, failing the conclusion): SmallGroup(60,5)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

## inv_ratio — involution density inv_ratio = |{x: x^2=1, x!=1}|/(n-1) (8 families)

### inv_ratio 1. `inv_ratio(G) > 19/35` implies `d_le2`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 7 groups; extremal (boundary, failing the conclusion): SmallGroup(36,13)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### inv_ratio 2. `inv_ratio(G) > 79/191` implies `metabelian`

- strongest hypothesis: `none`; variants: none, even_order, smallest_prime_2, solvable
- witnesses in window: 338 groups; extremal (boundary, failing the conclusion): SmallGroup(192,1537)
- threshold stable under train+extended recompute: True
- literature search: Mid-range involution density. Wall 1970 / Edmonds-Norwood cover only the > 1/2 regime of the identity-inclusive proportion. Nothing located for structural conclusions below that regime. Extremal order 192.

### inv_ratio 3. `inv_ratio(G) > 79/191` implies `supersolvable`

- strongest hypothesis: `none`; variants: none, even_order, smallest_prime_2, solvable
- witnesses in window: 338 groups; extremal (boundary, failing the conclusion): SmallGroup(192,1537)
- threshold stable under train+extended recompute: True
- literature search: same constant as the `metabelian` entry above — Mid-range involution density. Wall 1970 / Edmonds-Norwood cover only the > 1/2 regime of the identity-inclusive proportion. Nothing located for structural conclusions below that regime. Extremal order 192.

### inv_ratio 4. `inv_ratio(G) > 43/127` implies `metabelian`

- strongest hypothesis: `p_group`; variants: p_group, nilpotent, supersolvable
- witnesses in window: 250 groups; extremal (boundary, failing the conclusion): SmallGroup(128,928)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### inv_ratio 5. `inv_ratio(G) > 3/11` implies `supersolvable`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 124 groups; extremal (boundary, failing the conclusion): SmallGroup(12,3)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### inv_ratio 6. `inv_ratio(G) > 63/239` implies `solvable`

- strongest hypothesis: `none`; variants: none, even_order, smallest_prime_2
- witnesses in window: 1197 groups; extremal (boundary, failing the conclusion): SmallGroup(240,190)
- threshold stable under train+extended recompute: True
- literature search: Low-density solvability threshold. Nothing located; note the density is close to what large simple groups can have, so the cubefree/even restrictions matter.

### inv_ratio 7. `inv_ratio(G) > 15/59` implies `metabelian`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 129 groups; extremal (boundary, failing the conclusion): SmallGroup(60,5)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### inv_ratio 8. `inv_ratio(G) > 15/59` implies `solvable`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 129 groups; extremal (boundary, failing the conclusion): SmallGroup(60,5)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

## z_ratio — central index reciprocal z_ratio = |Z(G)|/|G|  (so > c means [G:Z] < 1/c) (6 families)

*Invariant-level literature note.* Central-index thresholds. The elementary small-index arguments cover the rows down to 1/9-ish; below that the capable-groups literature (which groups can be central quotients) is relevant but no threshold classification was located.

### z_ratio 1. `z_ratio(G) > 1/12` implies `metabelian`

- strongest hypothesis: `none`; variants: none, even_order, smallest_prime_2, solvable
- witnesses in window: 1449 groups; extremal (boundary, failing the conclusion): SmallGroup(24,3), SmallGroup(48,32), SmallGroup(48,33)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### z_ratio 2. `z_ratio(G) > 1/12` implies `supersolvable`

- strongest hypothesis: `none`; variants: none, even_order, smallest_prime_2, solvable, cubefree
- witnesses in window: 1449 groups; extremal (boundary, failing the conclusion): SmallGroup(12,3), SmallGroup(24,3), SmallGroup(24,13)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### z_ratio 3. `z_ratio(G) > 1/18` implies `d_le2`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 385 groups; extremal (boundary, failing the conclusion): SmallGroup(18,4), SmallGroup(36,7), SmallGroup(36,13)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### z_ratio 4. `z_ratio(G) > 1/18` implies `metabelian`

- strongest hypothesis: `supersolvable`; variants: supersolvable
- witnesses in window: 2987 groups; extremal (boundary, failing the conclusion): SmallGroup(54,8), SmallGroup(108,11), SmallGroup(108,28)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### z_ratio 5. `z_ratio(G) > 1/64` implies `metabelian`

- strongest hypothesis: `p_group`; variants: p_group, nilpotent
- witnesses in window: 2689 groups; extremal (boundary, failing the conclusion): SmallGroup(128,134), SmallGroup(128,135), SmallGroup(128,136)
- threshold stable under train+extended recompute: True
- literature search: Central-index version of the order-128 boundary: extremals (128,134)-(128,137) are non-metabelian with [G:Z] = 64. Whether central index < 64 forces metabelian in p-groups is a capable-groups-flavored question. Nothing located.

### z_ratio 6. `z_ratio(G) > 1/75` implies `supersolvable`

- strongest hypothesis: `odd_order`; variants: odd_order, smallest_prime_3
- witnesses in window: 252 groups; extremal (boundary, failing the conclusion): SmallGroup(75,2), SmallGroup(225,3), SmallGroup(225,5)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

## ab_ratio — abelianization fraction ab_ratio = |G/G'|/|G| = 1/|G'| (so > c means |G'| < 1/c) (4 families)

*Invariant-level literature note.* Derived-index thresholds. Elementary arguments cover |G'| small; the rows below concern larger derived subgroups where nothing was located.

### ab_ratio 1. `ab_ratio(G) > 1/4` implies `supersolvable`

- strongest hypothesis: `none`; variants: none, even_order, smallest_prime_2, solvable, cubefree
- witnesses in window: 987 groups; extremal (boundary, failing the conclusion): SmallGroup(12,3), SmallGroup(24,13), SmallGroup(36,3)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### ab_ratio 2. `ab_ratio(G) > 1/9` implies `d_le2`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 418 groups; extremal (boundary, failing the conclusion): SmallGroup(18,4), SmallGroup(36,7), SmallGroup(36,13)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### ab_ratio 3. `ab_ratio(G) > 1/25` implies `supersolvable`

- strongest hypothesis: `odd_order`; variants: odd_order, smallest_prime_3
- witnesses in window: 255 groups; extremal (boundary, failing the conclusion): SmallGroup(75,2), SmallGroup(225,3), SmallGroup(225,5)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.

### ab_ratio 4. `ab_ratio(G) > 1/60` implies `metabelian`

- strongest hypothesis: `cubefree`; variants: cubefree
- witnesses in window: 680 groups; extremal (boundary, failing the conclusion): SmallGroup(60,5), SmallGroup(180,19)
- threshold stable under train+extended recompute: True
- literature search: exact-constant and keyword searches run; nothing located. See invariant-level note.
