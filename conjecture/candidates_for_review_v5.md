# Candidates for expert review — v5 (Brief 16e)

*This replaces v4 (kept in git history). No originality claims anywhere. Four
statements survive. Change since v4: entry 2 is sharpened to the 679/2623
residual bound and now carries an external AI-generated proof sketch whose
reduction step remains unverified; the other three entries are unchanged.*

## Method in one paragraph

Eight invariant ratios were computed over the extended small-groups library and
threshold statements surviving all data were extracted, calibrated against
published sharp constants, stress-tested against frozen infinite families, and
checked against the literature by exact-constant search (v3, in history). The
nsub entry has now fallen to a second-generation stress test: **growing the
cyclic factors of the extremal itself**. C3 ⋊ C64 (order 192), the extremal at
exactly 13/16, is the k = 6 member of C3 ⋊ C_{2^k} (inversion action), whose
normality degree is exactly (2k+1)/(2k+4) → 1 — GAP-verified for k = 3…11
against the formula with zero deviation. At k = 7, SmallGroup(384,1) has degree
15/18 = 5/6 > 13/16 and is non-nilpotent: counterexample at order 384. The same
family refutes all 12 unrestricted-ish rows for nilpotent / class ≤ 2 /
normal-Sylow targets; the cubefree rows survive because 2³ ∣ 2^k breaks
cubefreeness — the now-familiar protection pattern. The lesson, now twice
confirmed: *an extremal that can grow internally will eventually outgrow its
own threshold*; conversely, the four entries below all have extremals whose
growth directions are either decreasing or (in one case) not yet understood.

## The surviving entries

### 1. ψ′ > 99/301 ⇒ metabelian

- **statement**: for every finite group G, if ψ(G)/ψ(C_|G|) > 99/301 then G has
  derived length at most 2.
- **extremal** (equality): SL(2,3) — derived length exactly 3 — and its coprime
  cyclic multiples.
- **growth stress (16c, corrected in 16d)**: the complement grows after all —
  C_{3^k} acts on Q8 non-faithfully through its C3 quotient, so Q8 ⋊ C_{3^k}
  exists for every k. GAP-computed (verify_grow16d.csv), all members derived
  length 3 and non-supersolvable — valid potential counterexamples — yet ψ′
  **decreases** away from the extremal: 837/2623 ≈ 0.3191 at k = 2 (order 72),
  7479/23521 ≈ 0.3180 at k = 3, 67257/211603 ≈ 0.3178 at k = 4, converging
  towards 41/129 ≈ 0.3178 — all strictly below 99/301 ≈ 0.3289. The extremal
  is a peak of its own growth family, not a staircase point.
- **data/family suprema**: survives the extended library and all frozen stress
  families (suprema at exactly 99/301, echo-attained — coprime multiplicativity
  makes attainment automatic, not independent evidence).
- **literature** (exact-constant searches, 2026-12-18): nothing direct.
  Pálfy–Simonyi classifies ψ′ ≥ 1/3; 99/301 = 0.3289 sits just below — the
  question lives in the unclassified band (99/301, 1/3).
- **what would settle it**: classify or bound the groups in that band.

### 2. ψ′ ≤ 679/2623 for non-nilpotent odd-order G in the residual case q² ∣ |G|

- **statement (sharpened candidate, 16e)**: let G be non-nilpotent of odd
  order, let q be the smallest prime divisor of |G|, and suppose q² ∣ |G|.
  Then ψ′(G) ≤ 679/2623, with equality at C7 ⋊ C9 and its coprime cyclic
  multiples (C7 ⋊ C9) × C_m, gcd(m, 63) = 1.
- **corollary (the old 85/301 form)**: 679/2623 < 85/301, with difference
  432/18361; hence the sharpened bound implies the previous statement that
  ψ′ > 85/301 forces nilpotence in this residual case.
- **extremal in the residual case**: C7 ⋊ C9 (order 63) at 679/2623 ≈ 0.2589,
  plus coprime echoes. In the extended library the exact equality set consists
  of ten groups, at orders 63, 315, 693, 819, 1071, 1197, 1449, 1575, 1827,
  1953; GAP verified each as the expected coprime cyclic echo.
- **growth stress (16c) — still consistent with the sharper statement**: both
  growth directions exist here, and both **decrease away from the extremal**:
  - complement-grown C7 ⋊ C_{3^j} (j = 2…7, orders 63–15309, all in the q²
    case, all non-nilpotent): supremum **679/2623 ≈ 0.2589 at j = 2 itself**,
    then strictly decreasing — 0.2562, 0.2559, 0.2558, … converging downwards;
  - kernel-grown C_{7^i} ⋊ C3 (i = 2, 3): 0.1628, 0.1457 — and these leave the
    q² case anyway (3 divides exactly once);
  - both-grown: lower still (≤ 0.1354).
  So C7 ⋊ C9 is a genuine peak of its own growth families, not a point on a
  climbing staircase — the exact opposite of the nsub extremal.
- **proof sketch (candidate, not a proof)**: for q ≥ 5, HLM Theorem B gives
  ψ′ ≤ f(q) ≤ f(5) = 121/521 < 679/2623. For q = 3, the sketch reduces a
  hypothetical minimal counterexample to G = P ⋊ F, where P is a cyclic normal
  Sylow r-subgroup for the largest prime r; this reduction is the unproved
  step. In the semidirect case, with Z = C_F(P), the exact formula
  ψ(G) = ψ(P)ψ(Z) + |P|ψ(F∖Z) rearranges to ψ′ = (1−u)z + uc. Nontrivial
  action gives u ≤ 7/43, while 9 ∣ |F| gives z ≤ 7/61, and c ≤ 1, yielding
  679/2623; trivial actions are handled by coprime multiplicativity and
  minimality.

  *AI-generated sketch from an external model; core computation checked by the reviewer and by T1–T3; reduction step unverified (see T4). Candidate, pending expert review.*
- **T1–T4 verification (16e)**: T1 checked the exact semidirect formula in
  18,254 eligible groups with 0 mismatches; T2 checked 578 restricted cases
  with no violation of u ≤ 7/43, z ≤ 7/61, c ≤ 1, or the rearrangement
  (maxima u = 7/43, z = 7/61, ψ′ = 679/2623).
  T3 checked 689 odd-order non-nilpotent q²-case groups with no violation of
  679/2623; all 10 equality groups had the expected echo form, and the q ≥ 5
  maxima were below HLM's f(q).
  T4 scanned 665 q = 3 groups: all 14 groups above 121/521 had a cyclic normal
  Sylow r-subgroup, minimum cyclic index 3 < 2r, and r ∤ 3; the largest
  below-cutoff group failing the cyclic-and-normal Sylow condition was
  SmallGroup(441,5) at ψ′ = 18613/128161.
- **literature**: HLM Theorem A (arXiv:1905.12291) covers the exactly-once
  case. HLM's f(q) theorem (Theorem 9 in 1905.12291; "The second maximal groups...",
  arXiv:1901.09662, JPAA 225 (2021)) gives the non-cyclic
  bound f(q) = [(q²−1)q+1](q+1)/(q⁵+1) used for q ≥ 5. Nothing located for
  the q² case itself (searches 2026-12-18).

### 3. cp > 5/32 ⇒ metabelian, for p-groups

- **statement**: a finite p-group with commuting probability above 5/32 has
  derived length at most 2.
- **extremals** (equality, order 128): (C4 × C4) ⋊ D8 and four neighbours —
  2-groups of derived length 3 at exactly 5/32.
- **growth stress (16c)**: no cyclic-factor growth direction exists at this
  generator's generality — the kernel C4 × C4 is not cyclic (growing one C4
  factor requires extending the D8 action, no canonical choice) and the
  complement D8 is not cyclic. Whether the extremal is rigid or grows is
  genuinely unknown — this is the one entry where the growth question is
  itself open, and it cuts both ways: if (C4 × C4) ⋊ D8 grows like C3 ⋊ C64
  did, the entry is false; if the action obstructs all growth, the rigidity is
  structural evidence. Flagged as the priority stress target.
- **data/families**: survives everything in the frozen stress test; product
  families sit exactly at the threshold (cp is exactly invariant under abelian
  factors — echoes carry no information).
- **literature**: Rusin classifies cp > 11/32 — far above. Jezernik–Moravec's
  bound at p = 2 is 1/4, wrong direction. Nothing located bounding derived
  length from cp in this range.
- **what would settle it**: the cp ceiling of derived-length-3 2-groups, or a
  growth family through the order-128 extremals.

### 4. inv_ratio > 3/11 ⇒ supersolvable, cubefree order

- **statement**: for G of cubefree order, if inv/(|G|−1) exceeds 3/11 then G is
  supersolvable.
- **extremal** (equality): A4 — the unique boundary group in the data.
- **growth stress (16c, corrected in 16d)**: the complement grows after all —
  C_{3^k} acts on V4 through its C3 quotient, so V4 ⋊ C_{3^k} exists for every
  k. These members are all **non-supersolvable** — valid potential
  counterexamples — but the involution count never grows (the three involutions
  live in V4; everything outside has order divisible by 3), so inv_ratio
  strictly decreases: 3/35 ≈ 0.0857 at k = 2 (order 36), 3/107 at k = 3,
  3/323 at k = 4 — all far below 3/11 ≈ 0.2727. A4 is a peak of its growth
  family.
- **literature**: nothing direct. Adjacent: Edmonds–Norwood at the high end;
  the cubefree structure theorem gives the skeleton; o(G) < 31/12 has A4 as
  the same kind of boundary (arXiv:2201.04760).
- **warning**: the unrestricted inv rows are all false-by-artifact (×C2^k
  scaling, Brief 15); cubefreeness is exactly what blocks the artifact.
- **what would settle it**: involution counting in the cubefree semidirect
  families.

## Appendix A — resolved so far (references, not claims)

- **cp > 5/21 ⇒ class ≤ 2, odd order** — known: Das–Nath 2011, Thm 4.3
  (arXiv:1103.6138).
- **orders_ratio > 3/4 ⇒ cyclic, squarefree** — elementary proof,
  `proofs_16b.md` Proof 2.
- **z_ratio > 1/12 ⇒ metabelian** — elementary proof, `proofs_16b.md` Proof 1.
- **ψ′ > 85/301 ⇒ nilpotent, smallest-prime-exactly-once** — known: HLM Thm A,
  arXiv:1905.12291. The companion HLM f(q) non-cyclic bound (arXiv:1901.09662,
  JPAA 225 (2021)) is background input to the entry-2 sketch, not a
  resolution of the q = 3 residual case.
- **nsub_ratio > 13/16 ⇒ nilpotent (and 11 sibling rows)** — **refuted**:
  C3 ⋊ C_{2^k} inversion family, witness SmallGroup(384,1) at ratio 5/6,
  GAP-verified (`verify_nsub16c.csv`); outcomes_v4.json.

## Appendix B — the artifact catalogue, updated

Families of false-but-data-surviving thresholds, with mechanisms — useful to
anyone doing automated conjecturing:

1. unrestricted inv_ratio rows — ×C2^k scaling (Brief 15);
2. unrestricted orders_ratio rows — non-coprime prime-power climbing (Brief 16);
3. **nsub_ratio rows without cubefree-like protection — complement growth of
   the extremal itself: the normality degree of C3 ⋊ C_{2^k} is (2k+1)/(2k+4),
   and every metacyclic extremal of shape (small kernel) ⋊ (large cyclic
   prime-power complement) is a point on a staircase climbing to 1** (16c);
4. conversely, cp / z_ratio / ab_ratio are exactly invariant under abelian
   direct factors, and ψ′ is coprime-multiplicative — for those invariants the
   product families are information-free by construction, and only internal
   growth families are probative.
