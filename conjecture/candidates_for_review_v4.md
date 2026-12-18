# Candidates for expert review — v4 (Brief 16c)

*This replaces v3 (kept in git history). No originality claims anywhere. Four
statements survive. Change since v3: the normality-degree entry (nsub_ratio >
13/16 ⇒ nilpotent) is refuted — its own extremal grows the counterexample —
and every remaining entry has now been stress-tested against cyclic-factor
growth of its extremal, the failure mode that killed it.*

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

### 2. ψ′ > 85/301 ⇒ nilpotent, odd order, **the residual case q² ∣ |G|**

- **statement (narrowed in 16b)**: G of odd order, q the smallest prime
  divisor, q² ∣ |G|. If ψ′ > 85/301, is G nilpotent? (The exactly-once case is
  known by HLM Theorem A, arXiv:1905.12291 — sharp at exactly 85/301.)
- **extremal in the residual case**: C7 ⋊ C9 (order 63) at 679/2623 ≈ 0.2589,
  plus coprime echoes — well below the threshold 0.2824.
- **growth stress (16c) — the entry's key evidence**: both growth directions
  exist here, and both **decrease away from the extremal**:
  - complement-grown C7 ⋊ C_{3^j} (j = 2…7, orders 63–15309, all in the q²
    case, all non-nilpotent): supremum **679/2623 ≈ 0.2589 at j = 2 itself**,
    then strictly decreasing — 0.2562, 0.2559, 0.2558, … converging downwards;
  - kernel-grown C_{7^i} ⋊ C3 (i = 2, 3): 0.1628, 0.1457 — and these leave the
    q² case anyway (3 divides exactly once);
  - both-grown: lower still (≤ 0.1354).
  So C7 ⋊ C9 is a genuine peak of its own growth families, not a point on a
  climbing staircase — the exact opposite of the nsub extremal.
- **note for the expert**: the data (top-10 list in
  `conjecture/q2_case_top10.json`) and the growth analysis agree: the extremal
  family appears sharp. HLM's Theorem-A methods plausibly extend to q² ∣ |G|;
  expected answer: nilpotent, with room to spare.
- **literature**: nothing located for the q² case (searches 2026-12-18).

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
  arXiv:1905.12291.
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
