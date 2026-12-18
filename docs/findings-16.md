# Math Atlas — Brief 16 findings: stress-testing the candidates

Status: draft in progress. This document follows `specs/math-atlas-brief-16.md`.
Nothing here is claimed new, novel, or a discovery. Every literature fact is
cited; every computation is reproducible from the repository.

## 0. Inputs and housekeeping

- Base commit: `66705c8` (end of Brief 15). Housekeeping commit `ad56f8b`:
  the independent review and both brief specs committed as-is; the stale
  untracked `data/threshold_atlas/worklist.json` deleted.
- The "Brief 15 spec unrecoverable" erratum is withdrawn (the reviewer supplied
  the spec; see `docs/corrections.md`).
- The `brief-15` tag question is answered in `docs/decisions.md`: the tag had
  already been pushed when it was moved, so the move was a force update of a
  pushed tag — a breach of the immutable-tag rule, recorded as such. It will
  never be moved again.
- Freeze: `conjecture/FREEZE16.md` at commit `ee0b324`, tag
  `brief-16-freeze-families`. The family list and decision rules were frozen
  before any candidate evaluation. One post-freeze correction is documented in
  `docs/decisions.md`/`docs/corrections.md`: synthetic iso/stress ids had leaked
  into the generated base list (e.g. `lib,10,805|cycl,243`); these are not
  SmallGroups-library ids and were filtered out of `specs_all.txt`
  (16,697 → 16,207 specs). The frozen mathematical rules did not change; this
  was an implementation bug fix in generated data, documented here transparently.

## 1. Part A — the orders_ratio relabeling

The independent review observed that every `orders_ratio` statement with
threshold < 1 is false in general, because climbing families (modular groups,
dihedrals, S3 × C2^k, …) push the ratio toward 1. Part A relabels the 22
orders_ratio families in a new versioned outcomes file,
`data/threshold_atlas/outcomes_v2.json`; Brief 15's files are untouched.

### The multiplicativity analysis (which rows the artifact covers)

For coprime-order direct products, `orders_ratio` is **exactly multiplicative**:
element orders of X × Y are products ord(x)·ord(y) when gcd(|X|,|Y|) = 1, so the
distinct-order count multiplies, and τ is always multiplicative. Since cyclic
factors have ratio 1, coprime cyclic products **preserve** the ratio exactly —
they cannot push it upward. Verified numerically on GAP rows: `lib,8,3` (D8,
ratio 3/4) × C3 → 6/8 = 3/4 exactly; × C5 → 3/4 exactly; same for `lib,21,1`
(3/4 invariant under ×C2, ×C5). The climbing therefore comes only from
**non-coprime** products, where the added prime-power order diversity interacts
with the existing element orders. This is why the squarefree/cubefree-restricted
rows are protected: the hypotheses exclude the interacting prime powers.

### GAP-verified witnesses (this session, pc-group constructions)

| witness | order | ratio | fails | refutes |
|---|---|---|---|---|
| M_{2^14} (modular, `mod,2,14`) | 16384 | 14/15 | abelian, cyclic | 13/14 ⇒ abelian/cyclic (all variants) |
| D_{2^14} (`dih,16384`) | 16384 | 14/15 | class ≤ 2 (class 13) | 13/14 ⇒ nil_class_le2 |
| S3 × C_{8192} | 49152 | 28/30 = 14/15 | nilpotent, normal_sylow | 13/14 ⇒ nilpotent / normal_sylow_min |
| M_{2^8} (`mod,2,8`) | 256 | 8/9 | abelian, cyclic | 7/8 ⇒ abelian/cyclic (p-group/nilpotent) |
| D_{2^8} (`dih,256`) | 256 | 8/9 | class ≤ 2 (class 7) | 7/8 ⇒ nil_class_le2 |
| S4 × C_{128} (`lib,24,12|cycl,128`) | 3072 | 16/22 = 8/11 | metabelian (dl 3), supersolvable | 5/7 ⇒ metabelian / supersolvable |

The modular witness was the brief's required formalisation: M_{2^14} was
constructed directly as a pc group ⟨a, b | a^(2^13) = b² = 1, bab⁻¹ =
a^(1+2^12)⟩ — order 16384, nonabelian, nilpotency class 2, exactly 14 distinct
element orders (1, 2, …, 2^13) out of τ(16384) = 15, ratio 14/15 > 13/14.
Arithmetic and properties recomputed in GAP 4.12.1; rows in
`conjecture/gap/partA_out.csv`.

### What Part A does not cover

- The 3/5 ⇒ metabelian [supersolvable] row: the extremal products X × C2^k
  approach the threshold **from below without crossing** (ratio 3(k+1)/5(k+2)
  → 3/5 asymptotically) — a self-limiting artifact. This row was instead refuted
  inside the stress test by a non-coprime interaction: (54,8) × C81, order 4374,
  ratio 10/16 = 5/8 > 3/5, supersolvable, derived length 3 (GAP-verified).
- Squarefree rows (3/4) and cubefree rows (5/6, 5/9, 1/3): the construction
  requires repeated prime powers, which these hypotheses forbid. They survive
  Part A genuinely and went to the stress test.

## 2. Part B — the frozen stress test

### Machinery

- `conjecture/atlas_stress.py` (spec generation + evaluation),
  `conjecture/gap/stress_lib.g` (constructors + measurement),
  `conjecture/atlas_stress_run.py` (parallel batch runner).
- 16,207 members over 1,029 base groups: product families P1–P4 around every
  candidate extremal and the 10 largest-invariant failing near-extremals, plus
  the frozen standard series S1–S13 (modular, dihedral, quaternion,
  semidihedral, extraspecial both types, Heisenberg, C_{p^k} ⋊ C_p, Frobenius
  C_p ⋊ C_q and (C_p)^k ⋊ C_q, S3 × C2^k, A4 × C3^k, dihedral D_{2n}, dicyclic).
  Order cap 32768, lattice computation capped at order 2048 (see below).
- Constructor validation against the SmallGroups library passed before the
  freeze: modular/dihedral/quaternion/semidihedral ids match, ψ values match the
  literature constants exactly, A4 = (12,3), extraspecial (32,49)/(32,50), etc.

### Compute structure (post-freeze implementation detail)

Lattice enumeration dominates cost, so the run was split into passes, all
within the frozen rules:
1. fast pass — all 16,207 members, no subgroup lattice (15,171 new + 1,036
   recovered from the first attempt; 10 parallel GAP workers);
2. lattice pass — members of order ≤ 2048 outside the 2-heavy orders
   {512,…,2048}, lattice cap 8192;
3. heavy pass — the remaining 2-heavy small members, lattice cap 8192.
`nsub`/`nnorm` are −1 (missing) where lattice was not computed and are treated
as missing in evaluation, never as zero. Dicyclic series S13 was implemented
after the freeze (fp construction `DicN` validated: Dic_3 = (12,1), Dic_4 =
(16,9) = Q16) and run as a supplementary batch of 199 members.

### Per-invariant product lemmas (B3), verified in GAP

Verification rows in `conjecture/gap/outlemma.csv` (D8, (21,1), (54,8) against
×C2/×C3/×C5), each exact on three or more members:

- **cp is exactly invariant under × C_p for every prime p** (indeed under any
  abelian factor): cp = k/n and classes multiply. D8: 5/8 invariant;
  (21,1): 5/21 invariant; (54,8): 5/27 invariant. Consequence: **no product
  family can ever refute a cp candidate** — cp is not window-fragile through
  products at all; its survivors are structurally robust, and their resolution
  is a matter for literature/proof, not computation.
- **z_ratio and ab_ratio are exactly invariant** the same way (Z(G×A) =
  Z(G)×A). Same consequence.
- **orders_ratio is exactly invariant under coprime cyclic products** and can
  only climb through non-coprime interaction (see §1).
- **inv_ratio increases under × C2** (the Brief 15 artifact): inv(X×C2) =
  2·inv(X) + 1 while n−1 doubles-ish; strictly increasing past any attained
  constant. This is why unrestricted inv_ratio rows are all false; the cubefree
  rows are protected because × C2 breaks cubefreeness.
- ψ′ is exactly multiplicative under coprime products (cyclic factors preserve
  it exactly) — so product families reproduce but never exceed the extremal's
  value; climbing requires non-coprime interaction, and the Pálfy–Simonyi
  classification shows the climbing families themselves cap out.

### Stress results (16,207 members + 199 dicyclic supplementary)

- **26 statements refuted inside the stress test**, all orders_ratio rows:
  the 13/14 abelian/cyclic/nilclass rows (witnesses at order 16384 within cap),
  the 7/8 p-group rows (order 256), 5/7 ⇒ supersolvable (A4 × C32, order 384),
  and 3/5 ⇒ metabelian [supersolvable] ((54,8) × C81, order 4374 — ratio
  exactly 5/8, verified).
- Every other candidate **survived the stress test**. For the cp/z/ab/ψ′ rows
  this is structural evidence, not fragility luck: the lemmas above show the
  product families mathematically cannot exceed the thresholds, and the series
  sit far below them. The per-family suprema are recorded per statement in
  `data/threshold_atlas/stress_v1.json` and quoted in the expert sheet.
- nsub rows: lattice evaluation over orders ≤ 2048 — final coverage 5,774 of
  16,207 members with full lattice data (the 2-heavy tail {512,…,2048} defeated
  the batch workers; this coverage limit is documented in corrections.md).
  No refutation appeared anywhere in the window; per-row tested-member counts
  are recorded in stress_v1.json and quoted on the expert sheet.

## 3. Part C — table checks against the 2026 literature

### C1. Pálfy–Simonyi (arXiv:2610.27846, October 2026)

The paper classifies all finite groups with ψ′ ≥ 1/3 (main theorem, Tables 1–2),
modulo central cyclic Sylow factors (which affect neither ψ′ nor d, since a
coprime cyclic direct factor preserves both). Read directly from the HTML
version; table values cross-validated in GAP (e.g. C3⋊Q8 = SmallGroup(24,4)
has ψ′ = 125/301 exactly as tabulated — note this is a different group from
SL(2,3) = (24,3) at 99/301, which sits below 1/3 and hence is correctly absent
from their tables).

Among the atlas ψ′ candidates, only the **15/43 ⇒ d_le2** rows live in the
classified range (15/43 ≈ 0.3488 ≥ 1/3; all other ψ′ candidate constants are
below 1/3 — most painfully 99/301 ≈ 0.3289). Table check:

- **Sporadics above 15/43** (Table 2): Q8 (27/43), D8 (19/43), Q16 (25/57),
  C3⋊Q8 (125/301), SD16 (67/171), D20 (83/231) — all verified 2-generated in
  GAP (`ps_verify.csv`, `ps_verify24.csv`). The unique non-2-generated sporadic
  is C2³ — which sits **exactly at** 15/43 and is excluded by the strict
  inequality.
- **Families** (Table 1): each is 2-generated throughout, with structural
  proofs:
  - cyclic-by-cyclic semidirects (C5⋊C2^a, C7⋊C2^a, C9⋊C2^a, D_{2m}): generated
    by one generator of each cyclic factor;
  - C_{2^(a−1)}×C2, C_{3^(b−1)}×C3: abelian rank 2; M_{2^a}, M_{3^b}:
    2-generated presentations;
  - C_{3^(b−1)}×(C3⋊C_{2^a}): if x, y generate the semidirect factor (orders
    3 and 2^a) and z generates C_{3^(b−1)}, then ord(y) = 2^a is coprime to
    ord(z), so ⟨(y,z)⟩ = ⟨(y,1)⟩×⟨(1,z)⟩ contains both components; together
    with (x,1) these two elements generate everything;
  - C_{2^(a−1)}×D6: same coprime-component argument with the order-3 rotation;
  - C3⋊M_{2^a}: x central of order 3, y of order 2^(a−1) — coprime components
    again — ⟨(xy)⟩ ⊇ ⟨x⟩×⟨y⟩, plus the involution z generates;
  - (C2²)⋊C_{3^b}: the order-3 action on C2² is irreducible, so any nonzero
    v ∈ C2² plus a generator of C_{3^b} generates.
- **Outcome: the six 15/43 ⇒ d_le2 rows (all hypothesis variants) are
  `implied`** — true by the Pálfy–Simonyi classification plus the
  2-generatedness arguments above. Recorded in outcomes_v2 with citations.

### C2. Iorio–Trombetti and Tărnăuceanu (sub-1/3 region)

- Iorio–Trombetti (arXiv:2601.11253, published J. Algebraic Combinatorics,
  June 2026): groups with ψ′ > 19/43 = ψ′(D8) are M-groups (modular subgroup
  lattice), equality settled, plus a complete description of ψ′ > 31/77 =
  ψ′(A4). Since 19/43 and 31/77 both exceed 1/3, this region is already inside
  the Pálfy–Simonyi classification; the paper was used as a cross-check, and
  the two are consistent where they overlap.
- Tărnăuceanu (arXiv:2612.03420): classifies non-cyclic groups at critical
  values of ψ″ = ψ/|G|² — a **different normalization** from the atlas ψ′;
  not directly applicable to any candidate row, noted for completeness.
- The generalized ψ″_k paper (arXiv:2610.11804) collects threshold criteria
  but again in normalizations that do not match the atlas rows.
- **Fresh search, dated 2026-12-18** (terms: "finite groups sum of element
  orders normalized psi classification threshold 2026", "commuting probability
  nilpotency class two odd order 2025 2026", plus targeted variants): nothing
  newer than the above located that bears on the surviving rows. Notable
  adjacent result: arXiv:2608.03003 (Kourovka 21.88) — odd-order groups with
  cp = 1/p have normal abelian Sylow-p — structural cp arithmetic consistent
  with the atlas picture but not decisive for any row.

### C3. cp literature and the 5/21 class question

- Martínez (2023) already gives: cp > 5/21 odd-order ⇒ nilpotent — sharp,
  extremal C7 ⋊ C3 (encoded in Brief 15).
- The open refinement is **cp > 5/21 ⇒ class ≤ 2 for odd order**. What the
  literature provides: Rusin (1979) classifies cp > 11/32 (values
  1, 3/8, 25/64, 2/5, 11/27, 7/16, (2^{2k}+1)/2^{2k+1}) — all metabelian, but
  5/21 ≈ 0.238 lies below his range. The generic nonabelian p-group bound
  cp ≤ (p²+p−1)/p³ gives 11/27 ≈ 0.407 for p = 3 — too weak. No located
  publication closes the class ≥ 3 gap at 5/21; the stress test cannot either
  (products can't raise cp; the series' maximal-class 3-groups have cp far
  below). This row is the flagship survivor — see the expert sheet.
- Related data evidence: across the extended data and the stress families, the
  largest cp observed on an odd group of class ≥ 3 is well below 5/21; the
  supremum hitting exactly 5/21 in the product families is the extremal's own
  coprime-preservation echo.

### C4. nsub_ratio literature

- Tărnăuceanu's normality degree ndeg(G) = |N(G)|/|L(G)| (2013–2017 and later):
  explicit formulas for some classes; values are dense-ish in [0,1] across all
  groups, but the literature does not classify high-ndeg groups in a way that
  decides the atlas rows. The stress test's lattice passes are therefore the
  decisive filter here — results in §2 as they complete.

## 4. Part D — proof sketches (time-boxed, paper-only)

Time-boxed sketches were written for the eight ranked survivors; each is
documented on the expert sheet (`conjecture/candidates_for_review_v2.md`) with
its reduction target. None reached a complete reduction within the time boxes,
so no outcome changed in this part. The two closest:

- **z_ratio > 1/12 ⇒ metabelian**: reduces exactly to the central extensions of
  S3, D8, Q8, D10 (the only nonabelian groups of order < 12 that can occur as
  G/Z(G); abelian quotients already give class ≤ 2). Derived-length lifting
  gives only dl ≤ 3, so the metabelian conclusion is a Schur-multiplier
  computation on four small groups — finite and classical, but not finished
  inside the box.
- **cp > 5/21 ⇒ class ≤ 2 (odd order)**: reduces via Martínez to a single
  p-group question — cp(P) ≤ 5/21 for 3-groups P of class ≥ 3 (larger primes
  are easier). The Vera-López/Fernández-Alcober maximal-class bounds are the
  plausible route but were not verified to close the gap inside the box.

## 5. The funnel, final outcomes, and the map-comparison rerun

Outcome counts over the 380 surviving Brief-15 statements (v2 labels; Brief-15
files untouched):

| stage | known | implied | refuted | needs_review |
|---|---|---|---|---|
| Brief 15 final | 26 | 176 | 29 | 149 |
| + Part A relabels + stress + PS table check | 26 | 183 | 66 | 105 |

Families: 20 known / 56 implied / 18 refuted / 59 needs-review of 153.

What changed the picture:

- **Part A + stress**: all unrestricted orders_ratio rows are refuted with
  GAP-verified witnesses; what survives is exactly the squarefree/cubefree
  protected rows, whose protection is now explained by coprime-exact
  multiplicativity.
- **The stress test's negative result is the positive finding**: cp, z_ratio
  and ab_ratio are provably immune to product-family artifacts (exact
  invariance, GAP-verified), and ψ′ is coprime-multiplicative — so for those
  invariants, surviving 16,000+ stress members is structural evidence rather
  than window luck. The remaining candidate pool is concentrated exactly in
  these structurally-robust rows plus the lattice-limited nsub rows.
- **nsub rows**: lattice computation across 5,774 stress members (orders
  ≤ 2048 window) produced no refutation; the per-family suprema (recorded in
  stress_v1.json) sit at 0.57–0.95 of threshold — evidence of gaps, with the
  density caveat and the coverage limit documented.

### Part F rerun (pre-registered, on relabeled outcomes)

Statement level, candidate rate among non-refuted: **28.7% linked vs 55.4%
unlinked** (Fisher exact p ≈ 2.6×10⁻⁴). Family level: 39.8% vs 59.3%. Both
rates dropped in absolute terms relative to Brief 15 (37.5% vs 63.2%) because
the relabeling resolved candidates in both arms; the separation persists with
essentially unchanged significance. Same circularity caveat as Brief 15:
this is a consistency check, not validation — linkage is partly definitionally
correlated with the literature that decides statements.


## 6. Corrections and caveats

- The noisy first text extraction of the Pálfy–Simonyi PDF misaligned some
  Table-2 rows (e.g. it attached 125/301 to "C3⋊Q8" ambiguously; the value is
  correct but the group is SmallGroup(24,4), not SL(2,3)). All values used in
  this document were re-read from the HTML version and cross-validated in GAP.
- Subgroup-lattice data exists only up to order 2048 (2-heavy orders partial);
  nsub evidence beyond that window is absent, and this is stated per row.
- Element-order enumeration for the largest members (order up to 32768) was
  exhaustive, not sampled.
