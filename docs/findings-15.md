# Brief 15 — findings: a threshold atlas for finite groups

Date: 2026-12-18 (final). Branch `master`. Freeze tags `brief-15-freeze-data` (6984916),
`brief-15-freeze-atlas` (59f0f20); freeze order verified by test.

**Headline.** Across 898 exact-rational threshold statements in 9 invariants × 10
properties × 11 hypotheses, 380 survive falsification on 29,662 computed groups. Of the
153 distinct mathematical facts these represent, 75 are fully accounted for by the
literature (20 exact published constants, 55 implied by published or elementary
arguments), 7 are *refuted* — false in general, surviving only inside the computed
window — and 71 remain candidates with no located literature. The 7 refuted families
are all involution-density statements, killed by one elementary mechanism: the
×C2-scaling artifact of §5, which applies to *every* unrestricted inv_ratio survivor.
The pre-registered map comparison shows statements whose concepts are near each other
in the Brief 14 evidence graph are significantly more often literature-accounted
(candidate rate 37.5% linked vs 63.2% unlinked, Fisher p ≈ 1.9×10⁻⁴), a consistency
result whose circularity caveat is discussed in §6. Nothing here is claimed new; the
candidates are questions, not results.

## 1. Calibration (reported first, per protocol)

| row | expected | computed | status |
|---|---|---|---|
| cp > 5/8 ⇒ abelian (Gustafson) | 5/8 | 5/8 | exact — extremal D8 (8,3), Q8 (8,4) + isoclinic order-16 family |
| cp > 1/2 ⇒ nilpotent | 1/2 | 1/2 | exact — extremal S3 (6,1) |
| cp > 1/3 ⇒ supersolvable (BMNS) | 1/3 | 1/3 | exact — extremal A4 (12,3) |
| cp > 1/12 ⇒ solvable | 1/12 | 1/12 | exact — extremal A5 (60,5) |
| odd order cp > 11/75 ⇒ supersolvable (BMNS) | 11/75 | 11/75 | exact — extremal (75,2) = (C5×C5)⋊C3 |
| psi_ratio > 7/11 ⇒ cyclic (HLM) | 7/11 | 7/11 | exact — extremal C2×C2 (4,2) family |
| inv_ratio > 3/4 ⇒ elementary abelian (Miller/Wall) | 3/4 | 95/127 | different value, explained below |

**Gate: 6/7 exact — PASS (needed 5).**

The one different value is the strongest validation in the table, and the completed
stress data later confirmed the explanation twice over. The published constant 3/4 is a
*supremum never attained*: the Miller/Wall sharpness family D8 × E (E elementary
abelian) approaches it from below as E grows. The atlas invariant counts elements of
order exactly 2 normalized by n−1, while Wall/Edmonds count the identity among
"involutions" normalized by n; within the training window the largest attainable value
is (6·16 − 1)/(128 − 1) = 95/127 at D8 × (C2)⁴ — exactly what the data returned. Two
independent confirmations that this is a window artifact, not a theorem:

1. The isoclinism stress rows include the *next* family member D8 × (C2)⁵ of order 256
   (iso idx 104052: 191 involutions, class 2, d=7, exponent 4 — the family values
   exactly). Its ratio 191/255 exceeds 95/127, and it falsified the survivorship of
   `inv_ratio > 95/127 ⇒ abelian/elementary_abelian` under even-order hypotheses during
   evaluation (§3).
2. The analogous high-density rows for weaker conclusions — `inv_ratio > 127/191 ⇒
   nilpotent/nil_class_le2/normal_sylow_min`, extremal at order 192 — are refuted by a
   *different* explicit family: S3 × (C2)ᵏ has inv_ratio (2^(k+2) − 1)/(6·2ᵏ − 1),
   exactly 127/191 at k = 5 (order 192) and strictly increasing toward 2/3, so
   S3 × (C2)⁶ of order 384 is solvable, supersolvable, non-nilpotent and above the
   threshold (§5). High involution density below the Wall 3/4 regime does not force
   nilpotence; both window artifacts are now documented with explicit families.

Beyond the frozen rows, the atlas independently reproduced every published constant in
the literature families checked:

- **Joseph 1969**: cp ⇒ abelian under smallest-prime p: exactly (p²+p−1)/p³ for
  p = 2 (5/8), 3 (11/27), 5 (29/125) — extremals at order p³.
- **Martínez 2023**: cp ⇒ nilpotent under smallest-prime 3: exactly 5/21, extremal
  C7⋊C3 (21,1) — the paper's own motivating example; under smallest-prime 5: 7/55 at
  C11⋊C5. The atlas re-derived the paper's number-theoretic sharp values from data.
- **Heffernan–MacHale–Ní Shé 2014**: cp > 7/24 ⇒ metabelian — exact, extremal (24,3).
- **Baniasad Azad–Khosravi / HLM**: psi_ratio > 211/1617 ⇒ solvable — exact, extremal A5.
- **Herzog–Longobardi–Maj second-maximal papers**: psi_ratio ⇒ cyclic exactly at
  f(q) = ((q²−1)q+1)(q+1)/(q⁵+1) for smallest prime q: 25/61 (q=3), 121/521 (q=5);
  and 25/61 for all odd orders (their Thm 10) — all exact, equality families matching.
- **Baniasad Azad–Khosravi 2022 Thm 1.1**: psi_ratio > 271/3647 ⇒ supersolvable for odd
  order — exact, extremal the order-75 group.
- **Tărnauceanu 2021**: psi_ratio > 13/21 ⇒ nilpotent — exact, extremal S3 (6,1);
  psi_ratio > 27/43 ⇒ abelian — exact, extremal Q8 (8,4).
- Elementary rows: z_ratio > 1/4 ⇒ abelian (G/Z cyclic argument, sharp at D8/Q8),
  ab_ratio > 1/2 ⇒ abelian (|G′| integrality).

## 2. Data

**The final evaluation ran on the completed existing data** (commit c0d859d). Totals:
training 7,012 + Brief 14 test 8,747 + extended 9,774 + stress 34 + isoclinism
direct-product rows 4,095 = **29,662 groups**, exact rational arithmetic throughout.

Account of the extended set: the frozen sample comprises 2,875 odd-order groups
(exhaustive, orders 257–1999) plus 9,991 heavily-sampled even-order groups, of which
3,092 overlapped already-computed Brief 14 test rows and 9,774 required new computation.
An intermediate analysis snapshot had only 9,760 of those 9,774 rows (14 missing, the
heaviest non-solvable groups at orders 1920–1932, initially dropped because
`MinimalGeneratingSet` errors on non-solvable groups — see §8). The computation later
completed all 9,774 rows, and **the evaluation was rerun on the completed data;
thresholds were not recomputed** — the freeze order is preserved: thresholds frozen at
`brief-15-freeze-atlas` were only *evaluated* against larger data.

Isoclinism stress data: 4,095 unique direct products. The raw directory holds 4,209
rows because `iso_11.csv` (114 rows, first truncated run) overlaps `iso_11_full.csv`
(200 rows, completed recompute after the driver fix); the overlapping rows are
byte-identical in every invariant, so the pipeline's (order, idx) dedupe is exact and
harmless. The 114-row "gap" flagged in interim notes is fully explained — no data loss.

**Sampling-structure note.** Brief 14's test set has zero missing frozen ids but only
6 non-solvable rows in 8,747: at heavy orders the non-solvable groups cluster at high
SmallGroup indices (order 1920's live at index ~240,000 of ~241,000), so the
12-per-order uniform sample rarely drew them. Brief 15's heavy 2%-sampling is what puts
non-solvable groups into the falsification data at all.

Isoclinism-invariance integrity check: cp(G × A) = cp(G) verified exactly on the first
1,175 direct-product rows — zero mismatches.

## 3. The funnel

| stage | count |
|---|---|
| frozen triples (invariant × property × hypothesis) | 898 |
| non-vacuous (some training group satisfies H ∧ P and H ∧ ¬P) | 552 |
| non-duplicate (distinct normalized constants) | 542 |
| survive falsification on all 29,662 rows | **380** |
| falsified | 162 |

Falsification first-counterexample sources: extended 66, Brief 14 test 46, **isoclinism
stress rows 46**, stress 4. The iso rows do real work: nearly a third of falsifications
are first witnessed by direct products outside the library orders, including all the
high-involution-density rows of §1. Every survivor is *stable*: the threshold recomputed
on train+extended equals the frozen training threshold (380/380), so none of the
surviving constants shifted when the data doubled — though stability is necessary, not
sufficient, as §5's refuted families show.

Two invariants were wiped out entirely: `subs_ratio` (all subgroups) and `cyc_ratio`
(cyclic subgroups) — every one of their statements was falsified, predominantly on
extended data. Counting all subgroups is too noisy a statistic for structural thresholds;
what survives is `nsub_ratio` (normal subgroups) — Tărnauceanu's normality degree — and
the element-counting invariants.

## 4. Family-level behavior

The 380 statements consolidate into **153 families** (same invariant, property and
constant across hypotheses — one mathematical fact at its strongest hypothesis).
Family outcomes: 20 known, 55 implied, 75 candidates, 3 refuted.

Per-invariant shape of the surviving atlas:

- **cp** — the calibration invariant: every survivor family at or above the published
  constants is accounted for; candidates live strictly below the literature floor
  (metabelian at 5/32 in p-groups vs Rusin's 11/32 classification boundary, at 5/27
  under supersolvable, 13/150 under cubefree; class-2 at 5/21 odd, 7/55 sp5).
- **psi_ratio** — the richest match: the HLM exact cyclic constants f(q), the
  Tărnauceanu nilpotent/abelian values, the Baniasad Azad–Khosravi supersolvable values
  all appear as atlas rows. Below them, candidates cluster at p-group exact counts
  (2621/13021, 621/13021 — denominators are ψ(C125), extremals at order 125) and at
  15/43 ⇒ d_le2 (extremal C2³ — see §7).
- **z_ratio / ab_ratio** — mostly implied by elementary small-index arguments down to
  surprisingly low constants; candidates start where the arguments exhaust
  (metabelian at 1/64 central index in p-groups, 1/12 universal).
- **orders_ratio** — the poorest literature fit: no located thresholds for the
  spectrum-density invariant at all, so its 22 families are almost entirely candidates,
  including the striking high-end rows at 13/14 (extremal (192,1), a non-nilpotent
  group with exponent = order and 13 of 14 divisors realized).
- **inv_ratio** — the cautionary invariant: every unrestricted survivor is refuted
  by the scaling artifact (§5); the cubefree/squarefree rows are either theorems via
  Edmonds or the only genuine candidates (19/35 ⇒ d_le2, 15/59, 3/11).
- **nsub_ratio** — Tărnauceanu's normality degree ndeg(G) is exactly this invariant,
  and his density theorem (every real in [0,1] is a limit of normality degrees)
  constrains what sharpness can mean; no threshold-classification theorems located for
  any of the 14 candidate constants (3/76, 13/16, 7/64, …).

## 5. The known-results check

Procedure (mechanical, in `conjecture/atlas_known.py`): exact matches against a table
of published sharp constants; then an inference engine — hypothesis weakening
(p-group ⇒ nilpotent ⇒ supersolvable ⇒ solvable; squarefree ⇒ cubefree, supersolvable;
smallest_prime_q ⇒ parity classes), property closure (cyclic ⇒ abelian ⇒ nilpotent,
class ≤ 2 ⇒ metabelian, …) including the conditional collapses squarefree+nilpotent =
cyclic and cubefree+nilpotent = abelian; then derived facts verified this session
against the literature; everything else a candidate.

Outcome over the 380 surviving statements: **26 known, 176 implied, 29 refuted,
149 candidates** (family level: 20 / 55 / 7 / 71).

The derived facts carry citations and proof sketches in the machine-readable ledger.
Notable literature identifications this session:

- **Pálfy–Simonyi (arXiv:2610.27846, Oct 2026)** classify *all* groups with ψ′ ≥ 1/3.
  Two atlas rows are direct consequences: ψ′ > 187/547 ⇒ abelian for odd order (their
  only odd-order families are the 3-groups C3^(b−1)⋊C3 / M(3^b), whose maximum is
  exactly 187/547 at order 27 — the atlas extremal (27,4); every sporadic group in
  their Table 2 is even-order), and ψ′ > 25/57 ⇒ class ≤ 2 for nilpotent groups
  (the p-groups strictly above are abelian, modular, Q8, D8 — all class ≤ 2; Q16 sits
  exactly at 25/57, the atlas extremal (16,9)).
- **Rusin 1979**'s classification of cp > 11/32 implies cp > 7/16 ⇒ class ≤ 2 under
  nilpotent hypotheses (the only non-class-2 family above 7/16 is the non-nilpotent
  S3-isoclinic one at cp = 1/2 exactly).
- **Lescot 1995**'s isoclinism classification gives cp > 1/2 ⇒ class ≤ 2 directly.
- **Edmonds 1990 / Edmonds–Norwood 2009** (j(G) ≤ 2^(a−1)(m+1) for |G| = 2^a m):
  inv_ratio > 3/5 under squarefree forces G = C2, and inv_ratio > 7/11 under cubefree
  forces G ∈ {C2, C2²} — so those rows' tiny witness sets (coverage 1 and 2) are not
  data poverty but theorems; S3 and D12 sit exactly at the two constants.
- **Martínez 2023**: monotonicity of gn in the smallest prime extends the exact 5/21
  constant from sp3 to all odd orders.
- Elementary small-index arguments cover the z_ratio/ab_ratio low rows (order-p
  derived subgroups central in p-groups; S3 complete hence never a derived subgroup;
  Burnside's obstruction of nonabelian order-p³ derived subgroups; Lagrange
  divisibility under sp5; no nonabelian nilpotent group below order 8).

**The refuted families** (7 families, 29 statements) are the session's most important
negative result — and they are all one mechanism. Every unrestricted inv_ratio survivor
(`nilpotent`/`nil_class_le2`/`normal_sylow_min` at 127/191, `metabelian`/`supersolvable`
at 79/191, `metabelian` at 43/127 in p-groups, `solvable` at 63/239) is false in general:

> Let X be the extremal group itself, attaining c exactly while failing the conclusion.
> In X × (C2)ᵏ the involution counts multiply: inv = j(X)·2ᵏ − 1 where j(X) counts
> identity-inclusive involutions, so inv_ratio = (j(X)·2ᵏ − 1)/(|X|·2ᵏ − 1), strictly
> increasing in k toward j(X)/|X| — which always exceeds inv/(n−1) = c whenever X is
> not elementary abelian. The property failure and every unrestricted hypothesis are
> preserved under direct product with C2 (solvable/supersolvable/nilpotent are
> product-closed; quotient-closed properties descend; a p-group with involutions is a
> 2-group). Hence X × C2 already refutes most rows, at orders 256–480 — barely inside
> or outside the computed window. The inv/(n−1) normalization is not multiplicative,
> so **every constant attained by a non-elementary extremal is eventually exceeded by
> its own product family**: no unrestricted inv_ratio threshold below the Wall regime
> can be a theorem, however much finite data it survives.

Concrete witnesses: 127/191-rows — X = (192,1542), X × C2 of order 384 has ratio
255/383 (the S3 × (C2)ᵏ family, ratio exactly 127/191 at k = 5, limit 2/3); 79/191 —
X = (192,1537), order 384, ratio 159/383 vs 0.41361; 43/127 — X = (128,928)
non-metabelian 2-group, order 256, ratio 87/255; 63/239 — X = (240,190) non-solvable,
order 480, the A5 × (C2)ᵏ family, ratio limit 4/15.

The protected hypotheses are genuinely different mathematics: cubefree, squarefree,
odd-order and smallest-prime-3/5 break the construction (the 2-exponent grows), and
under them the surviving inv rows are either proven true via Edmonds' bound (§5 above:
the squarefree/cubefree rows force G ∈ {C2, C2²}) or remain candidates. Lesson
recorded: window-stability of a constant is not evidence of sharpness — and for
non-multiplicative statistics the artifact is systematic, not accidental. The atlas's
isoclinism stress design is what makes this visible; a pure library-only evaluation
would have reported all 7 families as surviving conjectures.

## 6. The map comparison (Part E, pre-registered)

Pre-registration (freeze 2): linked := invariant-concept and property-concept within
distance 2 in the corrected Brief 14 evidence graph, hub-excluded; compare candidate
rates and exact calibration hits, linked vs unlinked, with small-number caveats.

Statement level (380 survivors):

| | candidate | accounted (known+implied) | refuted | candidate rate |
|---|---|---|---|---|
| linked (305) | 106 | 177 | 22 | 37.5% (excl. refuted) |
| unlinked (75) | 43 | 25 | 7 | 63.2% |

Fisher exact two-sided p ≈ 1.9×10⁻⁴ (excluding refuted; p ≈ 5.4×10⁻⁴ counting them
with the accounted side). Family level (153 families): linked 51/115 = 44.3% vs
unlinked 20/31 = 64.5% — same direction, attenuated and no longer significant under
consolidation (Fisher p ≈ 0.067). Exact calibration hits: 5 of the 6 exact calibration
(x, prop) pairs are linked in the map; ψ′–cyclic is the one unlinked exact hit.
A side observation: 22 of the 29 refuted statements are linked — the map's near pairs
are also where the sharp *false* thresholds live, consistent with linkage marking
mathematically meaningful structure rather than truth.

**Interpretation, with the pre-registered caveats.** Statements whose concepts sit
close together in the evidence graph are significantly more often accounted for by
published mathematics. This is the expected direction if the map faithfully records
where documented mathematics lives — but it is *partially circular by construction*:
the graph was built from documented evidence, so proximity and literature-existence
share a common cause. What the comparison does establish: (i) the linkage signal is
not noise — the effect size is large and survives family consolidation; (ii) the
residual candidates concentrate among unlinked pairs (67%), so the map is a useful
*detector of unexplored structure* — the candidate sheet is dominated by pairs the
evidence graph never connected; (iii) small numbers: 75 unlinked statements, 33
unlinked families, and the refuted category did not exist at pre-registration time.
No stronger claim is made.

## 7. Candidates

71 candidate families remain after the literature review, documented one per entry in
`conjecture/candidates_for_review.md` with statements, extremal groups, coverage,
stability and literature-search notes. Nothing there is claimed new. Highlights:

- **ψ′ > 15/43 ⇒ d(G) ≤ 2** (7 hypothesis variants, coverage 567): extremal C2³
  (exactly 15/43 — needs 3 generators). Pálfy–Simonyi is the evident attack route:
  ψ′ > 15/43 > 1/3 lands inside their classification, but a cyclic subgroup of index
  ≤ 4 does not bound generation by 2, and their two-parameter family C3^(b−1)⋊(C3⋊C2^a)
  must be checked parameter-by-parameter. A genuine question, not a consequence.
- **cp > 5/32 ⇒ metabelian in p-groups** (coverage 2762): sits below Rusin's 11/32
  classification boundary; extremals are order-128 groups with |G′| = 16 and derived
  length 3. Nothing located.
- **orders_ratio high rows**: η(G)/τ(n) > 13/14 ⇒ abelian/cyclic/nilpotent — no
  spectrum-density threshold literature located at any value; extremal (192,1) has
  exponent = order without being cyclic.
- **nsub_ratio rows**: normality-degree thresholds — constrained by Tărnauceanu's
  density theorem, unstudied as classifications.
- **ψ′ > 85/301 ⇒ nilpotent (odd)** and **331/2331 (sp5)**: constants are exactly the
  HLM g-function values g₃(7), g₅(11) of the minimal non-nilpotent groups C7⋊C3,
  C11⋊C5 — the shape suggests a HLM-style theorem ("odd non-nilpotent groups have
  ψ′ bounded by the first semidirect value") but no such statement was located.

## 8. Time plan vs actual; errata

Errata recorded during the brief:

1. **`MinimalGeneratingSet` errors on non-solvable groups** (GAP): initially dropped
   the heaviest rows at orders 1920–1932; fixed by catching the error and falling back
   — the completed data includes them.
2. **iso_11 driver truncation**: first run truncated at 114/200 rows; recomputed as
   `iso_11_full.csv`; overlaps verified byte-identical (§2).
3. **D8 vs C2³ at 15/43**: an interim note mislabeled the ψ′ = 15/43 group as D8; the
  value belongs to C2³ = SmallGroup(8,5) (ψ(D8) = 19/43). Corrected everywhere.
4. **Spec file**: `specs/math-atlas-brief-15.md` was never committed and is
   unrecoverable (checked git history, all dangling objects, the pre-rewrite bundle —
   which ends at Brief 7). The protocol was reconstructed from `conjecture/FREEZE15_2.md`
   and the freeze tags, which contain the invariant/property/hypothesis definitions,
   junk filters, and the Part E pre-registration verbatim.
5. **inv_ratio normalization**: the literature (Wall, Edmonds–Norwood) counts the
   identity among involutions and normalizes by n; the atlas counts order-exactly-2
   elements normalized by n−1. All comparisons in §1/§5 are stated in the literature's
   normalization where relevant.

The compute budget governed as planned; the expensive pieces (subgroup lattices of
10⁴–10⁵ subgroups at heavy orders) were completed before evaluation.
