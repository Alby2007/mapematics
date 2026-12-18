# Candidates for expert review — v3 (Brief 16b)

*This replaces v2 (kept in git history). No originality claims anywhere. Five
statements survive the full pipeline — four of them might be decided quickly by
the right person; entry 3 below looks like the most approachable remaining
question. Reading time target: ten minutes.*

## Method in one paragraph

Eight invariant ratios (commuting probability, normalized element-order sum ψ′,
and ratios built from element-order counts, involutions, normal subgroups,
centre, abelianization) were computed over the extended small-groups library
(all groups of order up to 2048, ~4M group-rows). Threshold statements
*ratio > c ⇒ property* surviving all data were extracted and calibrated against
published sharp constants — the extraction reproduces the constants of
Herzog–Longobardi–Maj, Tărnăuceanu, Rusin, Lescot, Baniasad Azad–Khosravi
exactly where they apply. Survivors were then stress-tested against frozen
infinite families (products around each extremal plus the standard series:
modular, dihedral, quaternion, semidihedral, extraspecial, Heisenberg,
Frobenius, dicyclic), because finite windows are provably misleading for some
invariants: unrestricted involution-ratio and element-order-ratio thresholds
that survive *all* data are false along product families, with GAP-verified
counterexamples (warning catalogue in v2, kept in history). Finally, every
entry was checked against the literature twice, the second time by exact-
constant and extremal-name search (`conjecture/literature_pass_16b.md`,
dated 2026-12-18). Three of the original eight entries are now resolved
(appendix), and a fourth is mostly resolved with its residual case below.

## The surviving entries

### 1. ψ′ > 99/301 ⇒ metabelian

- **statement**: for every finite group G, if ψ(G)/ψ(C_|G|) > 99/301 then G has
  derived length at most 2.
- **extremal** (equality): SL(2,3) — derived length exactly 3 — and its coprime
  cyclic multiples C5 × SL(2,3), C7 × SL(2,3). ψ′ is exactly multiplicative
  over coprime direct factors, so the extremal echoes are one object.
- **data**: survives the extended library and ~900 stress members satisfying
  the hypothesis-failure pattern, none exceeding the threshold.
- **family suprema**: every stress family tops out *at* 99/301 exactly
  (product echoes of the extremal; coprime multiplicativity makes attainment
  automatic, so this is not independent evidence of sharpness).
- **literature** (exact-constant searches, 2026-12-18): nothing direct.
  Pálfy–Simonyi 2026 classifies ψ′ ≥ 1/3 — but 99/301 = 0.3289 sits *just
  below* 1/3: the band (99/301, 1/3) is unclassified, and the question lives
  exactly there. HLM's even-order papers bound non-cyclic ψ′ by constants whose
  extremals (S3, D_{2l} families) are all metabelian — consistent, not decisive.
- **note for the expert**: the threshold is exactly ψ′(SL(2,3)), and SL(2,3) is
  the smallest non-metabelian group of large ψ′. A classification of groups
  with ψ′ in the narrow band (99/301, 1/3), or a proof that none exist beyond
  metabelian ones, settles it either way.

### 2. nsub_ratio > 13/16 ⇒ nilpotent

- **statement**: if more than 13/16 of the subgroups of G are normal, then G is
  nilpotent. (This is Tărnăuceanu's normality degree, ndeg.)
- **extremal** (equality): C3 ⋊ C64, order 192 — non-nilpotent, ratio exactly
  13/16 — times coprime cyclic factors.
- **data**: survives the extended library; no non-nilpotent group anywhere in
  ~5,800 lattice computations exceeds the threshold.
- **family suprema**: several families sit exactly *at* 13/16 (echoes); the
  highest non-echo supremum is 37/46 ≈ 0.804 (vs 13/16 = 0.8125).
- **literature**: Tărnăuceanu (arXiv:1312.1427 and sequels): explicit formulas
  for particular classes; the normality degrees are dense in [0,1], so no
  classification backstop can exist — the question is necessarily about the
  extremal mechanism. No threshold theorem of this shape located.
- **note for the expert**: non-nilpotent groups with very high normality degree
  seem forced into the C3 ⋊ C64 pattern (a small non-normal Sylow complement
  acting on a large cyclic kernel whose subgroups are almost all normal).
  Whether 13/16 is the true supremum of non-nilpotent ndeg is the question.

### 3. ψ′ > 85/301 ⇒ nilpotent, odd order, **the residual case q² ∣ |G|**

- **statement (narrowed)**: G of odd order, q the smallest prime divisor, and
  q² divides |G|. If ψ′ > 85/301, is G nilpotent?
- **status of the rest**: resolved — whenever the smallest prime divides |G|
  exactly once this is *known*, even with "cyclic" in place of "nilpotent", by
  Herzog–Longobardi–Maj, Theorem A of *Sums of element orders in groups of odd
  order* (arXiv:1905.12291): the sharp bound is exactly 85/301 with equality
  only at (C7 ⋊ C3) × C_{m1}.
- **extremal in the residual case**: in the extended data, no non-nilpotent
  q²-case group exceeds **679/2623 ≈ 0.2589** (vs 85/301 ≈ 0.2824) — attained
  by the order-63 group C7 ⋊ C9 and its coprime cyclic multiples (top-10 list
  in `conjecture/q2_case_top10.json`: orders 63, 315, 693, 819, 1071, 1197,
  1449, 1575, 1827, 1953 — all the same coprime echo family).
- **literature** (exact-constant searches, 2026-12-18): HLM Theorem A covers
  the exactly-once case (above). Follow-up searches for the q² case — `psi
  odd order square`, `psi(C7⋊C9)`, `679/2623`, citations of arXiv:1905.12291 —
  turned up nothing; the residual case appears untouched in the literature.
- **note for the expert**: the data suggests the true extremal in the q² case
  is the C7 ⋊ C9 family at 679/2623, well below the threshold — i.e. the
  conjecture holds with room. HLM's methods (their Theorem A proof) plausibly
  extend: the exactly-once case was the tight one. If the C7 ⋊ C9 bound is
  itself sharp and provable, the whole entry collapses to known.

### 4. cp > 5/32 ⇒ metabelian, for p-groups

- **statement**: a finite p-group with commuting probability above 5/32 has
  derived length at most 2.
- **extremals** (equality, order 128): (C4 × C4) ⋊ D8 and four neighbours —
  2-groups of derived length 3 at exactly 5/32.
- **data/families**: survives everything; the product families sit exactly at
  the threshold (cp is exactly invariant under abelian direct factors — the
  echoes carry no information either way).
- **literature**: Rusin classifies cp > 11/32 — far above. Jezernik–Moravec
  (arXiv:1307.6533): cp > (2p²+p−2)/p⁵ controls Bogomolov multipliers — at
  p = 2 that is 1/4, the wrong direction and the wrong conclusion. Nothing
  located bounding derived length from commuting probability in this range.
- **note for the expert**: derived-length-3 p-groups are large (order ≥ 2⁷);
  is there a cp ceiling for them? Even a bound below 5/32 restricted to
  class ≥ 3 or dl ≥ 3 groups at p = 2 settles it.

### 5. inv_ratio > 3/11 ⇒ supersolvable, cubefree order

- **statement**: for G of cubefree order, if the proportion of involutions
  (using the n−1 normalization, inv/(|G|−1)) exceeds 3/11 then G is
  supersolvable.
- **extremal** (equality): A4 — the unique boundary group in the data.
- **data/families**: survives everything; the non-echo suprema are far below
  (0.10 vs 0.27).
- **literature**: nothing direct. Adjacent: Edmonds–Norwood characterise the
  high-involution end (> 3/4); the cubefree structure theorem (Dietrich–Eick,
  Qiao et al) gives the skeleton (Z_a × Z²_b) : (Z_c × Z²_d) — involution
  counting in those families looks like a finite exercise; the o(G) average
  order literature has A4 as the boundary of a supersolvability criterion too
  (o(G) < 31/12, arXiv:2201.04760) — a coincidence worth understanding.
- **warning**: this invariant is the one whose *unrestricted* rows are all
  false-by-artifact (the ×C2^k scaling trick, Brief 15); the cubefree
  restriction is exactly what blocks the artifact, which is why this row is
  the honest remainder of a large false family.

## Appendix — resolved in this round (references, not claims)

- **cp > 5/21 ⇒ class ≤ 2, odd order** — *known*: Das–Nath, Theorem 4.3 of
  arXiv:1103.6138 (2011). The complete classification of odd-order groups with
  cp ≥ 11/75 shows every row strictly above 5/21 has G′ ≤ Z(G); the equality
  row is exactly C7 ⋊ C3. Noticed only by exact-constant search (2026-12-18).
- **orders_ratio > 3/4 ⇒ cyclic, squarefree order** — *elementary proof*,
  written out in `conjecture/proofs_16b.md` (Proof 2): squarefree groups are
  metacyclic (Hölder); a non-cyclic one has a prime pair q ∣ p−1 acting
  non-trivially, forcing every order divisible by pq out of the spectrum —
  exactly τ/4 of the divisors. Sharp at S3 × C_m. GAP-verified over all
  squarefree orders ≤ 255 (boundary exactly 3/4, nothing above) and the full
  data tables (1,498 non-cyclic squarefree groups, no exceptions).
- **z_ratio > 1/12 ⇒ metabelian** — *elementary proof*, `proofs_16b.md`
  (Proof 1): |G : Z(G)| ≤ 11 leaves S3, D8, Q8, D10 as the non-abelian central
  quotients; class-2 quotients (D8, Q8) force class ≤ 3 hence
  [γ2, γ2] ≤ γ4 = 1; S3/D10 force G′ abelian since it is cyclic modulo a
  central subgroup. Sharp at SL(2,3) (index exactly 12, derived length 3).
  GAP-verified over all orders ≤ 255 and the data tables (4,253 groups with
  |G : Z| ≤ 11, all metabelian).
- **ψ′ > 85/301 ⇒ nilpotent, odd order, smallest-prime-exactly-once** —
  *known*: HLM Theorem A (arXiv:1905.12291), see entry 3 above.

## What would settle the rest, in one line each

1. classify or bound groups in the band 99/301 < ψ′ < 1/3;
2. prove C3 ⋊ C64 maximises normality degree among non-nilpotent groups;
3. extend HLM's Theorem A argument to q² ∣ |G| — expected answer: the C7 ⋊ C9
   family at 679/2623 is sharp;
4. find the cp ceiling of derived-length-3 p-groups;
5. count involutions in the cubefree semidirect families.
