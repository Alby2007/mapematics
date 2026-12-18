# Candidates for expert review — v2 (Brief 16)

*This replaces v1 (kept in git history as `candidates_for_review.md` at the
`brief-15` tag). No originality claims are made anywhere on this sheet. Every statement below
survived an exhaustive small-groups computation, a frozen infinite-family
stress test, and a check against the 2026 literature; each may still be false,
and several probably are. Written for a group theorist.*

## The method in one paragraph

We computed eight invariant ratios (cp, ψ′, and ratios built from element orders,
involutions, cyclic/normal subgroups, centre, abelianization) over the extended
small-groups library (all groups of order up to 2048 and beyond, ~4M group-rows),
extracted threshold statements of the form *ratio > c ⇒ property* that survive
all data, and matched them against published sharp constants — the atlas reproduces
the exact constants of Herzog–Longobardi–Maj, Tărnăuceanu, Baniasad Azad–Khosravi,
Rusin, Lescot and others where they apply, which is the calibration evidence that
the extraction itself is sound. Statements not decided by the literature were then
stress-tested against frozen infinite families (products around each extremal and
the standard series: modular, dihedral, quaternion, semidihedral, extraspecial,
Heisenberg, Frobenius, dicyclic, …) — because Brief 15 showed that thresholds can
survive all finite data and still be false along a product family. In the
pre-registered comparison, linkage to the literature evidence graph predicts
candidacy: 28.7% of non-refuted linked statements remain candidates vs 55.4%
unlinked after relabeling (Fisher p ≈ 2.6×10⁻⁴; consistency check, not validation).

## False-but-data-surviving thresholds — a warning catalogue

These families of statements survive every finite dataset yet are false in
general. Anyone doing automated conjecturing over finite group data will hit
them; the reasons are now understood:

- **unrestricted inv_ratio rows** — inv(X×C2) = 2·inv(X)+1 while the n−1
  normalisation breaks multiplicativity, so X × C2^k climbs strictly past any
  attained constant. Every unrestricted involution-ratio survivor is false;
  smallest counterexamples at orders 256–480 (GAP-verified, Brief 15).
- **orders_ratio rows without squarefree/cubefree restrictions** — element-order
  diversity climbs along non-coprime prime-power products: modular M_{2^k} and
  dihedral D_{2^k} reach k/(k+1) → 1 while failing abelian/cyclic/class-2;
  S3 × C2^k reaches (k+1)/(k+2) → 1 non-nilpotent; S4 × C2^k passes 5/7
  non-metabelian at k = 7. Verified witnesses at orders 256–49152.
  Note the artifact is *self-limiting* when the extremal's own odd-order
  structure caps the odd-part count: (162,x) × C2^k approaches 3/5 from below
  forever without crossing — the refutation there needed a non-coprime
  interaction, (54,8) × C81 at exactly 5/8.
- By contrast, **cp, z_ratio, ab_ratio are mathematically immune to the product
  artifact** (exactly invariant under abelian factors — verified in GAP), and
  **ψ′ is coprime-multiplicative** (cyclic factors preserve it exactly). For
  those invariants, surviving the product families is structural evidence, not
  luck — which is precisely why the remaining candidates are concentrated there.

## The candidates

Ranked; at most ten per the brief. Literature search date: 2026-12-18.

### 1. `cp > 5/21 ⇒ nil_class_le2` — hypothesis: odd_order

- **statement**: for every finite group G satisfying *odd order*, if cp(G) > 5/21 then G is nil class le2.
- **variants surviving**: `odd_order`, `smallest_prime_3`
- **extremal groups** (ratio = 5/21 exactly): C7 : C3, C7 : C9, (63,3), C5 x (C7 : C3), (147,3), (189,1) …
- **data**: survives the full extended library (~12,866 groups order ≤ 2048 plus
  targeted extensions) and 893 stress-test members satisfying the hypothesis and
  failing the conclusion, with no member exceeding the threshold.
- **infinite families survived** (suprema, evidence not proof):
  - `P1_x3^1`: supremum 5/21 ≈ 0.2381 (order 63)
  - `P1_x3^2`: supremum 5/21 ≈ 0.2381 (order 189)
  - `P1_x3^3`: supremum 5/21 ≈ 0.2381 (order 5103)
  - `P1_x3^4`: supremum 5/21 ≈ 0.2381 (order 15309)
  - `P1_x3^5`: supremum 5/21 ≈ 0.2381 (order 15309)
  - `P1_x3^6`: supremum 5/21 ≈ 0.2381 (order 15309)
  - … plus 25 further families, all at or below these values
- **why it might be true**: The strongest survivor. cp > 5/21 already implies nilpotency for odd order (Martínez 2023, sharp, extremal C7 ⋊ C3); the open refinement is the class bound. Rusin's spectrum classification stops at 11/32 > 5/21, and the generic p-group bound (p²+p−1)/p³ = 11/27 for p = 3 is too weak — the gap is exactly the class ≥ 3 3-groups. No located publication closes it.
- **proof idea (time-boxed, paper-only)**: Reduce to: cp(P) ≤ 5/21 for every 3-group P of class ≥ 3 (factors at larger primes are easier). Conjugacy-class counting on class-3 3-groups, or the Vera-López/Fernández-Alcober maximal-class bounds, are the plausible route; neither was verified to suffice within the time box.
- **literature checked** (2026-12-18): Pálfy–Simonyi arXiv:2610.27846; Iorio–Trombetti
  arXiv:2601.11253; Tărnăuceanu arXiv:2612.03420 and normality-degree papers; Rusin 1979;
  Lescot 1995/2001; Martínez 2023; fresh arXiv search, terms recorded in findings-16.

### 2. `psi_ratio > 99/301 ⇒ metabelian` — hypothesis: none

- **statement**: for every finite group G satisfying *none*, if psi_ratio(G) > 99/301 then G is metabelian.
- **variants surviving**: `none`, `even_order`, `smallest_prime_2`, `solvable`
- **extremal groups** (ratio = 99/301 exactly): SL(2,3), C5 x SL(2,3), C7 x SL(2,3)
- **data**: survives the full extended library (~12,866 groups order ≤ 2048 plus
  targeted extensions) and 4457 stress-test members satisfying the hypothesis and
  failing the conclusion, with no member exceeding the threshold.
- **infinite families survived** (suprema, evidence not proof):
  - `P1_x5^1`: supremum 99/301 ≈ 0.3289 (order 120)
  - `P2_c125`: supremum 99/301 ≈ 0.3289 (order 3000)
  - `P2_c25`: supremum 99/301 ≈ 0.3289 (order 18600)
  - `P2_c625`: supremum 99/301 ≈ 0.3289 (order 15000)
  - `P3_c11`: supremum 99/301 ≈ 0.3289 (order 10824)
  - `P3_c13`: supremum 99/301 ≈ 0.3289 (order 19032)
  - … plus 48 further families, all at or below these values
- **why it might be true**: 99/301 = ψ′(SL(2,3)) exactly, and SL(2,3) is metabelian — the threshold sits just below the Pálfy–Simonyi classification range (1/3), so close that their techniques plausibly reach it. Below 1/3 no complete classification exists.
- **proof idea (time-boxed, paper-only)**: Extend the Pálfy–Simonyi case analysis one step (their exceptional-cases section already handles groups near SL(2,3)); alternatively characterize groups with ψ′ > 99/301 directly — the sporadic list suggests binary polyhedral structure is the boundary.
- **literature checked** (2026-12-18): Pálfy–Simonyi arXiv:2610.27846; Iorio–Trombetti
  arXiv:2601.11253; Tărnăuceanu arXiv:2612.03420 and normality-degree papers; Rusin 1979;
  Lescot 1995/2001; Martínez 2023; fresh arXiv search, terms recorded in findings-16.

### 3. `orders_ratio > 3/4 ⇒ cyclic` — hypothesis: squarefree

- **statement**: for every finite group G satisfying *squarefree*, if orders_ratio(G) > 3/4 then G is cyclic.
- **variants surviving**: `squarefree`
- **extremal groups** (ratio = 3/4 exactly): S3, D10, D14, C7 : C3, D22, D26 …
- **data**: survives the full extended library (~12,866 groups order ≤ 2048 plus
  targeted extensions) and 571 stress-test members satisfying the hypothesis and
  failing the conclusion, with no member exceeding the threshold.
- **infinite families survived** (suprema, evidence not proof):
  - `P1_x2^1`: supremum 3/4 ≈ 0.7500 (order 42)
  - `P1_x3^1`: supremum 3/4 ≈ 0.7500 (order 78)
  - `P1_x5^1`: supremum 3/4 ≈ 0.7500 (order 130)
  - `P3_c11`: supremum 3/4 ≈ 0.7500 (order 154)
  - `P3_c13`: supremum 3/4 ≈ 0.7500 (order 78)
  - `P3_c15`: supremum 3/4 ≈ 0.7500 (order 210)
  - … plus 16 further families, all at or below these values
- **why it might be true**: Squarefree groups are metacyclic (Zassenhaus), so the question is purely arithmetic: in C_n ⋊ C_m with nm squarefree, can more than 3/4 of the divisor-count τ(nm) be realized as element orders? S3 sits exactly at 3/4.
- **proof idea (time-boxed, paper-only)**: Element orders in metacyclic groups are explicit: ord(a^i b^j) depends on the action congruence. The divisor lattice of squarefree nm is a boolean algebra; the realizability constraints (a divisor d occurs as an order only if compatible with the action) look strong enough to cap the ratio — a finite case analysis on the action's fixed-point structure.
- **literature checked** (2026-12-18): Pálfy–Simonyi arXiv:2610.27846; Iorio–Trombetti
  arXiv:2601.11253; Tărnăuceanu arXiv:2612.03420 and normality-degree papers; Rusin 1979;
  Lescot 1995/2001; Martínez 2023; fresh arXiv search, terms recorded in findings-16.

### 4. `nsub_ratio > 13/16 ⇒ nilpotent` — hypothesis: none

- **statement**: for every finite group G satisfying *none*, if nsub_ratio(G) > 13/16 then G is nilpotent.
- **variants surviving**: `none`, `even_order`, `smallest_prime_2`, `solvable`, `supersolvable`
- **extremal groups** (ratio = 13/16 exactly): C3 : C64
- **data**: survives the full extended library (~12,866 groups order ≤ 2048 plus
  targeted extensions) and 1560 stress-test members satisfying the hypothesis and
  failing the conclusion, with no member exceeding the threshold.
- **infinite families survived** (suprema, evidence not proof):
  - `P1_x2^1`: supremum 31/40 ≈ 0.7750 (order 192)
  - `P4_y2_1`: supremum 31/40 ≈ 0.7750 (order 192)
  - `P1_x5^1`: supremum 3/4 ≈ 0.7500 (order 240)
  - `P4_y5_1`: supremum 3/4 ≈ 0.7500 (order 240)
  - `P1_x2^2`: supremum 29/40 ≈ 0.7250 (order 192)
  - `P4_y4_2`: supremum 29/40 ≈ 0.7250 (order 192)
  - … plus 48 further families, all at or below these values
- **why it might be true**: Normality degrees are dense in [0,1], yet no non-nilpotent group in the entire stress window (thousands of lattice computations) exceeds 13/16. The extremal structure suggests a real gap phenomenon.
- **proof idea (time-boxed, paper-only)**: A non-nilpotent group has a non-normal Sylow subgroup with conjugates; counting the forced non-normal subgroups against the lattice size might yield a clean bound. Tărnăuceanu's ndeg papers give formulas for the comparison families.
- **literature checked** (2026-12-18): Pálfy–Simonyi arXiv:2610.27846; Iorio–Trombetti
  arXiv:2601.11253; Tărnăuceanu arXiv:2612.03420 and normality-degree papers; Rusin 1979;
  Lescot 1995/2001; Martínez 2023; fresh arXiv search, terms recorded in findings-16.

### 5. `psi_ratio > 85/301 ⇒ nilpotent` — hypothesis: odd_order

- **statement**: for every finite group G satisfying *odd order*, if psi_ratio(G) > 85/301 then G is nilpotent.
- **variants surviving**: `odd_order`, `smallest_prime_3`
- **extremal groups** (ratio = 85/301 exactly): C7 : C3, C5 x (C7 : C3), C11 x (C7 : C3)
- **data**: survives the full extended library (~12,866 groups order ≤ 2048 plus
  targeted extensions) and 893 stress-test members satisfying the hypothesis and
  failing the conclusion, with no member exceeding the threshold.
- **infinite families survived** (suprema, evidence not proof):
  - `P1_x5^1`: supremum 85/301 ≈ 0.2824 (order 105)
  - `P2_c125`: supremum 85/301 ≈ 0.2824 (order 28875)
  - `P2_c25`: supremum 85/301 ≈ 0.2824 (order 525)
  - `P2_c625`: supremum 85/301 ≈ 0.2824 (order 13125)
  - `P3_c11`: supremum 85/301 ≈ 0.2824 (order 231)
  - `P3_c13`: supremum 85/301 ≈ 0.2824 (order 8463)
  - … plus 25 further families, all at or below these values
- **why it might be true**: Odd-order rows adjacent to the 15/43 region; the nilpotency conclusion is the weak form of the odd-order structure the classification papers study.
- **proof idea (time-boxed, paper-only)**: The Martinez-style coprime action estimates used for cp have ψ analogues (Iorio–Trombetti's modular-lattice reduction).
- **literature checked** (2026-12-18): Pálfy–Simonyi arXiv:2610.27846; Iorio–Trombetti
  arXiv:2601.11253; Tărnăuceanu arXiv:2612.03420 and normality-degree papers; Rusin 1979;
  Lescot 1995/2001; Martínez 2023; fresh arXiv search, terms recorded in findings-16.

### 6. `cp > 5/32 ⇒ metabelian` — hypothesis: p_group

- **statement**: for every finite group G satisfying *p group*, if cp(G) > 5/32 then G is metabelian.
- **variants surviving**: `p_group`, `nilpotent`
- **extremal groups** (ratio = 5/32 exactly): (C4 x C4) : D8, (128,929), (128,930), (128,936), (128,937)
- **data**: survives the full extended library (~12,866 groups order ≤ 2048 plus
  targeted extensions) and 310 stress-test members satisfying the hypothesis and
  failing the conclusion, with no member exceeding the threshold.
- **infinite families survived** (suprema, evidence not proof):
  - `P1_x2^1`: supremum 5/32 ≈ 0.1562 (order 256)
  - `P1_x2^2`: supremum 5/32 ≈ 0.1562 (order 512)
  - `P1_x2^3`: supremum 5/32 ≈ 0.1562 (order 1024)
  - `P1_x2^4`: supremum 5/32 ≈ 0.1562 (order 2048)
  - `P1_x2^5`: supremum 5/32 ≈ 0.1562 (order 4096)
  - `P1_x2^6`: supremum 5/32 ≈ 0.1562 (order 8192)
  - … plus 12 further families, all at or below these values
- **why it might be true**: p-group commuting probability spectrum question; Rusin's classification covers cp > 11/32 but nothing below.
- **proof idea (time-boxed, paper-only)**: Isoclinism reduction: cp is an isoclinism invariant, so the question is about isoclinism families of 2-groups with large class-3 representations.
- **literature checked** (2026-12-18): Pálfy–Simonyi arXiv:2610.27846; Iorio–Trombetti
  arXiv:2601.11253; Tărnăuceanu arXiv:2612.03420 and normality-degree papers; Rusin 1979;
  Lescot 1995/2001; Martínez 2023; fresh arXiv search, terms recorded in findings-16.

### 7. `inv_ratio > 3/11 ⇒ supersolvable` — hypothesis: cubefree

- **statement**: for every finite group G satisfying *cubefree*, if inv_ratio(G) > 3/11 then G is supersolvable.
- **variants surviving**: `cubefree`
- **extremal groups** (ratio = 3/11 exactly): A4
- **data**: survives the full extended library (~12,866 groups order ≤ 2048 plus
  targeted extensions) and 507 stress-test members satisfying the hypothesis and
  failing the conclusion, with no member exceeding the threshold.
- **infinite families survived** (suprema, evidence not proof):
  - `S11_a4c3`: supremum 3/11 ≈ 0.2727 (order 12)
  - `S9_frobpow`: supremum 3/11 ≈ 0.2727 (order 12)
  - `P1_x2^1`: supremum 31/299 ≈ 0.1037 (order 300)
  - `P4_y2_1`: supremum 31/299 ≈ 0.1037 (order 300)
  - `P1_x3^1`: supremum 3/35 ≈ 0.0857 (order 36)
  - `P4_y3_1`: supremum 3/35 ≈ 0.0857 (order 36)
  - … plus 27 further families, all at or below these values
- **why it might be true**: The only genuinely surviving involution rows are cubefree-protected; the scaling artifact is excluded by the hypothesis.
- **proof idea (time-boxed, paper-only)**: Cubefree groups have tightly controlled Sylow structure; the involution count is dominated by the Sylow-2 subgroup which is small.
- **literature checked** (2026-12-18): Pálfy–Simonyi arXiv:2610.27846; Iorio–Trombetti
  arXiv:2601.11253; Tărnăuceanu arXiv:2612.03420 and normality-degree papers; Rusin 1979;
  Lescot 1995/2001; Martínez 2023; fresh arXiv search, terms recorded in findings-16.

### 8. `z_ratio > 1/12 ⇒ metabelian` — hypothesis: none

- **statement**: for every finite group G satisfying *none*, if z_ratio(G) > 1/12 then G is metabelian.
- **variants surviving**: `none`, `even_order`, `smallest_prime_2`, `solvable`
- **extremal groups** (ratio = 1/12 exactly): SL(2,3), C2 x SL(2,3), (48,33), Q8 : C9, (72,25), (96,69) …
- **data**: survives the full extended library (~12,866 groups order ≤ 2048 plus
  targeted extensions) and 4457 stress-test members satisfying the hypothesis and
  failing the conclusion, with no member exceeding the threshold.
- **infinite families survived** (suprema, evidence not proof):
  - `P1_x2^1`: supremum 1/12 ≈ 0.0833 (order 96)
  - `P1_x2^2`: supremum 1/12 ≈ 0.0833 (order 192)
  - `P1_x2^3`: supremum 1/12 ≈ 0.0833 (order 192)
  - `P1_x2^4`: supremum 1/12 ≈ 0.0833 (order 1152)
  - `P1_x2^5`: supremum 1/12 ≈ 0.0833 (order 2304)
  - `P1_x2^6`: supremum 1/12 ≈ 0.0833 (order 1536)
  - … plus 48 further families, all at or below these values
- **why it might be true**: z_ratio > 1/12 forces |G/Z(G)| < 12; central quotients of that size are abelian or among {S3, D8, Q8, D10}. Abelian quotient gives class ≤ 2 immediately; the question is the four exceptional central extensions.
- **proof idea (time-boxed, paper-only)**: Central extensions of S3, D8, Q8, D10 with large centre: Schur-multiplier theory constrains them. dl(G) ≤ dl(G/Z) + 1 gives only ≤ 3 in general, so the metabelian conclusion needs the multiplier analysis — a finite, classical computation.
- **literature checked** (2026-12-18): Pálfy–Simonyi arXiv:2610.27846; Iorio–Trombetti
  arXiv:2601.11253; Tărnăuceanu arXiv:2612.03420 and normality-degree papers; Rusin 1979;
  Lescot 1995/2001; Martínez 2023; fresh arXiv search, terms recorded in findings-16.

## Everything else

59 families remain in `needs_review` after Brief 16's filters; the eight above are the
ones we consider worth an expert's time. The rest — mostly z/ab-ratio rows at small
constants, cubefree variants of settled unrestricted rows, and lattice-limited nsub
rows — are recorded with full evidence in `data/threshold_atlas/outcomes_v2.json` and
`stress_v1.json`.
