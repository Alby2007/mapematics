# Brief 16b independent scoring results

Reviewer: Claude Opus 5.5 (not a human mathematician). Scored on 2026-12-18. Repo state: `a36e57e` (tag `brief-16b`).

## Resolutions: checked

- **Old entry 1 (odd order, cp > 5/21 ⇒ class ≤ 2): known.** Das and Nath (arXiv:1103.6138) classify odd-order groups with Pr(G) ≥ 11/75. Checked the table: the rows above 5/21 are Pr = 1 (abelian) and the (1 + 2/3^(2s))/3 family with G′ ≅ C3 ≤ Z(G). The 5/21 row is G/Z(G) ≅ C7 ⋊ C3, excluded by strictness. One row's value didn't extract cleanly (G′ ≅ C3 × C3, G/Z ≅ C3³), but G/Z abelian already forces G′ ≤ Z(G), so the conclusion holds either way. Good catch by the exact-constant search.
- **Old entry 8 (z_ratio > 1/12 ⇒ metabelian):** proof checked; the uniform class-≤3 argument is right; SL(2,3) is the sharp example.
- **Old entry 3 (squarefree, orders_ratio > 3/4 ⇒ cyclic):** proof checked (the Aut(C_p)-cyclic step was the missing detail).
- **Old entry 5:** correctly narrowed to the q² case.

## New: v3 entry 2 is false

**v3 entry 2: nsub_ratio > 13/16 ⇒ nilpotent is false.** Its extremal C3 ⋊ C64 belongs to the family G_k = C3 ⋊ C_{2^k} (generator inverting C3). Count subgroups:
- Every subgroup of the index-2 cyclic subgroup ⟨a, b²⟩ ≅ C_{3·2^(k−1)} is characteristic in it, hence normal in G. That's 2k subgroups.
- Any other subgroup contains an element a^i b^j with j odd, which has order 2^k. So it is either one of the 3 non-normal Sylow 2-subgroups, or G itself.

So ndeg(G_k) = (2k + 1)/(2k + 4). This gives 13/16 at k = 6 (order 192, matching the extremal), and 15/18 = 5/6 > 13/16 at **k = 7, order 384**. G_k is never nilpotent and ndeg → 1. Order 384 has 20,169 groups and the extended set sampled 500 of them, so the counterexample was missed.

The Brief 16 stress test used product families X × Y, but not families that **enlarge the extremal's own cyclic part**. Add "grow each cyclic factor of the extremal" to the family generator. Verify C3 ⋊ C128 in GAP and relabel entry 2 `refuted`.

## The remaining sheet

4 entries:
- ψ′ > 99/301 ⇒ metabelian (extremal SL(2,3));
- the narrowed q² case of HLM's 85/301 (data maximum 679/2623 at C7 ⋊ C9);
- p-group cp > 5/32 ⇒ metabelian;
- cubefree inv_ratio > 3/11 ⇒ supersolvable.

**Before sending,** check each against the "grow the extremal's cyclic factors" family:
- SL(2,3) has no cyclic factor to grow beyond coprime echoes, and ψ′ is fixed under those;
- C7 ⋊ C9 → C7 ⋊ C_{3^k}: **compute this**;
- the order-128 p-group extremals → enlarge their cyclic factors;
- the cubefree hypothesis blocks the inv family.

The two ψ′ entries are the strongest, and both sit naturally in Herzog, Longobardi and Maj's programme.
