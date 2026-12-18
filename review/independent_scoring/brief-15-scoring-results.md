# Brief 15 independent scoring results

Reviewer: Claude Opus 5.5 (a different model from the one that did the work; not a human mathematician). Scored on 2026-12-18 against `holdout/brief-15-expectations.md`. Repo state: `66705c8` (tag `brief-15`).

## Headline

The threshold atlas works as a measuring instrument:
- **Calibration passed, 6 of 7 exact.** The seventh (3/4 for involutions) is explained correctly: it's a supremum not attained in the window.
- **Many more published sharp constants were recovered from data:**
  - Joseph's (p² + p − 1)/p³ family;
  - Martínez's 5/21 and 7/55;
  - Heffernan, MacHale and Ní Shé's 7/24;
  - the A5 constant 211/1617;
  - Pálfy and Simonyi's 187/547 and 25/57. That paper is real: arXiv:2610.27846, October 2026.
- **The inv_ratio scaling argument is correct and important.** It refutes 7 families that survived all the data.

But **the candidate count (71 families) is much too high.** The same scaling flaw affects at least one more invariant wholesale, and many ψ′ entries are decidable from a published classification.

## 1. orders_ratio: the scaling artifact again (all 22 families)

`orders_ratio` = (number of distinct element orders)/τ(n). For any threshold c < 1 there are infinite families of non-abelian, non-nilpotent groups whose ratio climbs past c, just beyond the order-2000 window:

| family | ratio | breaks |
|---|---|---|
| modular group M_{2^k} = C_{2^(k−1)} ⋊ C2 (non-abelian, nilpotent, class 2) | element orders 1, 2, …, 2^(k−1): **k/(k+1) → 1** | "⇒ abelian", "⇒ cyclic"; under p-group too |
| dihedral D_{2^k} (class k − 1) | k/(k+1) → 1 | "⇒ class ≤ 2" |
| S3 × C_{2^k} (not nilpotent, Sylow 2-subgroup not normal) | (k+1)/(k+2) → 1 | "⇒ nilpotent", "⇒ normal Sylow for the smallest prime" |

For example, `orders_ratio > 13/14 ⇒ abelian` (extremal SmallGroup(192,1)) fails for M_{2^14} (order 16,384, ratio 14/15). τ(n) is unbounded under every hypothesis in the atlas, so **every orders_ratio statement with threshold below 1 is false in general**. Relabel all 22 families as refuted, with these witnesses (on paper; formalising one in GAP at order 2^14 is cheap for M_{2^k}).

**Generalise Devin's inv_ratio lesson into a mechanical check.** For every candidate, test the standard infinite families (G × C_p^k, G × C_{p^k}, M_{p^k}, D_{2^k}, generalised quaternion Q_{2^k}, S3 × C_{2^k}, A4 × C_{3^k}) symbolically or at large order, and ask whether the invariant moves past c while the property still fails. Do this before anything goes to a mathematician.

## 2. psi_ratio: mostly decidable from Pálfy–Simonyi

Pálfy and Simonyi determine all finite groups with ψ′(G) ≥ 1/3. Any ψ′ threshold c ≥ 1/3 (for example `ψ′ > 15/43 ⇒ 2-generated`, `ψ′ > 99/301 ⇒ metabelian`) is therefore **decidable by inspecting their classification**: `implied, pending table check`, not open. Devin's own note on the flagship says exactly this. Thresholds below 1/3 (85/301, 43/183, 79/547 and lower) are genuinely outside it, but check them against:
- Iorio and Trombetti (arXiv:2601.11253, January 2026), on groups with large normalised ψ;
- Tărnăuceanu's ψ″ papers (arXiv:2612.03420, November 2026).

This literature is moving monthly.

## 3. What looks worth an expert's time

After removing orders_ratio and the ψ′ ≥ 1/3 entries, the plausible survivors are a small set, for example:
- **cp > 5/21 ⇒ nilpotency class ≤ 2, odd order** (extremal C7 ⋊ C3). Martínez gives nilpotency at this constant. Class ≤ 2 probably follows from known upper bounds on commuting probability for p-groups of class ≥ 3 with p ≥ 3 (these are well below 5/21). So it's likely `implied` with a short argument. Good first item to send to an expert anyway.
- the ψ′ thresholds below 1/3 not covered by the 2026 papers;
- nsub_ratio (Tărnăuceanu's normality degree) thresholds under restrictive hypotheses. But since normality degrees are dense in [0, 1], test them against the infinite-family check first.

Expect the true candidate count after these passes to be in single figures.

## 4. Process

- **The "unrecoverable" spec is not lost.** Briefs live in the claude.ai project ("mathematics", `specs/math-atlas-brief-15.md`). Copy it into the repo at `specs/` and drop the erratum.
- **Tag moved after the push?** Findings say the `brief-15` tag was "moved once". If that tag had already been pushed, re-pushing it needed a force update, which the ground rules forbid. Check: if so, record it as a rule breach in decisions.md; if it was moved before the first push, say that.
- **Part E (map comparison):** linked triples had a *lower* candidate rate (37.5% vs 63.2%). The reasonable reading: linked triples sit where the literature already is, so they're more often known. Devin's "consistency, not validation" caveat is right. After the orders_ratio relabelling, the unlinked rate will drop; rerun the comparison.
- `worklist.json` is still untracked (stale); fine to delete.

## Holdout predictions

| prediction | result |
|---|---|
| 5/8, 1/2, 1/3, 1/12 exact | **yes** |
| 11/75 odd order exact | **yes** |
| 7/11 exact | **yes** |
| 3/4 involutions: normalisation issue, not failure | **yes** (window supremum, as explained) |
| Martínez covers smallest-prime thresholds | **yes**, recovered exactly |
| ψ′ thresholds mostly known | **yes**, plus the 2026 classifications |
| likeliest candidates in cyc/subs/orders/nsub ratios | partly wrong: orders_ratio is an artifact. I should have seen τ(n) is unbounded |
| 0 to 3 real candidates | to be determined after the infinite-family pass; I expect single figures |

## Verdict

The best instrument the project has built: exact, calibrated, and recovering 2023 to 2026 results. The candidate sheet isn't ready for a mathematician until two things are done: the infinite-family check, and a table check against Pálfy–Simonyi and Iorio–Trombetti. That's Brief 16, and it should be short.
