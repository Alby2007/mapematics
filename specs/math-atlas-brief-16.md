# Math Atlas, Brief 16: Stress-testing the candidates against infinite families and the 2026 literature

## Why this brief

Brief 15 built a threshold atlas that reproduces published sharp constants exactly, and found that **involution-ratio thresholds that survive all data can still be false**, because direct products X × C2^k push the ratio past the threshold just beyond the data window. The independent review (`review/independent_scoring/brief-15-scoring-results.md`, read it first) found the same flaw in a second invariant: **every orders_ratio statement is false in general**, because families like the modular 2-groups M_{2^k} (element orders 1, 2, …, 2^(k−1), ratio k/(k+1)), the dihedral groups D_{2^k} and S3 × C_{2^k} climb towards 1. It also found that many ψ′ entries are decidable from Pálfy and Simonyi's classification of all groups with ψ′ ≥ 1/3 (arXiv:2610.27846).

So the 71 "candidate families" need two more filters before any mathematician sees them:
1. a systematic **infinite-family stress test**;
2. a **table check** against the recent classifications.

This brief is short and does only that. The expected outcome is a handful of statements worth an expert's time, possibly none.

## Ground rules

- Never modify earlier outputs; new versions alongside; corrections in notes.
- Freeze the family list and the decision rules before evaluating any candidate (one freeze, tag `brief-16-freeze-families`).
- Claims ledger with the conjecture tags. **Nothing is called new, novel or a discovery.**
- Time plan in `decisions.md` at the start, actuals at the end.
- Never rebase, squash, amend or force-push anything already on GitHub. **That includes tags: never move a pushed tag.** Credential scan before every push. No posting anywhere.

## Part 0: sync and housekeeping

- `git fetch`; confirm `master` at `66705c8` (or explain). Commit `review/independent_scoring/brief-15-scoring-results.md` as it is.
- **The Brief 15 spec is not lost.** Briefs are kept in the claude.ai project, and the reviewer has copied `specs/math-atlas-brief-15.md` and this brief into the repo's `specs/` folder. Commit them, and withdraw the "spec unrecoverable" erratum in a corrections note.
- **The moved tag.** Findings-15 says the `brief-15` tag was moved once. State plainly in `decisions.md` whether it had already been pushed before it was moved. If it had, re-pushing it was a force update, which breaks the ground rules: record it as a rule breach, and don't move it again.
- Delete the stale untracked `data/threshold_atlas/worklist.json`.

## Part A: relabel what's already known to be wrong

In a new versioned outcomes file (don't edit Brief 15's), relabel all 22 orders_ratio families `refuted`, citing the families above. Formalise at least one witness in GAP: M_{2^14} = SmallGroup is out of library range, so construct it directly (for example as `ModularGroup`-style presentation ⟨a, b | a^(2^13), b², bab⁻¹ = a^(1 + 2^12)⟩), compute its element orders, and show the ratio exceeds 13/14 while it is non-abelian.

## Part B: the infinite-family stress test (freeze first)

**B1. Families (frozen).** For each remaining candidate, test against two kinds of family.

**Product families built from the candidate's own extremal and near-extremal groups X** (every group attaining c, and the 10 failing groups with the largest invariant values):
- X × C_p^k for p = 2, 3, 5;
- X × C_{p^k};
- X × C_m with m coprime to |X|;
- X × Y for small Y (the 20 smallest groups).

**Standard infinite series:**
- modular groups M_{p^k}; dihedral D_{2^k}; generalised quaternion Q_{2^k}; semidihedral SD_{2^k};
- extraspecial groups p^(1+2k) of both types; Heisenberg groups mod p;
- C_{p^k} ⋊ C_p;
- Frobenius groups C_p ⋊ C_q and (C_p)^k ⋊ C_q;
- S3 × C_{2^k}, A4 × C_{3^k};
- dihedral D_{2n} for all n, dicyclic groups.

**B2. Method.** For each (candidate, family):
1. **Property:** does the family's every member fail the candidate's conclusion P while satisfying its hypothesis H? If not for all members, find the sub-range where it does.
2. **Invariant:** compute the invariant along the family by a closed form where one exists. Most of these invariants have simple formulas on these families:
   - cp is multiplicative over direct products;
   - ψ′ is multiplicative over coprime direct products;
   - element orders of the standard series are explicit.

   Check each closed form against GAP at three or more members inside the library range before using it.
3. **Decision:** if the invariant exceeds c on some member satisfying H and failing P, the candidate is `refuted`. Record the smallest such member, and verify it **in GAP**: by SmallGroups ID if the order is in range, otherwise by explicit construction.
4. If the invariant's supremum along the family is ≤ c, record the supremum (this is evidence for the candidate, not proof).

**B3. Per-invariant lemma.** For each invariant, write down which product operations preserve or increase it. For example, cp(X × A) = cp(X) for abelian A; inv_ratio increases under × C2. Use these to explain each refutation family, so the findings say *why* an invariant is window-fragile, not just *that* it is.

## Part C: table checks against the recent classifications

1. **ψ′ ≥ 1/3 (Pálfy and Simonyi 2026):** encode their classification of all groups with ψ′ ≥ 1/3 as a list of families (read the paper directly; cite theorem numbers). For each ψ′ candidate with threshold c ≥ 1/3, check the property on every group in their list with ψ′ > c. The outcome is `implied` (true by their classification, with the argument) or `refuted` (a group in their list with ψ′ > c failing P, verified in GAP).
2. **ψ′ < 1/3:** check against Iorio and Trombetti (arXiv:2601.11253, January 2026) and Tărnăuceanu (arXiv:2612.03420, November 2026, and earlier ψ″ papers). Also run a fresh search for anything newer (record the date and terms).
3. **cp:** check candidates against Rusin (1979), Lescot (1995, 2001), Martínez (2023), and known bounds on commuting probability for p-groups of nilpotency class ≥ 3. In particular, decide **cp > 5/21 ⇒ class ≤ 2 for odd order** (extremal C7 ⋊ C3): Martínez gives nilpotency at this constant; check whether known class-3 p-group bounds (p ≥ 3) close the class question.
4. **nsub_ratio (Tărnăuceanu's normality degree) and the cyc/subs/z/ab ratios:** search again, and note that normality degrees are dense in [0, 1], so B2 is especially important here.

## Part D: proof sketches for the survivors (optional, time-boxed)

For each candidate still standing after B and C, spend at most 15 minutes on a **paper** proof sketch or a reduction to a known result, tagged `paper-only`. A sketch that reduces the candidate to a published theorem makes it `implied`. Don't claim a proof without the reduction written out.

## Part E: the expert sheet

Replace `conjecture/candidates_for_review.md` with **v2** (keep v1 in history):
- At most 10 entries, ranked.
- Each with:
  - the precise statement and hypothesis;
  - extremal groups (by name where possible, e.g. "C7 ⋊ C3");
  - the data it was tested on;
  - **which infinite families it survived, with their suprema**;
  - the literature checked, with dates;
  - any proof idea.
- Plain language, written for a group theorist, with no novelty claims.

Open with a one-paragraph summary of the method and the calibration result. Then a short list of the **families of false-but-data-surviving thresholds**, with their reasons: these are useful to anyone doing automated conjecturing.

## Part F: map comparison, rerun

Rerun Brief 15 Part E (linked vs unlinked candidate rates) on the relabelled outcomes, labelled as a rerun with the reason.

## Part G: push

Credential and large-file checks; tag `brief-16` and the freeze; push with no force (branches or tags); verify; record the final hash. Upload any new data to the HF dataset and update `data/MANIFEST.md`.

## Testing

- The freeze comes before any candidate evaluation.
- Every refutation witness reproduces in GAP (ID or construction), with its invariant value and property failure recomputed.
- Every closed form is checked against GAP on at least three in-library members.
- The expert sheet has at most 10 entries, each with family-stress results and dated literature checks, and no novelty wording.

## Definition of done

0. Housekeeping, specs committed, tag question answered.
1. orders_ratio relabelled with a GAP-verified witness.
2. Families frozen; every remaining candidate stress-tested.
3. Table checks done.
4. Expert sheet v2.
5. Map comparison rerun.
6. Pushed; dataset updated.

## Out of scope

- New invariants, properties or hypotheses
- Lean formalisation
- Posting anything anywhere
