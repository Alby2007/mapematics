# Brief 16 independent scoring results

Reviewer: Claude Opus 5.5 (a different model from the one that did the work; not a human mathematician). Scored on 2026-12-18 against `holdout/brief-16-expectations.md`. Repo state: `5e300c7` (tags `brief-16`, `brief-16-freeze-families`).

## Headline

A solid filtering brief:
- **Freeze order is right.**
- **The orders_ratio refutations are verified in GAP,** including M_{2^14} at order 16,384, S3 × C_8192 and S4 × C_128.
- **The per-invariant structure is now explained, not just observed.**
  - cp, z_ratio and ab_ratio are exactly invariant under abelian direct factors, so product families can't refute them.
  - The squarefree/cubefree orders_ratio rows are protected because coprime products preserve the ratio.
- **The Brief 15 tag breach is admitted plainly.** The tag was force-updated after being pushed, and it is recorded.

The expert sheet is down to 8 entries. But the literature check still has a gap. **An exact-constant search finds a 2019 paper with candidate 5's exact constant and extremal group.** So before anything goes to a mathematician, every entry needs one more pass: searching the exact fraction and the extremal group's name.

## Entry-by-entry

| # | statement | reviewer view |
|---|---|---|
| 1 | odd order: cp > 5/21 ⇒ class ≤ 2 (extremal C7 ⋊ C3) | **plausible, worth an expert.** Martínez gives nilpotency at 5/21. For nilpotent G, cp is the product over Sylows, so the question is whether a p-group (p ≥ 3) of class ≥ 3 can have cp > 5/21. Exhaustive odd-order data up to 2000 (including all groups of order 3^5, 3^6, 5^4) supports it. Likely answerable from known p-group class bounds, but no citation located yet |
| 2 | ψ′ > 99/301 ⇒ metabelian | 99/301 ≈ 0.329, just under the Pálfy–Simonyi 1/3 range. Exact-constant search found nothing direct. **Keep**, but check HLM's papers on groups of order 2m with m odd and the 2018 solvability criteria |
| 3 | squarefree order: orders_ratio > 3/4 ⇒ cyclic | **probably elementary:** squarefree-order groups are metacyclic (Hölder: C_m ⋊ C_n, gcd(m, n) = 1) with explicit element orders. Try a direct proof before sending |
| 4 | nsub_ratio > 13/16 ⇒ nilpotent | keep; normality-degree literature (Tărnăuceanu) has no threshold theorem located. Family suprema reach 0.95 of the threshold, so stress-test more families first |
| 5 | odd order: ψ′ > 85/301 ⇒ nilpotent (extremal C7 ⋊ C3) | **largely known.** Herzog, Longobardi and Maj, *Sums of element orders in groups of odd order* (arXiv:1905.12291, 2019), Theorem A: for non-cyclic G of odd order n = qm with q the smallest prime and (m, q) = 1, q = 3 gives ψ′ ≤ 85/301, with equality iff G = (C7 ⋊ C3) × C_{m1}. The q > 3 case gives a smaller bound. So the statement (even with "cyclic" in place of "nilpotent") is **known whenever the smallest prime divides \|G\| exactly once**. Only the case q² ∣ \|G\| is open. The entry must cite this paper and narrow itself to that case |
| 6 | p-group: cp > 5/32 ⇒ metabelian | keep; p-groups of derived length 3 are large (order ≥ 2^7 for p = 2), and commuting-probability bounds for them may exist in the Bogomolov-multiplier literature (Jezernik and Moravec discuss cp thresholds for p-groups). Check |
| 7 | cubefree order: inv_ratio > 3/11 ⇒ supersolvable | keep; cubefree blocks the scaling family. Plausibly elementary via the structure of cubefree groups with many involutions |
| 8 | z_ratio > 1/12 ⇒ metabelian | **probably elementary.** \|G : Z(G)\| < 12 forces G/Z to be one of a few small groups. For D8 the class is ≤ 3, hence metabelian. For S3 and other cyclic-derived quotients, G′ is cyclic modulo a central subgroup, hence abelian. The sharp example is SL(2,3) (\|Z\| = 2, \|G : Z\| = 12, derived length 3). Write the case check out before sending |

**Expected after one more pass:**
- 5 narrows to an open sub-case;
- 3 and 8 become `implied` with short proofs;
- 1, 2, 4, 6 and 7 remain for an expert: about **4 or 5 statements**.

That matches my holdout prediction (0 to 5).

## Holdout predictions

| prediction | result |
|---|---|
| orders_ratio refuted (revealed) | yes, GAP-verified |
| cp candidates survive product stress structurally | **yes**, explained |
| cp > 5/21 ⇒ class ≤ 2 likely implied | still open on the sheet; not resolved either way |
| ψ′ ≥ 1/3 entries decided by Pálfy–Simonyi | **yes** (15/43 rows implied) |
| nsub some refuted | no: no nsub refutation in the window (suprema 0.57 to 0.95 of the threshold) |
| z/ab ratios implied by elementary arguments | partly: ab_ratio > 1/4 ⇒ supersolvable proved; z_ratio 1/12 left as candidate (looks elementary) |
| 0 to 5 entries | 8 on the sheet, about 4 or 5 after the exact-constant pass |

## Recommendation

One last short step (no new brief needed):
1. Exact-constant and extremal-name searches for every entry.
2. Write out the short proofs for 3 and 8.
3. Narrow 5 to the case q² ∣ |G|.

Then the sheet is ready for a group theorist. The natural people to ask are the authors already in the reference list. Alby should send it himself, framed as questions, with the data and the method attached.
