# Math Atlas, Brief 16b: Final checks on the expert sheet (short task)

## Why

The review of Brief 16 (`review/independent_scoring/brief-16-scoring-results.md`) found that an **exact-constant search** turns up literature the earlier checks missed. Entry 5's constant 85/301, with extremal C7 ⋊ C3, is Theorem A of Herzog, Longobardi and Maj, *Sums of element orders in groups of odd order* (arXiv:1905.12291, 2019). It also found that entries 3 and 8 look provable in a few lines. This task finishes the sheet so it can go to a group theorist.

## Ground rules

Same as Brief 16:
- never modify earlier outputs;
- **never move a pushed tag**, never force-push;
- no novelty claims;
- no posting anywhere;
- commit `review/independent_scoring/brief-16-scoring-results.md` as it is first.

## Tasks

**1. Exact-constant and extremal-name searches, for all 8 entries.** For each, search arXiv, Google Scholar and MathOverflow for:
- the exact fraction in several forms (e.g. "85/301", its decimal to 4 places, and the expression as ψ(X)/ψ(C_n) or k(X)/|X|);
- the extremal group's name together with the invariant (e.g. "C7 ⋊ C3" "commuting probability", "SL(2,3)" "center").

Record terms, dates and the closest hits in `conjecture/literature_pass_16b.md`.

**2. Entry 5: narrow it.**
- Cite HLM 2019 Theorem A. For non-cyclic G of odd order n = qm with q the smallest prime and (m, q) = 1, it gives ψ′ ≤ 85/301 when q = 3, with equality iff G = (C7 ⋊ C3) × C_m1, and a smaller bound when q > 3.
- So entry 5 is `known` whenever the smallest prime divides |G| exactly once. Restate the remaining open part as: *odd order, q² ∣ |G| for the smallest prime q, ψ′ > 85/301 ⇒ nilpotent*.
- Check whether HLM or anyone since covers that case, and whether the data has any groups in that case close to the threshold (report the top 10).

**3. Entry 8: write the proof** (`z_ratio > 1/12 ⇒ metabelian`). Suggested route:
- |G : Z(G)| < 12, so G/Z(G) is a group of order at most 11 that occurs as a central quotient (is capable).
- If G/Z is abelian, G has class ≤ 2, so it is metabelian.
- The non-abelian groups of order ≤ 11 are S3, D8, Q8 and D10. Q8 is not capable.
  - **G/Z ≅ D8:** G has class ≤ 3, and G″ = [γ₂, γ₂] ≤ γ₄ = 1.
  - **G/Z ≅ S3 or D10:** (G/Z)′ is cyclic, so G′/(G′ ∩ Z) is cyclic with G′ ∩ Z central in G′, hence G′ is abelian.
- Sharpness: SL(2,3) has |Z| = 2, |G : Z| = 12 and derived length 3.

Write it out in full, check each step, and verify the case list in GAP (every group of order ≤ 2000 in the data with |G : Z| ≤ 11 is metabelian). Tag `implied` (elementary), with the proof in `conjecture/proofs_16b.md`.

**4. Entry 3: write the proof** (squarefree order, `orders_ratio > 3/4 ⇒ cyclic`). Suggested route:
- A group of squarefree order is metacyclic (Hölder): G ≅ C_m ⋊ C_n with gcd(m, n) = 1.
- If G is not cyclic, some prime q ∣ n acts non-trivially on some C_p ≤ C_m. All Sylow q-subgroups are conjugate and C_p is normal, so no element of order q centralises C_p. Hence there's no element of order pq, and no element of any order divisible by pq.
- τ(|G|) = 2^k, and exactly 2^(k−2) = τ/4 divisors are divisible by pq. So orders_ratio ≤ 3/4.
- Sharp at S3 × C_m (m coprime to 6).

Write it out, check it, and GAP-verify on all squarefree groups in the data. Tag `implied` (elementary).

**5. Entries 1, 2, 4, 6, 7: targeted checks.**
- **1** (odd order, cp > 5/21 ⇒ class ≤ 2): look for upper bounds on commuting probability for p-groups of nilpotency class ≥ 3 with p odd. Note that cp is multiplicative over the Sylow subgroups of a nilpotent group. If a known bound below 5/21 exists, write the reduction and mark it `implied`.
- **2** (ψ′ > 99/301 ⇒ metabelian): check HLM, *Sums of element orders in groups of order 2m with m odd*, and HLM 2018, *Two new criteria for solvability*.
- **6** (p-group, cp > 5/32 ⇒ metabelian): check Jezernik and Moravec (cp thresholds for p-groups; arXiv:1307.6533) and anything on the commuting probability of p-groups of derived length 3.
- **4 and 7:** the exact-constant searches from task 1, plus the normality-degree literature (Tărnăuceanu).

**6. Expert sheet v3.** `conjecture/candidates_for_review_v3.md`:
- the surviving entries only, each with its narrowed statement, extremal groups by name, data, family-stress suprema, and every search from task 1;
- an appendix with the proofs of 3 and 8, and the HLM 2019 resolution of most of 5, labelled as known or elementary;
- keep it short, so a busy group theorist can read it in ten minutes.

**7. Push.** Tests for the two GAP verifications, credential scan, tag `brief-16b`, push without force, verify.

## Done when

- `literature_pass_16b.md`, `proofs_16b.md` and `candidates_for_review_v3.md` are committed;
- entry 5 is narrowed, entries 3 and 8 are proved or honestly left open;
- pushed with the tag.
