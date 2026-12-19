# Brief 27: independent scoring results

Scored 2026-12-19 against `holdout/brief-27-expectations.md`.
Tag `brief-27` = `ea464f9d5cee00a50fe490a6823c966072606c09` (= master). `brief-26` = `2d3b833`, unmoved.

## What I checked myself

- Fresh fetch and checkout. History is linear from brief-26.
- Lean diff: 10 files, +20773, **0 deletions**.
- Independent rebuild: `lake build PsiQ2 PsiQ2.Blueprint` succeeded (7812 jobs). `check.sh` passes, with six fingerprint baselines.
- Forbidden-token grep outside Blueprint: nothing.
- `#check` and `#print` of the endpoints and definitions run by me. `#print axioms` on `generalQ_sharp_explicit_of_le_1000`, `configMax_gt_threshold_iff`, `familyB_wins_iff_all_index` and `familyA_ne_familyB_of_phi10_prime`: standard three only.
- `phi10Nat x = x⁴ − x³ + x² − x + 1`. The natural-number subtraction does not truncate (left-associated, each step non-negative).
- Paper at the tag is the reviewer's version (T0).

## Endpoints as built

- `sg_pair_beats_j_ge_two`: Sophie Germain ℓ with q < ℓ ≤ 2q − 3, any L > q prime, j ≥ 2, 2Lj + 1 prime ⟹ S(L, 2Lj + 1) < S(ℓ, 2ℓ + 1). As specified.
- `sg_pair_gt_familyA_of_le` (k ≥ 2, 3k ≤ q) and `sg_pair_lt_familyA_of_ge` (k ≥ 2, 4k³ ≤ q): uniform in k, no case split. `familyB_wins_iff_all_index` is under q ≥ 4k³ and SGConditionStrict.
- `familyA_ne_sg_pair`: no link between ℓ and q is required; ℓ ≥ 5. `familyA_ne_familyB_of_phi10_prime` does not even need ℓ ∣ p′ − 1 (stronger than asked).
- `unique_maximiser_of_sgConditionStrict`: uniqueness among **all** configurations (every family-A prime and every family-B pair). Correct strength.
- `configMax_gt_threshold_iff`: q prime, q ≥ 11 ⟹ (T(q) < c ↔ NT q). `NT` includes both (q + 2).Prime and (4q + 9).Prime.
- `generalQ_sharp_of_threshold`: the group theory with one numerical hypothesis.
- `generalQ_sharp_explicit_of_le_1000`: unconditional, single explicit extremal family, 11 ≤ q ≤ 1000.

## Correction from Devin (reviewer error)

The brief described the family-B extremal groups as H × C_m with H = (C_{2ℓ₁+1} ⋊ C_{ℓ₁}) × C_{q²} and (m, |H|) = 1. That is wrong: the power of q is not fixed at 2. For example, with q = 11, (C₄₇ ⋊ C₂₃) × C_{11³} is in scope and extremal. Devin's `IsPrimePrimeQExtremalAt` uses (C_p ⋊ C_ℓ) × C_m with (m, ℓp) = 1 and q² ∣ m, which is correct. The Brief 25 Lean predicate `IsPrimePrimeExtremalAt` was already right; only the reviewer's prose (brief and paper Theorem 8) had the error. **Paper fixed** in this round.

## Scores

| Item | Prediction | Result |
|---|---|---|
| P1 j = 1 dominance + two candidates | done | Done |
| P1 strict certificates to 1000 | done | Done |
| P2 sufficiency, all k | done | Done |
| P2 necessity, all k | done | Done |
| P2 exact all-k iff | done | Done |
| P3 route 1 (3-adic) | done | Done |
| P3 route 2 (Φ₁₀) | done | Done; plus data: applies to 91.34% of q < 10⁶ |
| P3 unique maximiser + explicit theorem | done | Done, with the corrected shape |
| P3 full cross-family no-tie | not proved | Not proved (stated honestly) |
| P4 threshold ⟹ sharp | done | Done |
| P4 T < c ⟺ NT | done | Done |
| P4 infinitude from ∀ NT | done | Done |
| frontiers.md | check wording | Good. One phrase, "the sharp theorem is available exactly under this numerical condition", means the *method*, not the theorem; minor. The caveat about the 2q − 1 corner was omitted (Devin flagged this himself). |

## Failure modes

1. P1 without the 2q − 3 bound or claimed for all q: no.
2. P2 bounded k or case split: no.
3. Parity slip: no (necessity at kq − 2k² + 3).
4. Route 2 missing P ∤ p − 1: no.
5. Uniqueness too weak: no; it is uniqueness among all configurations.
6. NT clause incomplete or q ≥ 11 missing: no.
7. Overclaiming in frontiers.md: no (minor phrasing only).
8. Old edits, paper edits, "new" wording: none.

## Verdict

Every item that was predicted done is done; full cross-family ties remain open, as predicted. Devin also caught and corrected a reviewer error in the extremal shape. The project now has a clean separation: the group theory is complete (one numerical hypothesis), the hypothesis is exactly NT, NT for all q implies infinitely many Sophie Germain primes, and everything is unconditional for q ≤ 1000 in Lean.
