import PsiQ2.SophieGermain.LowerBound.ChenCount748
import PsiQ2.SophieGermain.LowerBound.ChenChain1394

/-!
# Consistency of the count at `X^{7 / 48}` with the earlier counts (Brief 116)

**Generated** by `tools/chen_exponent/grids116.py` (`emit 748`).

* `chenCount748_le_chenCount1394`: for `X ⩾ 1`, the count at `X^{7 / 48}` is at most the
  count at `X^{13/94}`, since `X^{13/94} ⩽ X^{7 / 48}`;
* `chenCount748_chain`: the full chain of inclusions down to `chenCount`;
* `lower_of_748`: transfer of a lower bound along `chenCount748 ⩽ f`;
* `chenCount1394_lower_of_748`: `chenCount1394_lower`'s statement (`X^{13/94}`, constant `K`) is not recovered from it: the constant here is `(21/100)·K`; what is re-derived is the count with that smaller constant;
* `exists_prime_almostPrime_two_mul_add_one_of_chenCount748`: the infinitude endpoint of
  Brief 90 re-derived from `chenCount748_lower`.

The earlier theorems are kept unchanged. No premises anywhere in this file. Nothing here
concerns `2p + 1` prime.
-/

namespace PsiQ2.ChenChain748

open Finset Real PsiQ2.MertensTwoSided PsiQ2.ChenCount PsiQ2.ChenCountExponent
  PsiQ2.ChenCountExponent2 PsiQ2.ChenCount8 PsiQ2.ChenCount1396 PsiQ2.ChenCount1394 PsiQ2.ChenCount748

/-- For `X ⩾ 1`, `chenCount748 X ⩽ chenCount1394 X`: a prime factor at least `X^{7 / 48}` is
at least `X^{13/94}`. -/
theorem chenCount748_le_chenCount1394 {X : ℕ} (hX : 1 ≤ X) :
    chenCount748 X ≤ chenCount1394 X := by
  classical
  unfold chenCount748 chenCount1394
  apply card_le_card
  intro p hp
  simp only [mem_filter] at hp ⊢
  refine ⟨hp.1, hp.2.1, hp.2.2.1, fun r hr hrd => le_trans ?_ (hp.2.2.2 r hr hrd)⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by norm_num)

/-- **The chain of inclusions**, for `X ⩾ 1`: `chenCount748 ⩽ chenCount1394 ⩽ …`. -/
theorem chenCount748_chain {X : ℕ} (hX : 1 ≤ X) :
    chenCount748 X ≤ chenCount1394 X ∧ chenCount1394 X ≤ chenCount1396 X ∧ chenCount1396 X ≤ chenCount8 X ∧
      chenCount8 X ≤ chenCountExp2 X ∧ chenCountExp2 X ≤ chenCountExp X ∧
        chenCountExp X ≤ chenCountRough X ∧ chenCountRough X ≤ chenCount X :=
  ⟨chenCount748_le_chenCount1394 hX, ChenChain1394.chenCount1394_chain hX⟩

/-- Transfer of a lower bound along `chenCount748 ⩽ f` (for `X ⩾ 1`), at the constant of
`chenCount748_lower`. -/
theorem lower_of_748 {f : ℕ → ℕ} (hf : ∀ X : ℕ, 1 ≤ X → chenCount748 X ≤ f X) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      21 / 100 * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) * (X : ℝ) /
        Real.log X ^ 2 ≤ f X := by
  obtain ⟨X₀, h⟩ := chenCount748_lower_named
  exact ⟨max X₀ 1, fun X hX => le_trans (h X (le_trans (le_max_left _ _) hX))
    (by exact_mod_cast hf X (le_trans (le_max_right _ _) hX))⟩

/-- `chenCount1394_lower`'s statement (`X^{13/94}`, constant `K`) is not recovered from it: the constant here is `(21/100)·K`; what is re-derived is the count with that smaller constant, from `chenCount748_lower`. The earlier
theorem is kept unchanged. No premises. -/
theorem chenCount1394_lower_of_748 : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    21 / 100 * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) * (X : ℝ) /
      Real.log X ^ 2 ≤ chenCount1394 X :=
  lower_of_748 fun _ hX => chenCount748_le_chenCount1394 hX

/-- **Consistency**: the infinitude endpoint `exists_prime_almostPrime_two_mul_add_one`
(Brief 90), re-derived from `chenCount748_lower`; the Brief 90 theorem is kept unchanged. -/
theorem exists_prime_almostPrime_two_mul_add_one_of_chenCount748 :
    ∀ P₀ : ℕ, ∃ p, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) := by
  intro P₀
  obtain ⟨X₀, h⟩ := chenCount748_lower_named
  set X := max X₀ (P₀ + 2) with hXdef
  have hb := h X (le_max_left _ _)
  have hX2 : (2 : ℝ) ≤ X := by
    have : 2 ≤ X := le_trans (by omega) (le_max_right _ _)
    exact_mod_cast this
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hpos : 0 < 21 / 100 * (vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) * (X : ℝ) /
      Real.log X ^ 2 := by
    have := vConst_pos
    exact div_pos (by positivity) (pow_pos hL 2)
  have hc : 0 < chenCount748 X := by exact_mod_cast lt_of_lt_of_le hpos hb
  classical
  rw [chenCount748_eq] at hc
  obtain ⟨p, hp⟩ := card_pos.mp hc
  simp only [mem_filter, mem_Ioc] at hp
  exact ⟨p, by omega, hp.2.1, hp.2.2.1⟩

end PsiQ2.ChenChain748
