import PsiQ2.SophieGermain.LowerBound.ChenCount1396
import PsiQ2.SophieGermain.LowerBound.ChenCount8

/-!
# Consistency of the count at `X^{13/96}` with the earlier counts (Brief 102, WS4)

* `chenCount1396_le_chenCount8`: for `X ⩾ 1`, the count at `X^{13/96}` is at most the count
  at `X^{1/8}`, since `X^{1/8} ⩽ X^{13/96}`;
* `chenCount1396_chain`: the full chain
  `chenCount1396 ⩽ chenCount8 ⩽ chenCountExp2 ⩽ chenCountExp ⩽ chenCountRough ⩽ chenCount`
  (factor sizes `X^{13/96} ⩾ X^{1/8} ⩾ X^{103/1000} ⩾ X^{51/500} ⩾ X^{1/10}`, then none);
* `chenCount8_lower_of_1396`: `chenCount8_lower`'s statement re-derived from
  `chenCount1396_lower` (the same constant `K`);
* `exists_prime_almostPrime_two_mul_add_one_of_chenCount1396`: the infinitude endpoint of
  Brief 90 re-derived from `chenCount1396_lower`.

The earlier theorems are kept unchanged. No premises anywhere in this file. Nothing here
concerns `2p + 1` prime.
-/

namespace PsiQ2.ChenChain1396

open Finset Real PsiQ2.MertensTwoSided PsiQ2.ChenCount PsiQ2.ChenCountExponent
  PsiQ2.ChenCountExponent2 PsiQ2.ChenCount8 PsiQ2.ChenCount1396

/-- For `X ⩾ 1`, `chenCount1396 X ⩽ chenCount8 X`: a prime factor at least `X^{13/96}` is at
least `X^{1/8}`. -/
theorem chenCount1396_le_chenCount8 {X : ℕ} (hX : 1 ≤ X) : chenCount1396 X ≤ chenCount8 X := by
  classical
  unfold chenCount1396 chenCount8
  apply card_le_card
  intro p hp
  simp only [mem_filter] at hp ⊢
  refine ⟨hp.1, hp.2.1, hp.2.2.1, fun r hr hrd => le_trans ?_ (hp.2.2.2 r hr hrd)⟩
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX) (by norm_num)

/-- **The chain of inclusions**, for `X ⩾ 1`:
`chenCount1396 ⩽ chenCount8 ⩽ chenCountExp2 ⩽ chenCountExp ⩽ chenCountRough ⩽ chenCount`. -/
theorem chenCount1396_chain {X : ℕ} (hX : 1 ≤ X) :
    chenCount1396 X ≤ chenCount8 X ∧ chenCount8 X ≤ chenCountExp2 X ∧
      chenCountExp2 X ≤ chenCountExp X ∧ chenCountExp X ≤ chenCountRough X ∧
        chenCountRough X ≤ chenCount X :=
  ⟨chenCount1396_le_chenCount8 hX, chenCount8_chain hX⟩

/-- Transfer of a lower bound along `chenCount1396 ⩽ f` (for `X ⩾ 1`). -/
theorem lower_of_1396 {f : ℕ → ℕ} (hf : ∀ X : ℕ, 1 ≤ X → chenCount1396 X ≤ f X) :
    ∃ X₀ : ℕ, ∀ X ≥ X₀,
      vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) /
        Real.log X ^ 2 ≤ f X := by
  obtain ⟨X₀, h⟩ := chenCount1396_lower_named
  exact ⟨max X₀ 1, fun X hX => le_trans (h X (le_trans (le_max_left _ _) hX))
    (by exact_mod_cast hf X (le_trans (le_max_right _ _) hX))⟩

/-- `chenCount8_lower`'s statement (Brief 100, `X^{1/8}`), re-derived from
`chenCount1396_lower` with the same constant `K`. Brief 100's theorem is kept unchanged. No
premises. -/
theorem chenCount8_lower_of_1396 : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) / Real.log X ^ 2 ≤
      chenCount8 X :=
  lower_of_1396 fun _ hX => chenCount1396_le_chenCount8 hX

/-- `chenCount` (no size condition) with constant `K`, from `chenCount1396_lower` through the
chain. No premises. -/
theorem chenCount_plain_lower_of_1396 : ∃ X₀ : ℕ, ∀ X ≥ X₀,
    vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) / Real.log X ^ 2 ≤
      chenCount X := by
  refine lower_of_1396 fun _ hX => ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := chenCount1396_chain hX
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- **Consistency**: the infinitude endpoint `exists_prime_almostPrime_two_mul_add_one`
(Brief 90), re-derived from `chenCount1396_lower`; the Brief 90 theorem is kept unchanged. -/
theorem exists_prime_almostPrime_two_mul_add_one_of_chenCount1396 :
    ∀ P₀ : ℕ, ∃ p, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) := by
  intro P₀
  obtain ⟨X₀, h⟩ := chenCount1396_lower_named
  set X := max X₀ (P₀ + 2) with hXdef
  have hb := h X (le_max_left _ _)
  have hX2 : (2 : ℝ) ≤ X := by
    have : 2 ≤ X := le_trans (by omega) (le_max_right _ _)
    exact_mod_cast this
  have hL : 0 < Real.log X := Real.log_pos (by linarith)
  have hpos : 0 < vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * (X : ℝ) /
      Real.log X ^ 2 := by
    have := vConst_pos
    exact div_pos (by positivity) (pow_pos hL 2)
  have hc : 0 < chenCount1396 X := by exact_mod_cast lt_of_lt_of_le hpos hb
  classical
  rw [chenCount1396_eq] at hc
  obtain ⟨p, hp⟩ := card_pos.mp hc
  simp only [mem_filter, mem_Ioc] at hp
  exact ⟨p, by omega, hp.2.1, hp.2.2.1⟩

end PsiQ2.ChenChain1396
