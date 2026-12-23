import PsiQ2.SophieGermain.LowerBound.SmallConductor

/-!
# A Bombieri–Vinogradov bound for window convolutions (Brief 76, WS1)

For a window convolution `c = 1_{[Y₁, Y]}·(α ∗ β)` with `|α|, |β| ⩽ 1` and `α`
supported in `[K₀, K₁]`, this module bounds
`Σ_{q ⩽ Q} |Δ(c; Y, q, 1)|`, the discrepancy of `c` in the class `1`, summed over
the moduli, along the route of Koukoulopoulos (GSM 203, chapter 26) already in
the library:

- the character expansion with the principal character removed exactly, and
  the primitive reduction (Brief 65, `BVAssembly`);
- the regrouping `φ(dl) ⩾ φ(d)φ(l)` and `Σ_{l ⩽ Q} 1/φ(l) ⩽ e(1 + log Q)`
  (Briefs 54 and 65);
- at conductors `d ⩽ L`, a hypothesis on `β` alone: the sums of `β·ξ` over the
  windows `Y₁ ⩽ kn ⩽ Y`, `(n, l) = 1`, are at most `κY/k + λ` for every
  non-principal `ξ (mod d)`;
- at conductors `d > L`, the corrected type-II estimate
  (`typeIICharacterSum_holds_QsqrtM`, constant `150`, Theorem 24 of the paper),
  applied on dyadic blocks of `k` and dyadic shells of `d`.

The small-conductor hypothesis is a hypothesis of the theorem, not an
obligation. **Everything here is unconditional**: finite algebra, character
orthogonality and explicit inequalities. Nothing about primes follows from it
without an input such as Siegel–Walfisz for `β`, which `SwitchedBV.lean`
supplies conditionally.
-/

namespace PsiQ2

open Finset

namespace ConvolutionBV

open Vaughan TypeI BVAssembly SmallConductor

attribute [local instance] Classical.propDecidable

/-! ### Definitions -/

/-- The window convolution `c(m) = 1_{[Y₁, Y]}(m)·(α ∗ β)(m)`. -/
noncomputable def windowConv (α β : ℕ → ℂ) (Y₁ Y m : ℕ) : ℂ :=
  if Y₁ ≤ m ∧ m ≤ Y then dirichletConvC α β m else 0

/-- The inner sum of `β·ξ` over `Y₁ ⩽ kn ⩽ Y` with `(n, l) = 1`. -/
noncomputable def betaWindowSum (β : ℕ → ℂ) {d : ℕ} (ξ : DirichletCharacter ℂ d)
    (Y₁ Y k l : ℕ) : ℂ :=
  ∑ n ∈ (range (Y + 1)).filter (fun n => Y₁ ≤ k * n ∧ k * n ≤ Y ∧ Nat.Coprime n l),
    β n * ξ (n : ZMod d)

/-- The dyadic block `⌈log₂ k⌉ = b + 1` of `α`, restricted to `(k, l) = 1`. -/
noncomputable def fBlock (α : ℕ → ℂ) (l b k : ℕ) : ℂ :=
  if Nat.clog 2 k = b + 1 then α k * coprimeInd l k else 0

/-- `β` restricted to `(n, l) = 1` and cut at `N`. -/
noncomputable def gBlock (β : ℕ → ℂ) (l N n : ℕ) : ℂ :=
  if n ≤ N then β n * coprimeInd l n else 0

/-- The primitive sum `P(d, l) = Σ*_{ξ (mod d)} |Σ_{m ⩽ Y, (m,l)=1} c(m)ξ(m)|` for
`d ≠ 1`, and `0` at `d = 1`, where only the principal character lives. -/
noncomputable def primSum (c : ℕ → ℂ) (Y d l : ℕ) : ℝ :=
  if d = 1 then 0 else
    ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun ξ => ξ.IsPrimitive),
      ‖restrictedTwistedSum d Y c ξ l‖

theorem primSum_nonneg (c : ℕ → ℂ) (Y d l : ℕ) : 0 ≤ primSum c Y d l := by
  unfold primSum
  split_ifs
  · exact le_rfl
  · exact sum_nonneg fun _ _ => norm_nonneg _

theorem windowConv_zero (α β : ℕ → ℂ) {Y₁ : ℕ} (hY₁ : 1 ≤ Y₁) (Y : ℕ) :
    windowConv α β Y₁ Y 0 = 0 := by
  unfold windowConv
  rw [ite_eq_right (by omega)]

/-! ### Exchanging a divisor sum -/

/-- `Σ_{m ⩽ Y} Σ_{k ∣ m} G(k, m/k) = Σ_{k ⩽ Y} Σ_{n ⩽ Y, 0 < kn ⩽ Y} G(k, n)`. -/
theorem sum_range_sum_divisors_eq (Y : ℕ) (G : ℕ → ℕ → ℂ) :
    ∑ m ∈ range (Y + 1), ∑ k ∈ m.divisors, G k (m / k) =
      ∑ k ∈ range (Y + 1),
        ∑ n ∈ (range (Y + 1)).filter (fun n => 0 < k * n ∧ k * n ≤ Y), G k n := by
  set S := (range (Y + 1) ×ˢ range (Y + 1)).filter
    (fun p : ℕ × ℕ => 0 < p.1 * p.2 ∧ p.1 * p.2 ≤ Y) with hS
  have hR : ∑ k ∈ range (Y + 1),
      ∑ n ∈ (range (Y + 1)).filter (fun n => 0 < k * n ∧ k * n ≤ Y), G k n =
        ∑ p ∈ S, G p.1 p.2 := by
    rw [hS, sum_filter, sum_product]
    apply sum_congr rfl
    intro k _
    rw [sum_filter]
  rw [hR]
  have hmaps : ∀ p ∈ S, p.1 * p.2 ∈ range (Y + 1) := by
    intro p hp
    have := (mem_filter.mp hp).2
    exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to hmaps]
  apply sum_congr rfl
  intro m hm
  rw [← Nat.sum_divisorsAntidiagonal (fun a b => G a b)]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [hS, mem_filter, mem_product, mem_range, Nat.mem_divisorsAntidiagonal]
  have hmY : m ≤ Y := Nat.lt_succ_iff.mp (mem_range.mp hm)
  constructor
  · intro h
    obtain ⟨hpm, hm0⟩ := h
    have hm0' : 0 < m := Nat.pos_of_ne_zero hm0
    have h1 : p.1 ≤ m := Nat.le_of_dvd hm0' ⟨p.2, hpm.symm⟩
    have h2 : p.2 ≤ m := Nat.le_of_dvd hm0' ⟨p.1, by rw [← hpm, mul_comm]⟩
    exact ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, hpm⟩
  · intro h
    obtain ⟨⟨_, hpos, _⟩, hpm⟩ := h
    exact ⟨hpm, by omega⟩

/-! ### The small-conductor factorisation -/

/-- The twisted sum of `1_{[Y₁,Y]}·(α ∗ β)` restricted to `(m, l) = 1` factors through
`α` and the inner window sums of `β`. Exact finite algebra. -/
theorem restrictedTwistedSum_windowConv_eq (α β : ℕ → ℂ) {d : ℕ} (ξ : DirichletCharacter ℂ d)
    (Y₁ Y l : ℕ) (hY₁ : 1 ≤ Y₁) :
    restrictedTwistedSum d Y (windowConv α β Y₁ Y) ξ l =
      ∑ k ∈ range (Y + 1), (α k * coprimeInd l k * ξ (k : ZMod d)) *
        betaWindowSum β ξ Y₁ Y k l := by
  rw [restrictedTwistedSum_eq_plain]
  have hstep : ∀ m ∈ range (Y + 1),
      (windowConv α β Y₁ Y m * coprimeInd l m) * ξ (m : ZMod d) =
        ∑ k ∈ m.divisors, (fun k n => if Y₁ ≤ k * n then
          (α k * coprimeInd l k * ξ (k : ZMod d)) * (β n * coprimeInd l n * ξ (n : ZMod d))
          else 0) k (m / k) := by
    intro m hm
    have hmY : m ≤ Y := Nat.lt_succ_iff.mp (mem_range.mp hm)
    unfold windowConv
    by_cases hY : Y₁ ≤ m
    · rw [ite_eq_left ⟨hY, hmY⟩]
      unfold dirichletConvC
      rw [sum_mul, sum_mul]
      apply sum_congr rfl
      intro k hk
      have hkm : k ∣ m := Nat.dvd_of_mem_divisors hk
      have hmk : k * (m / k) = m := Nat.mul_div_cancel' hkm
      dsimp only
      rw [hmk, ite_eq_left hY, ← coprimeInd_mul_of_mem_divisors hk]
      have hξ : ξ (m : ZMod d) = ξ (k : ZMod d) * ξ ((m / k : ℕ) : ZMod d) := by
        rw [← map_mul, ← Nat.cast_mul, hmk]
      rw [hξ]
      ring
    · rw [ite_eq_right (fun h => hY h.1), zero_mul, zero_mul]
      symm
      apply sum_eq_zero
      intro k hk
      have hmk : k * (m / k) = m := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hk)
      dsimp only
      rw [hmk, ite_eq_right hY]
  rw [sum_congr rfl hstep]
  refine (sum_range_sum_divisors_eq Y (fun k n => if Y₁ ≤ k * n then
    α k * coprimeInd l k * ξ (k : ZMod d) * (β n * coprimeInd l n * ξ (n : ZMod d)) else 0)).trans ?_
  apply sum_congr rfl
  intro k _
  unfold betaWindowSum
  rw [mul_sum, sum_filter, sum_filter]
  apply sum_congr rfl
  intro n _
  by_cases h1 : Y₁ ≤ k * n ∧ k * n ≤ Y ∧ Nat.Coprime n l
  · obtain ⟨ha, hb, hc⟩ := h1
    rw [ite_eq_left ⟨by omega, hb⟩, ite_eq_left ha, ite_eq_left ⟨ha, hb, hc⟩]
    unfold coprimeInd
    rw [ite_eq_left hc]
    ring
  · by_cases h2 : 0 < k * n ∧ k * n ≤ Y
    · rw [ite_eq_left h2, ite_eq_right h1]
      by_cases ha : Y₁ ≤ k * n
      · rw [ite_eq_left ha]
        have hc : ¬ Nat.Coprime n l := fun hc => h1 ⟨ha, h2.2, hc⟩
        unfold coprimeInd
        rw [ite_eq_right hc]
        ring
      · rw [ite_eq_right ha]
    · rw [ite_eq_right h2, ite_eq_right h1]

/-! ### The dyadic block decomposition -/

/-- For `k ⩾ 2`, `2^{⌈log₂ k⌉ − 1} < k ⩽ 2^{⌈log₂ k⌉}`. -/
theorem clog_bounds {k b : ℕ} (hb : Nat.clog 2 k = b + 1) : 2 ^ b < k ∧ k ≤ 2 ^ (b + 1) := by
  have hk : 1 < k := by
    by_contra h
    rw [Nat.clog_of_right_le_one (by omega)] at hb
    omega
  constructor
  · have h := Nat.pow_pred_clog_lt_self 2 hk
    rw [hb] at h
    simpa using h
  · have h := Nat.le_pow_clog (by norm_num : 1 < 2) k
    rw [hb] at h
    exact h

/-- **The block decomposition** — for `1 ⩽ m ⩽ Y` and `α` vanishing below `2`,
`(α ∗ β)(m)·1_{(m,l)=1} = Σ_{b < ⌈log₂ Y⌉} (f_b ∗ g_b)(m)` with
`g_b` cut at `⌊Y/2^b⌋`; the cut never removes a term. -/
theorem conv_coprimeInd_eq_sum_blocks (α β : ℕ → ℂ) (hα2 : ∀ k, α k ≠ 0 → 2 ≤ k)
    (Y l m : ℕ) (hm1 : 1 ≤ m) (hmY : m ≤ Y) :
    dirichletConvC α β m * coprimeInd l m =
      ∑ b ∈ range (Nat.clog 2 Y),
        dirichletConvC (fBlock α l b) (gBlock β l (Y / 2 ^ b)) m := by
  unfold dirichletConvC
  rw [sum_mul, sum_comm]
  apply sum_congr rfl
  intro k hk
  rw [← coprimeInd_mul_of_mem_divisors hk]
  have hkm : k ∣ m := Nat.dvd_of_mem_divisors hk
  have hkle : k ≤ m := Nat.le_of_dvd (by omega) hkm
  by_cases hα : α k = 0
  · rw [hα]
    simp only [zero_mul]
    symm
    apply sum_eq_zero
    intro b _
    unfold fBlock
    split_ifs <;> simp [hα]
  have hk2 : 2 ≤ k := hα2 k hα
  have hcpos : 1 ≤ Nat.clog 2 k := Nat.clog_pos (by norm_num) (by omega)
  set b₀ := Nat.clog 2 k - 1 with hb₀
  have hcb : Nat.clog 2 k = b₀ + 1 := by omega
  have hb₀mem : b₀ ∈ range (Nat.clog 2 Y) := by
    have := Nat.clog_mono_right 2 (hkle.trans hmY)
    exact mem_range.mpr (by omega)
  rw [sum_eq_single_of_mem b₀ hb₀mem]
  · unfold fBlock gBlock
    rw [ite_eq_left hcb]
    have hlt := (clog_bounds hcb).1
    have hcut : m / k ≤ Y / 2 ^ b₀ := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      calc m / k * 2 ^ b₀ ≤ m / k * k := Nat.mul_le_mul_left _ hlt.le
        _ = m := Nat.div_mul_cancel hkm
        _ ≤ Y := hmY
    rw [ite_eq_left hcut]
    ring
  · intro b _ hb
    unfold fBlock
    rw [ite_eq_right (by omega), zero_mul]

/-- **The window as two truncations** — for `1 ⩽ Y₁ ⩽ Y + 1`,
`‖Σ_{Y₁ ⩽ n ⩽ Y} c(n)ξ(n)‖ ⩽ 2·max_{y ⩽ Y} ‖Σ_{n ⩽ y} c(n)ξ(n)‖`. -/
theorem norm_window_le_two_maxTruncated (c : ℕ → ℂ) {d : ℕ} (ξ : DirichletCharacter ℂ d)
    (Y₁ Y : ℕ) (hY₁ : 1 ≤ Y₁) (hY₁Y : Y₁ ≤ Y + 1) :
    ‖∑ n ∈ range (Y + 1), (if Y₁ ≤ n then c n * ξ (n : ZMod d) else 0)‖ ≤
      2 * maxTruncatedCharSum d Y c ξ := by
  have hsplit : ∑ n ∈ range (Y + 1), (if Y₁ ≤ n then c n * ξ (n : ZMod d) else 0) =
      ∑ n ∈ range (Y + 1), c n * ξ (n : ZMod d) -
        ∑ n ∈ range (Y₁ - 1 + 1), c n * ξ (n : ZMod d) := by
    rw [Nat.sub_add_cancel hY₁, ← sum_Ico_eq_sub _ hY₁Y, ← sum_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  unfold maxTruncatedCharSum
  have h1 := le_sup' (s := range (Y + 1))
    (fun y => ‖∑ n ∈ range (y + 1), c n * ξ (n : ZMod d)‖) (mem_range.mpr (Nat.lt_succ_self Y))
  have h2 := le_sup' (s := range (Y + 1))
    (fun y => ‖∑ n ∈ range (y + 1), c n * ξ (n : ZMod d)‖) (mem_range.mpr (by omega : Y₁ - 1 < Y + 1))
  linarith

/-- **The window sum through the blocks** — the twisted sum of
`1_{[Y₁,Y]}·(α ∗ β)` restricted to `(m, l) = 1` is at most twice the sum over the
blocks of their maximal truncated sums. -/
theorem norm_restrictedTwistedSum_windowConv_le (α β : ℕ → ℂ) (hα2 : ∀ k, α k ≠ 0 → 2 ≤ k)
    {d : ℕ} (ξ : DirichletCharacter ℂ d) (Y₁ Y l : ℕ) (hY₁ : 1 ≤ Y₁) (hY₁Y : Y₁ ≤ Y + 1) :
    ‖restrictedTwistedSum d Y (windowConv α β Y₁ Y) ξ l‖ ≤
      2 * ∑ b ∈ range (Nat.clog 2 Y),
        maxTruncatedCharSum d Y (dirichletConvC (fBlock α l b) (gBlock β l (Y / 2 ^ b))) ξ := by
  rw [restrictedTwistedSum_eq_plain]
  have heq : ∑ n ∈ range (Y + 1), (windowConv α β Y₁ Y n * coprimeInd l n) * ξ (n : ZMod d) =
      ∑ b ∈ range (Nat.clog 2 Y), ∑ n ∈ range (Y + 1),
        (if Y₁ ≤ n then dirichletConvC (fBlock α l b) (gBlock β l (Y / 2 ^ b)) n *
          ξ (n : ZMod d) else 0) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro n hn
    have hnY : n ≤ Y := Nat.lt_succ_iff.mp (mem_range.mp hn)
    unfold windowConv
    by_cases hY : Y₁ ≤ n
    · rw [ite_eq_left ⟨hY, hnY⟩, conv_coprimeInd_eq_sum_blocks α β hα2 Y l n (by omega) hnY,
        sum_mul]
      apply sum_congr rfl
      intro b _
      rw [ite_eq_left hY]
    · rw [ite_eq_right (fun h => hY h.1), zero_mul, zero_mul]
      symm
      apply sum_eq_zero
      intro b _
      rw [ite_eq_right hY]
  rw [heq, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  exact norm_window_le_two_maxTruncated _ ξ Y₁ Y hY₁ hY₁Y

/-! ### The block norms -/

/-- `Σ_{k ⩽ 2^{b+1}} |f_b(k)|² ⩽ 2^b`: the block `(2^b, 2^{b+1}]` has `2^b` points. -/
theorem sum_norm_sq_fBlock_le (α : ℕ → ℂ) (hα1 : ∀ k, ‖α k‖ ≤ 1) (l b : ℕ) :
    ∑ k ∈ Icc 1 (2 ^ (b + 1)), ‖fBlock α l b k‖ ^ 2 ≤ (2 : ℝ) ^ b := by
  have hterm : ∀ k ∈ Icc 1 (2 ^ (b + 1)), ‖fBlock α l b k‖ ^ 2 ≤
      if k ∈ Ioc (2 ^ b) (2 ^ (b + 1)) then (1 : ℝ) else 0 := by
    intro k _
    unfold fBlock
    by_cases hc : Nat.clog 2 k = b + 1
    · rw [ite_eq_left hc]
      have hb := clog_bounds hc
      rw [ite_eq_left (mem_Ioc.mpr hb)]
      have h1 : ‖α k * coprimeInd l k‖ ≤ 1 := by
        rw [norm_mul]
        exact (mul_le_mul (hα1 k) (norm_coprimeInd_le l k) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have h0 := norm_nonneg (α k * coprimeInd l k)
      nlinarith
    · rw [ite_eq_right hc, norm_zero]
      split_ifs <;> norm_num
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hsub : (Icc 1 (2 ^ (b + 1))).filter (fun k => k ∈ Ioc (2 ^ b) (2 ^ (b + 1))) ⊆
      Ioc (2 ^ b) (2 ^ (b + 1)) := fun k hk => (mem_filter.mp hk).2
  have hc := card_le_card hsub
  rw [Nat.card_Ioc] at hc
  have h2 : 2 ^ (b + 1) - 2 ^ b = 2 ^ b := by rw [pow_succ]; omega
  rw [h2] at hc
  exact_mod_cast hc

/-- `Σ_{n ⩽ N} |g(n)|² ⩽ N`. -/
theorem sum_norm_sq_gBlock_le (β : ℕ → ℂ) (hβ1 : ∀ n, ‖β n‖ ≤ 1) (l N : ℕ) :
    ∑ n ∈ Icc 1 N, ‖gBlock β l N n‖ ^ 2 ≤ (N : ℝ) := by
  have hterm : ∀ n ∈ Icc 1 N, ‖gBlock β l N n‖ ^ 2 ≤ 1 := by
    intro n _
    unfold gBlock
    split_ifs
    · have h1 : ‖β n * coprimeInd l n‖ ≤ 1 := by
        rw [norm_mul]
        exact (mul_le_mul (hβ1 n) (norm_coprimeInd_le l n) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
      have h0 := norm_nonneg (β n * coprimeInd l n)
      nlinarith
    · simp
  refine (sum_le_sum hterm).trans ?_
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]

/-- `√u·√v ⩽ w` from `uv ⩽ w²`. -/
theorem sqrt_mul_sqrt_le_of {u v w : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (h : u * v ≤ w ^ 2) :
    Real.sqrt u * Real.sqrt v ≤ w := by
  rw [← Real.sqrt_mul hu]
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hw)

/-- **One block against Theorem 24** — for `b < ⌈log₂ Y⌉` and any level `2^j`,
`Σ_{d ⩽ 2^j} (d/φ(d)) Σ*_ξ max_y |Σ_{n ⩽ y} (f_b ∗ g_b)(n)ξ(n)|` is at most
`150·log Y·(2Y + 2^j(2√(K₁Y) + 2Y/√K₀) + 4^j√Y)`. On a block that misses the support
of `α` the left side is `0`; on one that meets it `2^b < K₁` and `2^{b+1} ⩾ K₀`. -/
theorem block_typeII_le (α β : ℕ → ℂ) (hα1 : ∀ k, ‖α k‖ ≤ 1) (hβ1 : ∀ n, ‖β n‖ ≤ 1)
    (hβ0 : β 0 = 0) (K₀ K₁ : ℝ) (hK₀ : 0 < K₀)
    (hsupp : ∀ k, α k ≠ 0 → K₀ ≤ (k : ℝ) ∧ (k : ℝ) ≤ K₁)
    (Y l b j : ℕ) (hY : 2 ≤ Y) (hb : b < Nat.clog 2 Y) :
    ∑ d ∈ Icc (1 : ℕ) (2 ^ j), ((d : ℝ) / (Nat.totient d : ℝ)) *
        ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun ξ => ξ.IsPrimitive),
          maxTruncatedCharSum d Y (dirichletConvC (fBlock α l b) (gBlock β l (Y / 2 ^ b))) ξ ≤
      150 * Real.log Y * (2 * Y + (2 : ℝ) ^ j * (2 * Real.sqrt (K₁ * Y) +
        2 * Y / Real.sqrt K₀) + ((2 : ℝ) ^ j) ^ 2 * Real.sqrt Y) := by
  set N := Y / 2 ^ b with hNdef
  have hpowY : 2 ^ b < Y := (Nat.lt_clog_iff_pow_lt (by norm_num)).mp hb
  have hN1 : 1 ≤ N := by
    rw [hNdef, Nat.le_div_iff_mul_le (by positivity), one_mul]
    exact hpowY.le
  have hNY : 2 ^ b * N ≤ Y := by rw [hNdef]; exact Nat.mul_div_le Y (2 ^ b)
  have hf : ∀ k : ℕ, k ∉ Icc 1 (2 ^ (b + 1)) → fBlock α l b k = 0 := by
    intro k hk
    unfold fBlock
    rw [ite_eq_right]
    intro hc
    have hb' := clog_bounds hc
    exact hk (mem_Icc.mpr ⟨by have := hb'.1; have : 1 ≤ 2 ^ b := Nat.one_le_two_pow; omega,
      hb'.2⟩)
  have hg : ∀ n : ℕ, n ∉ Icc 1 N → gBlock β l N n = 0 := by
    intro n hn
    unfold gBlock
    split_ifs with h
    · have hn0 : n = 0 := by
        by_contra h0
        exact hn (mem_Icc.mpr ⟨by omega, h⟩)
      rw [hn0, hβ0, zero_mul]
    · rfl
  have hengine := typeIICharacterSum_holds_QsqrtM (2 ^ (b + 1)) N Y (2 ^ j)
    Nat.one_le_two_pow hN1 hY Nat.one_le_two_pow (fBlock α l b) (gBlock β l N) hf hg
  refine hengine.trans ?_
  push_cast
  set Sf := ∑ m ∈ Icc 1 (2 ^ (b + 1)), ‖fBlock α l b m‖ ^ 2 with hSf
  set Sg := ∑ n ∈ Icc 1 N, ‖gBlock β l N n‖ ^ 2 with hSg
  have hSf0 : 0 ≤ Sf := sum_nonneg fun _ _ => sq_nonneg _
  have hSg0 : 0 ≤ Sg := sum_nonneg fun _ _ => sq_nonneg _
  have hlog : 0 ≤ Real.log Y := Real.log_natCast_nonneg Y
  have hY0 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  set Qj : ℝ := (2 : ℝ) ^ j with hQj
  have hQj0 : 0 ≤ Qj := by positivity
  have hrhs : 0 ≤ 150 * Real.log Y * (2 * Y + Qj * (2 * Real.sqrt (K₁ * Y) +
      2 * Y / Real.sqrt K₀) + Qj ^ 2 * Real.sqrt Y) := by
    have : 0 ≤ 2 * (Y : ℝ) / Real.sqrt K₀ := div_nonneg (by positivity) (Real.sqrt_nonneg _)
    have := Real.sqrt_nonneg (K₁ * Y)
    have := Real.sqrt_nonneg (Y : ℝ)
    positivity
  by_cases hc : ∃ k, α k ≠ 0 ∧ Nat.clog 2 k = b + 1
  · obtain ⟨k, hαk, hck⟩ := hc
    obtain ⟨hk1, hk2⟩ := clog_bounds hck
    obtain ⟨hK₀k, hkK₁⟩ := hsupp k hαk
    have hfS := sum_norm_sq_fBlock_le α hα1 l b
    have hgS := sum_norm_sq_gBlock_le β hβ1 l N
    have hpb : (2 : ℝ) ^ b < k := by exact_mod_cast hk1
    have hpb1 : (k : ℝ) ≤ (2 : ℝ) ^ (b + 1) := by exact_mod_cast hk2
    have hpb0 : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have hNYr : (2 : ℝ) ^ b * N ≤ Y := by exact_mod_cast hNY
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    -- the product of the norms
    have hP : Real.sqrt Sf * Real.sqrt Sg ≤ Real.sqrt Y := by
      apply sqrt_mul_sqrt_le_of hSf0 (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt hY0]
      calc Sf * Sg ≤ (2 : ℝ) ^ b * N := mul_le_mul hfS hgS hSg0 hpb0.le
        _ ≤ Y := hNYr
    set P := Real.sqrt Sf * Real.sqrt Sg with hPdef
    have hP0 : 0 ≤ P := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    -- the four bracket terms against `P`
    have ha : Real.sqrt ((2 : ℝ) ^ (b + 1) * N) * P ≤ 2 * Y := by
      calc Real.sqrt ((2 : ℝ) ^ (b + 1) * N) * P
          ≤ Real.sqrt ((2 : ℝ) ^ (b + 1) * N) * Real.sqrt Y :=
            mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg _)
        _ ≤ 2 * Y := by
            apply sqrt_mul_sqrt_le_of (by positivity) (by positivity)
            rw [pow_succ]
            nlinarith
    have hm : Real.sqrt ((2 : ℝ) ^ (b + 1)) * P ≤ 2 * Real.sqrt (K₁ * Y) := by
      calc Real.sqrt ((2 : ℝ) ^ (b + 1)) * P
          ≤ Real.sqrt ((2 : ℝ) ^ (b + 1)) * Real.sqrt Y :=
            mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg _)
        _ ≤ 2 * Real.sqrt (K₁ * Y) := by
            have hK₁0 : 0 ≤ K₁ := by linarith
            apply sqrt_mul_sqrt_le_of (by positivity) (by positivity)
            rw [mul_pow, Real.sq_sqrt (mul_nonneg hK₁0 hY0), pow_succ]
            have : (2 : ℝ) ^ b ≤ K₁ := by linarith
            nlinarith
    have hn : Real.sqrt (N : ℝ) * P ≤ 2 * Y / Real.sqrt K₀ := by
      calc Real.sqrt (N : ℝ) * P ≤ Real.sqrt (N : ℝ) * Real.sqrt Y :=
            mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg _)
        _ ≤ 2 * Y / Real.sqrt K₀ := by
            have hsK : 0 < Real.sqrt K₀ := Real.sqrt_pos.mpr hK₀
            apply sqrt_mul_sqrt_le_of hN0 (by positivity)
            rw [div_pow, mul_pow, Real.sq_sqrt hK₀.le]
            rw [le_div_iff₀ hK₀]
            -- `N·K₀ ⩽ N·k ⩽ N·2^{b+1} ⩽ 2Y`
            have h1 : (N : ℝ) * K₀ ≤ 2 * Y := by
              calc (N : ℝ) * K₀ ≤ N * (2 * (2 : ℝ) ^ b) :=
                    mul_le_mul_of_nonneg_left (by rw [pow_succ] at hpb1; linarith) hN0
                _ = 2 * ((2 : ℝ) ^ b * N) := by ring
                _ ≤ 2 * Y := by linarith
            nlinarith
    have hq : Qj ^ 2 * P ≤ Qj ^ 2 * Real.sqrt Y := mul_le_mul_of_nonneg_left hP (by positivity)
    have hexp : 150 * (Real.sqrt ((2 : ℝ) ^ (b + 1) * N) + Qj * Real.sqrt ((2 : ℝ) ^ (b + 1)) +
        Qj * Real.sqrt (N : ℝ) + Qj ^ 2) * Real.log Y * Real.sqrt Sf * Real.sqrt Sg =
        150 * Real.log Y * (Real.sqrt ((2 : ℝ) ^ (b + 1) * N) * P +
          Qj * (Real.sqrt ((2 : ℝ) ^ (b + 1)) * P) + Qj * (Real.sqrt (N : ℝ) * P) +
          Qj ^ 2 * P) := by
      rw [hPdef]; ring
    rw [hexp]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h2 := mul_le_mul_of_nonneg_left hm hQj0
    have h3 := mul_le_mul_of_nonneg_left hn hQj0
    nlinarith
  · have hzero : ∀ k, fBlock α l b k = 0 := by
      intro k
      unfold fBlock
      split_ifs with h
      · by_cases hα : α k = 0
        · rw [hα, zero_mul]
        · exact absurd ⟨k, hα, h⟩ hc
      · rfl
    have hS : Sf = 0 := by
      rw [hSf]
      exact sum_eq_zero fun k _ => by rw [hzero k, norm_zero]; ring
    rw [hS, Real.sqrt_zero, mul_zero, zero_mul]
    exact hrhs

/-! ### Shells and conductors -/

theorem primSum_le_sum (c : ℕ → ℂ) (Y d l : ℕ) :
    primSum c Y d l ≤
      ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun ξ => ξ.IsPrimitive),
        ‖restrictedTwistedSum d Y c ξ l‖ := by
  unfold primSum
  split_ifs
  · exact sum_nonneg fun _ _ => norm_nonneg _
  · exact le_rfl

/-- `⌈log₂ Y⌉ ⩽ 3 log Y` for `Y ⩾ 2`. -/
theorem clog_le_three_log (Y : ℕ) (hY : 2 ≤ Y) : (Nat.clog 2 Y : ℝ) ≤ 3 * Real.log Y := by
  have h1 : Nat.clog 2 Y ≤ Nat.log 2 Y + 1 := by
    have hlt := Nat.pow_pred_clog_lt_self 2 (by omega : 1 < Y)
    have hle := Nat.le_log_of_pow_le (by norm_num : 1 < 2) hlt.le
    rw [Nat.pred_eq_sub_one] at hle
    omega
  have h2 : (Nat.clog 2 Y : ℝ) ≤ ((Nat.log 2 Y + 1 : ℕ) : ℝ) := by exact_mod_cast h1
  exact h2.trans (block_count_le_three_log Y hY)

/-- **One shell of conductors** — for `j ⩾ 1` and conductors `d ∈ (2^{j−1}, 2^j]`
with `d > L`, `1/φ(d) ⩽ (d/φ(d))/2^{j−1}`, and the blocks against Theorem 24 give
`600·⌈log₂ Y⌉·log Y·(2Y/L + 2√(K₁Y) + 2Y/√K₀ + 2^j√Y)`. -/
theorem shell_le (α β : ℕ → ℂ) (hα1 : ∀ k, ‖α k‖ ≤ 1) (hβ1 : ∀ n, ‖β n‖ ≤ 1)
    (hβ0 : β 0 = 0) (K₀ K₁ : ℝ) (hK₀ : 0 < K₀) (hα2 : ∀ k, α k ≠ 0 → 2 ≤ k)
    (hsupp : ∀ k, α k ≠ 0 → K₀ ≤ (k : ℝ) ∧ (k : ℝ) ≤ K₁)
    (Y₁ Y l j : ℕ) (L : ℝ) (hY : 2 ≤ Y) (hY₁ : 1 ≤ Y₁) (hY₁Y : Y₁ ≤ Y + 1) (hL : 0 < L)
    (hj : 1 ≤ j) (T : Finset ℕ) (hT : ∀ d ∈ T, 2 ^ (j - 1) < d ∧ d ≤ 2 ^ j ∧ L < (d : ℝ)) :
    ∑ d ∈ T, (Nat.totient d : ℝ)⁻¹ * primSum (windowConv α β Y₁ Y) Y d l ≤
      600 * (Nat.clog 2 Y : ℝ) * Real.log Y * (2 * Y / L +
        (2 * Real.sqrt (K₁ * Y) + 2 * Y / Real.sqrt K₀) + (2 : ℝ) ^ j * Real.sqrt Y) := by
  set E := 2 * Real.sqrt (K₁ * Y) + 2 * (Y : ℝ) / Real.sqrt K₀ with hE
  have hE0 : 0 ≤ E := by
    have := Real.sqrt_nonneg (K₁ * Y)
    have : 0 ≤ 2 * (Y : ℝ) / Real.sqrt K₀ := div_nonneg (by positivity) (Real.sqrt_nonneg _)
    linarith
  have hlog : 0 ≤ Real.log Y := Real.log_natCast_nonneg Y
  have hrhs : 0 ≤ 600 * (Nat.clog 2 Y : ℝ) * Real.log Y * (2 * Y / L + E +
      (2 : ℝ) ^ j * Real.sqrt Y) := by
    have : 0 ≤ 2 * (Y : ℝ) / L := div_nonneg (by positivity) hL.le
    have := Real.sqrt_nonneg (Y : ℝ)
    positivity
  rcases T.eq_empty_or_nonempty with hT0 | ⟨d₀, hd₀⟩
  · rw [hT0, sum_empty]
    exact hrhs
  set s : ℝ := (2 : ℝ) ^ (j - 1) with hs
  have hs0 : 0 < s := by positivity
  have h2j : (2 : ℝ) ^ j = 2 * s := by
    rw [hs, ← pow_succ']
    congr 1
    omega
  have hLj : L ≤ (2 : ℝ) ^ j :=
    ((hT d₀ hd₀).2.2.trans_le (by exact_mod_cast (hT d₀ hd₀).2.1)).le
  set c := windowConv α β Y₁ Y with hc
  -- step 1: `1/φ(d) ⩽ (d/φ(d))/2^{j−1}`
  have hstep1 : ∑ d ∈ T, (Nat.totient d : ℝ)⁻¹ * primSum c Y d l ≤
      s⁻¹ * ∑ d ∈ Icc (1 : ℕ) (2 ^ j), ((d : ℝ) / (Nat.totient d : ℝ)) * primSum c Y d l := by
    rw [mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := T) ?_ ?_)
    · apply sum_le_sum
      intro d hd
      obtain ⟨hlow, _, _⟩ := hT d hd
      have hsd : s < (d : ℝ) := by rw [hs]; exact_mod_cast hlow
      have hd0 : (0 : ℝ) < d := hs0.trans hsd
      have hφ : (0 : ℝ) < Nat.totient d := by
        exact_mod_cast Nat.totient_pos.mpr (by exact_mod_cast hd0)
      have hP := primSum_nonneg c Y d l
      have heq : (Nat.totient d : ℝ)⁻¹ * primSum c Y d l =
          (d : ℝ)⁻¹ * (((d : ℝ) / (Nat.totient d : ℝ)) * primSum c Y d l) := by
        field_simp
      rw [heq]
      apply mul_le_mul_of_nonneg_right (inv_anti₀ hs0 hsd.le)
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hP
    · intro d hd
      obtain ⟨hlow, hup, _⟩ := hT d hd
      exact mem_Icc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) hlow, hup⟩
    · intro d _ _
      exact mul_nonneg (inv_nonneg.mpr hs0.le)
        (mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (primSum_nonneg c Y d l))
  -- step 2: the blocks against Theorem 24
  set MT : ℕ → (d : ℕ) → DirichletCharacter ℂ d → ℝ := fun b d ξ =>
    maxTruncatedCharSum d Y (dirichletConvC (fBlock α l b) (gBlock β l (Y / 2 ^ b))) ξ with hMT
  set B : ℝ := 150 * Real.log Y * (2 * Y + (2 : ℝ) ^ j * E + ((2 : ℝ) ^ j) ^ 2 * Real.sqrt Y)
    with hB
  have hstep2 : ∑ d ∈ Icc (1 : ℕ) (2 ^ j), ((d : ℝ) / (Nat.totient d : ℝ)) * primSum c Y d l ≤
      2 * ((Nat.clog 2 Y : ℝ) * B) := by
    calc ∑ d ∈ Icc (1 : ℕ) (2 ^ j), ((d : ℝ) / (Nat.totient d : ℝ)) * primSum c Y d l
        ≤ ∑ d ∈ Icc (1 : ℕ) (2 ^ j), ((d : ℝ) / (Nat.totient d : ℝ)) *
            ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun ξ => ξ.IsPrimitive),
              (2 * ∑ b ∈ range (Nat.clog 2 Y), MT b d ξ) := by
          apply sum_le_sum
          intro d _
          apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
          refine (primSum_le_sum c Y d l).trans (sum_le_sum fun ξ _ => ?_)
          exact norm_restrictedTwistedSum_windowConv_le α β hα2 ξ Y₁ Y l hY₁ hY₁Y
      _ = 2 * ∑ b ∈ range (Nat.clog 2 Y), ∑ d ∈ Icc (1 : ℕ) (2 ^ j),
            ((d : ℝ) / (Nat.totient d : ℝ)) *
              ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun ξ => ξ.IsPrimitive),
                MT b d ξ := by
          calc _ = ∑ d ∈ Icc (1 : ℕ) (2 ^ j), 2 * ∑ b ∈ range (Nat.clog 2 Y),
                ((d : ℝ) / (Nat.totient d : ℝ)) *
                  ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun ξ => ξ.IsPrimitive),
                    MT b d ξ := by
                apply sum_congr rfl
                intro d _
                rw [← mul_sum, sum_comm, mul_left_comm, mul_sum]
            _ = _ := by rw [← mul_sum, sum_comm]
      _ ≤ 2 * ∑ b ∈ range (Nat.clog 2 Y), B := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          apply sum_le_sum
          intro b hb
          exact block_typeII_le α β hα1 hβ1 hβ0 K₀ K₁ hK₀ hsupp Y l b j hY (mem_range.mp hb)
      _ = 2 * ((Nat.clog 2 Y : ℝ) * B) := by
          rw [sum_const, card_range, nsmul_eq_mul]
  -- step 3: the arithmetic of the shell
  have hstep3 : s⁻¹ * (2 * ((Nat.clog 2 Y : ℝ) * B)) =
      600 * (Nat.clog 2 Y : ℝ) * Real.log Y * (2 * Y / (2 * s) + E + (2 : ℝ) ^ j * Real.sqrt Y) := by
    rw [hB, h2j]
    field_simp
    ring
  have hYL : 2 * (Y : ℝ) / (2 * s) ≤ 2 * Y / L := by
    rw [← h2j]
    exact div_le_div_of_nonneg_left (by positivity) hL hLj
  have hc0 : 0 ≤ 600 * (Nat.clog 2 Y : ℝ) * Real.log Y := by positivity
  calc _ ≤ _ := hstep1
    _ ≤ s⁻¹ * (2 * ((Nat.clog 2 Y : ℝ) * B)) :=
        mul_le_mul_of_nonneg_left hstep2 (inv_nonneg.mpr hs0.le)
    _ = _ := hstep3
    _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hc0
        linarith

/-- **Large conductors** — cutting `d ∈ (L, Qm]` into the shells
`(2^{j−1}, 2^j]`, `1 ⩽ j ⩽ ⌊log₂ Qm⌋ + 1`, and summing `shell_le`. -/
theorem large_le (α β : ℕ → ℂ) (hα1 : ∀ k, ‖α k‖ ≤ 1) (hβ1 : ∀ n, ‖β n‖ ≤ 1)
    (hβ0 : β 0 = 0) (K₀ K₁ : ℝ) (hK₀ : 0 < K₀) (hα2 : ∀ k, α k ≠ 0 → 2 ≤ k)
    (hsupp : ∀ k, α k ≠ 0 → K₀ ≤ (k : ℝ) ∧ (k : ℝ) ≤ K₁)
    (Y₁ Y l Qm : ℕ) (L : ℝ) (hY : 2 ≤ Y) (hY₁ : 1 ≤ Y₁) (hY₁Y : Y₁ ≤ Y + 1) (hL : 1 ≤ L) :
    ∑ d ∈ (Icc 1 Qm).filter (fun d : ℕ => L < (d : ℝ)),
        (Nat.totient d : ℝ)⁻¹ * primSum (windowConv α β Y₁ Y) Y d l ≤
      600 * (Nat.clog 2 Y : ℝ) * Real.log Y * (((Nat.log 2 Qm + 1 : ℕ) : ℝ) *
        (2 * Y / L + (2 * Real.sqrt (K₁ * Y) + 2 * Y / Real.sqrt K₀)) +
          4 * Qm * Real.sqrt Y) := by
  set E := 2 * Real.sqrt (K₁ * Y) + 2 * (Y : ℝ) / Real.sqrt K₀ with hE
  have hE0 : 0 ≤ E := by
    have := Real.sqrt_nonneg (K₁ * Y)
    have : 0 ≤ 2 * (Y : ℝ) / Real.sqrt K₀ := div_nonneg (by positivity) (Real.sqrt_nonneg _)
    linarith
  have hlog : 0 ≤ Real.log Y := Real.log_natCast_nonneg Y
  have hX : 0 ≤ 2 * (Y : ℝ) / L + E := by
    have : 0 ≤ 2 * (Y : ℝ) / L := div_nonneg (by positivity) (by linarith)
    linarith
  have hC : 0 ≤ 600 * (Nat.clog 2 Y : ℝ) * Real.log Y := by positivity
  rcases Nat.eq_zero_or_pos Qm with hQ0 | hQ
  · rw [hQ0, Icc_eq_empty (by omega), filter_empty, sum_empty]
    have := Real.sqrt_nonneg (Y : ℝ)
    positivity
  set J := Nat.log 2 Qm + 1 with hJ
  have hmaps : ∀ d ∈ (Icc 1 Qm).filter (fun d : ℕ => L < (d : ℝ)),
      Nat.clog 2 d ∈ Icc 1 J := by
    intro d hd
    obtain ⟨hdI, hdL⟩ := mem_filter.mp hd
    have hd2 : 1 < d := by exact_mod_cast (hL.trans_lt hdL)
    refine mem_Icc.mpr ⟨Nat.clog_pos (by norm_num) hd2, ?_⟩
    rw [Nat.clog_le_iff_le_pow (by norm_num)]
    exact ((mem_Icc.mp hdI).2.trans_lt (Nat.lt_pow_succ_log_self (by norm_num) Qm)).le
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hshell : ∀ j ∈ Icc 1 J,
      ∑ d ∈ ((Icc 1 Qm).filter (fun d : ℕ => L < (d : ℝ))).filter (fun d => Nat.clog 2 d = j),
        (Nat.totient d : ℝ)⁻¹ * primSum (windowConv α β Y₁ Y) Y d l ≤
      600 * (Nat.clog 2 Y : ℝ) * Real.log Y * (2 * Y / L + E + (2 : ℝ) ^ j * Real.sqrt Y) := by
    intro j hj
    apply shell_le α β hα1 hβ1 hβ0 K₀ K₁ hK₀ hα2 hsupp Y₁ Y l j L hY hY₁ hY₁Y (by linarith)
      (mem_Icc.mp hj).1
    intro d hd
    obtain ⟨hd', hdj⟩ := mem_filter.mp hd
    obtain ⟨_, hdL⟩ := mem_filter.mp hd'
    have hd2 : 1 < d := by exact_mod_cast (hL.trans_lt hdL)
    refine ⟨?_, ?_, hdL⟩
    · have h := Nat.pow_pred_clog_lt_self 2 hd2
      rw [hdj, Nat.pred_eq_sub_one] at h
      exact h
    · have h := Nat.le_pow_clog (by norm_num : 1 < 2) d
      rw [hdj] at h
      exact h
  refine (sum_le_sum hshell).trans ?_
  have hsplit : ∀ j : ℕ, 600 * (Nat.clog 2 Y : ℝ) * Real.log Y *
      (2 * Y / L + E + (2 : ℝ) ^ j * Real.sqrt Y) =
        600 * (Nat.clog 2 Y : ℝ) * Real.log Y * (2 * Y / L + E) +
          (600 * (Nat.clog 2 Y : ℝ) * Real.log Y * Real.sqrt Y) * (2 : ℝ) ^ j := by
    intro j
    ring
  simp_rw [hsplit]
  rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, ← mul_sum]
  have hgeom := sum_Icc_two_pow_le J
  have hpow : (2 : ℝ) ^ (J + 1) ≤ 4 * Qm := by
    have h := Nat.pow_log_le_self 2 hQ.ne'
    have h' : (2 : ℝ) ^ (Nat.log 2 Qm) ≤ Qm := by exact_mod_cast h
    rw [hJ, pow_succ, pow_succ]
    linarith
  have hc : 0 ≤ 600 * (Nat.clog 2 Y : ℝ) * Real.log Y * Real.sqrt Y := by
    have := Real.sqrt_nonneg (Y : ℝ)
    positivity
  have hfin := mul_le_mul_of_nonneg_left (hgeom.trans hpow) hc
  have heq : 600 * (Nat.clog 2 Y : ℝ) * Real.log Y * (((Nat.log 2 Qm + 1 : ℕ) : ℝ) *
      (2 * Y / L + E) + 4 * Qm * Real.sqrt Y) =
        (J : ℝ) * (600 * (Nat.clog 2 Y : ℝ) * Real.log Y * (2 * Y / L + E)) +
          600 * (Nat.clog 2 Y : ℝ) * Real.log Y * Real.sqrt Y * (4 * Qm) := by
    rw [hJ]
    ring
  rw [heq]
  linarith

/-- A primitive character of level `d ⩾ 2` is not principal. -/
theorem ne_one_of_isPrimitive {d : ℕ} (hd : 2 ≤ d) {ξ : DirichletCharacter ℂ d}
    (hξ : ξ.IsPrimitive) : ξ ≠ 1 := by
  intro h
  have : NeZero d := ⟨by omega⟩
  have hc : ξ.conductor = d := hξ
  rw [h, DirichletCharacter.conductor_one] at hc
  omega

/-- **Small conductors** — if every primitive twisted sum at conductor `2 ⩽ d ⩽ L` is at
most `κ_c`, the conductors `d ⩽ L` contribute at most `L·κ_c`; the principal
character, at `d = 1`, contributes nothing. -/
theorem small_le (c : ℕ → ℂ) (Y l Qm : ℕ) (L κc : ℝ) (hL : 0 ≤ L) (hκc : 0 ≤ κc)
    (hsmall : ∀ d : ℕ, 2 ≤ d → (d : ℝ) ≤ L → ∀ ξ : DirichletCharacter ℂ d, ξ.IsPrimitive →
      ‖restrictedTwistedSum d Y c ξ l‖ ≤ κc) :
    ∑ d ∈ (Icc 1 Qm).filter (fun d : ℕ => (d : ℝ) ≤ L),
      (Nat.totient d : ℝ)⁻¹ * primSum c Y d l ≤ L * κc := by
  have hterm : ∀ d ∈ (Icc 1 Qm).filter (fun d : ℕ => (d : ℝ) ≤ L),
      (Nat.totient d : ℝ)⁻¹ * primSum c Y d l ≤ κc := by
    intro d hd
    obtain ⟨hdI, hdL⟩ := mem_filter.mp hd
    have hd1 : 1 ≤ d := (mem_Icc.mp hdI).1
    by_cases hd2 : d = 1
    · unfold primSum
      rw [ite_eq_left hd2, mul_zero]
      exact hκc
    have hd2' : 2 ≤ d := by omega
    have : NeZero d := ⟨by omega⟩
    have hφ : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd1
    have hP : primSum c Y d l ≤ (Nat.totient d : ℝ) * κc := by
      unfold primSum
      rw [ite_eq_right hd2]
      have h := sum_le_card_nsmul
        ((univ : Finset (DirichletCharacter ℂ d)).filter (fun ξ => ξ.IsPrimitive))
        (fun ξ => ‖restrictedTwistedSum d Y c ξ l‖) κc
        (fun ξ hξ => hsmall d hd2' hdL ξ (mem_filter.mp hξ).2)
      rw [nsmul_eq_mul] at h
      exact h.trans (mul_le_mul_of_nonneg_right (card_primitive_le_totient d) hκc)
    rw [inv_mul_le_iff₀ hφ]
    exact hP
  refine (sum_le_card_nsmul _ _ κc hterm).trans ?_
  rw [nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hκc
  have hsub : (Icc 1 Qm).filter (fun d : ℕ => (d : ℝ) ≤ L) ⊆ Icc 1 ⌊L⌋₊ := by
    intro d hd
    obtain ⟨hdI, hdL⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp hdI).1, Nat.le_floor hdL⟩
  have hc := card_le_card hsub
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hL)

/-! ### One modulus -/

/-- The weight of one character: `0` for the principal character, otherwise the norm
of its twisted sum. -/
noncomputable def charWeight (c : ℕ → ℂ) (Y : ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q) : ℝ :=
  if χ = 1 then 0 else ‖restrictedTwistedSum q Y c χ 1‖

/-- `Σ_{n ⩽ Y} f(n) = Σ_{1 ⩽ n ⩽ Y} f(n)` when `f(0) = 0`. -/
theorem sum_range_eq_sum_Icc (f : ℕ → ℂ) (hf : f 0 = 0) (Y : ℕ) :
    ∑ n ∈ range (Y + 1), f n = ∑ n ∈ Icc 1 Y, f n := by
  have h : range (Y + 1) = insert 0 (Icc 1 Y) := by
    ext n
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [h, sum_insert (by simp), hf, zero_add]

/-- **One modulus, the class `1`** — the character expansion with the principal
character removed exactly, then the primitive reduction:
`|Δ(c; Y, q, 1)| ⩽ (1/φ(q)) Σ_{d ∣ q} P(d, q/d)`. -/
theorem norm_apDiscrepancy_one_le (c : ℕ → ℂ) (hc0 : c 0 = 0) (Y q : ℕ) [NeZero q] :
    ‖apDiscrepancy c Y q 1‖ ≤
      (Nat.totient q : ℝ)⁻¹ * ∑ d ∈ q.divisors, primSum c Y d (q / d) := by
  rw [apDiscrepancy_eq_sum_nontrivial_characters c Y q 1 (Nat.coprime_one_left q), norm_mul,
    norm_inv, Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  refine (norm_sum_le _ _).trans ?_
  -- the terms are the character weights
  have hterm : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖χ (((1 : ℕ) : ZMod q))⁻¹ * ∑ n ∈ Icc 1 Y, c n * χ (n : ZMod q)‖ ≤ charWeight c Y χ := by
    intro χ hne
    unfold charWeight
    rw [ite_eq_right hne, norm_mul]
    have hξ : ‖χ (((1 : ℕ) : ZMod q))⁻¹‖ ≤ 1 := DirichletCharacter.norm_le_one χ _
    have heq : ∑ n ∈ Icc 1 Y, c n * χ (n : ZMod q) = restrictedTwistedSum q Y c χ 1 := by
      rw [restrictedTwistedSum_eq_plain, sum_range_eq_sum_Icc _ (by rw [hc0, zero_mul, zero_mul]) Y]
      apply sum_congr rfl
      intro n _
      unfold coprimeInd
      rw [ite_eq_left (Nat.coprime_one_right n), mul_one]
    rw [heq]
    calc ‖χ (((1 : ℕ) : ZMod q))⁻¹‖ * ‖restrictedTwistedSum q Y c χ 1‖
        ≤ 1 * ‖restrictedTwistedSum q Y c χ 1‖ := mul_le_mul_of_nonneg_right hξ (norm_nonneg _)
      _ = ‖restrictedTwistedSum q Y c χ 1‖ := one_mul _
  refine le_trans (sum_le_sum fun χ hχ => hterm χ (by simpa using hχ)) ?_
  have hcw : ∀ χ : DirichletCharacter ℂ q, 0 ≤ charWeight c Y χ := by
    intro χ
    unfold charWeight
    split_ifs
    · exact le_rfl
    · exact norm_nonneg _
  refine le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun χ _ _ => hcw χ)) ?_
  -- the primitive decomposition
  have hdec : ∑ χ : DirichletCharacter ℂ q, charWeight c Y χ =
      ∑ d ∈ q.divisors,
        ∑ ξ ∈ (univ : Finset (DirichletCharacter ℂ d)).filter (fun ξ => ξ.IsPrimitive),
          (if h : d ∣ q then charWeight c Y (DirichletCharacter.changeLevel h ξ) else 0) := by
    have h := sum_characters_eq_primitive_sources q
      (fun {q'} χ => ((charWeight c Y χ : ℝ) : ℂ))
    apply Complex.ofReal_injective
    push_cast
    rw [h, sum_sigma]
    refine sum_congr rfl fun d hd => sum_congr rfl fun ξ _ => ?_
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    simp only [dite_eq_left hdq]
  rw [hdec]
  apply sum_le_sum
  intro d hd
  have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
  simp only [dite_eq_left hdq]
  by_cases hd1 : d = 1
  · subst hd1
    unfold primSum
    rw [ite_eq_left rfl]
    apply le_of_eq
    apply sum_eq_zero
    intro ξ _
    unfold charWeight
    rw [DirichletCharacter.level_one ξ, DirichletCharacter.changeLevel_one, ite_eq_left rfl]
  · unfold primSum
    rw [ite_eq_right hd1]
    apply sum_le_sum
    intro ξ _
    unfold charWeight
    split_ifs
    · exact norm_nonneg _
    · rw [restrictedTwistedSum_changeLevel q d Y hdq c ξ]

/-! ### The small-conductor hypothesis through `α` -/

/-- **From `β` to `c`** — if every inner window sum of `β` at `k` in the support of `α`
is at most `κY/k + ν`, then the twisted sum of `c` is at most
`κY(1 + log K₁) + νK₁`, using `|α| ⩽ 1` and `Σ_{k ⩽ K₁} 1/k ⩽ 1 + log K₁`. -/
theorem norm_restrictedTwistedSum_windowConv_le_of_beta (α β : ℕ → ℂ)
    (hα1 : ∀ k, ‖α k‖ ≤ 1) (K₁ : ℝ) (hK₁ : 1 ≤ K₁)
    (hsupp : ∀ k, α k ≠ 0 → 1 ≤ k ∧ (k : ℝ) ≤ K₁)
    {d : ℕ} (ξ : DirichletCharacter ℂ d) (Y₁ Y l : ℕ) (hY₁ : 1 ≤ Y₁) (κ ν : ℝ)
    (hκ : 0 ≤ κ) (hν : 0 ≤ ν)
    (hβw : ∀ k, α k ≠ 0 → ‖betaWindowSum β ξ Y₁ Y k l‖ ≤ κ * Y / k + ν) :
    ‖restrictedTwistedSum d Y (windowConv α β Y₁ Y) ξ l‖ ≤
      κ * Y * (1 + Real.log K₁) + ν * K₁ := by
  rw [restrictedTwistedSum_windowConv_eq α β ξ Y₁ Y l hY₁]
  refine (norm_sum_le _ _).trans ?_
  set n₁ := ⌊K₁⌋₊ with hn₁
  have hn₁1 : 1 ≤ n₁ := Nat.le_floor (by exact_mod_cast hK₁)
  have hterm : ∀ k ∈ range (Y + 1),
      ‖(α k * coprimeInd l k * ξ (k : ZMod d)) * betaWindowSum β ξ Y₁ Y k l‖ ≤
        if k ∈ Icc 1 n₁ then κ * Y / k + ν else 0 := by
    intro k _
    by_cases hα : α k = 0
    · rw [hα, zero_mul, zero_mul, zero_mul, norm_zero]
      split_ifs
      · have : 0 ≤ κ * (Y : ℝ) / k := by positivity
        linarith
      · exact le_rfl
    obtain ⟨hk1, hkK⟩ := hsupp k hα
    rw [ite_eq_left (mem_Icc.mpr ⟨hk1, Nat.le_floor hkK⟩), norm_mul]
    have h1 : ‖α k * coprimeInd l k * ξ (k : ZMod d)‖ ≤ 1 := by
      rw [norm_mul, norm_mul]
      have hξ : ‖ξ (k : ZMod d)‖ ≤ 1 := DirichletCharacter.norm_le_one ξ _
      have h2 := (mul_le_mul (hα1 k) (norm_coprimeInd_le l k) (norm_nonneg _) zero_le_one)
      have h3 := mul_le_mul (h2.trans_eq (one_mul 1)) hξ (norm_nonneg _) zero_le_one
      linarith
    have hb := hβw k hα
    calc ‖α k * coprimeInd l k * ξ (k : ZMod d)‖ * ‖betaWindowSum β ξ Y₁ Y k l‖
        ≤ 1 * ‖betaWindowSum β ξ Y₁ Y k l‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ ≤ κ * Y / k + ν := by rw [one_mul]; exact hb
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_filter]
  have hsub : (range (Y + 1)).filter (fun k => k ∈ Icc 1 n₁) ⊆ Icc 1 n₁ :=
    fun k hk => (mem_filter.mp hk).2
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => ?_)).trans ?_
  · have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have : 0 ≤ κ * (Y : ℝ) / k := by positivity
    linarith
  rw [sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  have hharm : ∑ k ∈ Icc 1 n₁, κ * (Y : ℝ) / k = κ * Y * ∑ k ∈ Icc 1 n₁, (1 : ℝ) / k := by
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  rw [hharm]
  have h1 := sum_Icc_inv_le_one_add_log n₁ n₁ le_rfl
  have h2 : Real.log n₁ ≤ Real.log K₁ :=
    Real.log_le_log (by exact_mod_cast hn₁1) (Nat.floor_le (by linarith))
  have h3 : (n₁ : ℝ) ≤ K₁ := Nat.floor_le (by linarith)
  have hκY : 0 ≤ κ * (Y : ℝ) := by positivity
  have h4 := mul_le_mul_of_nonneg_left (h1.trans (by linarith : 1 + Real.log n₁ ≤ 1 + Real.log K₁)) hκY
  have h5 := mul_le_mul_of_nonneg_left h3 hν
  linarith

/-! ### The general theorem -/

/-- **A Bombieri–Vinogradov bound for window convolutions** (Brief 76, WS1). Let
`c = 1_{[Y₁, Y]}·(α ∗ β)` with `|α|, |β| ⩽ 1`, `β(0) = 0`, and `α` supported in
`[max(2, K₀), K₁]`. Suppose that at every conductor `2 ⩽ d ⩽ L`, for every
non-principal `ξ (mod d)`, every `l ∈ [1, Q]` and every `k` in the support of `α`,
the inner window sum `|Σ_{Y₁ ⩽ kn ⩽ Y, (n,l)=1} β(n)ξ(n)|` is at most `κY/k + ν`.
Then, for `2 ⩽ Y`, `1 ⩽ Y₁ ⩽ Y`, `Q ⩽ Y` and `L ⩾ 1`,

`Σ_{q ⩽ Q} |Δ(c; Y, q, 1)| ⩽ e(1 + log Q)·(L(κY(1 + log K₁) + νK₁)`
`  + 5400(log Y)³(2Y/L + 2√(K₁Y) + 2Y/√K₀) + 7200(log Y)²Q√Y)`.

**Unconditional.** The small-conductor input appears only as the hypothesis
`hsmall` on `β`; the large conductors use the corrected type-II estimate
(`typeIICharacterSum_holds_QsqrtM`, proved in the library). Nothing about primes
follows from this theorem by itself. -/
theorem sum_norm_apDiscrepancy_windowConv_le (α β : ℕ → ℂ) (Y₁ Y Q : ℕ) (K₀ K₁ L κ ν : ℝ)
    (hY : 2 ≤ Y) (hY₁ : 1 ≤ Y₁) (hY₁Y : Y₁ ≤ Y) (hQY : Q ≤ Y) (hL : 1 ≤ L)
    (hκ : 0 ≤ κ) (hν : 0 ≤ ν) (hK₀ : 0 < K₀) (hK₁ : 1 ≤ K₁)
    (hα1 : ∀ k, ‖α k‖ ≤ 1) (hβ1 : ∀ n, ‖β n‖ ≤ 1) (hβ0 : β 0 = 0)
    (hsupp : ∀ k, α k ≠ 0 → 2 ≤ k ∧ K₀ ≤ (k : ℝ) ∧ (k : ℝ) ≤ K₁)
    (hsmall : ∀ d : ℕ, 2 ≤ d → (d : ℝ) ≤ L → ∀ ξ : DirichletCharacter ℂ d, ξ ≠ 1 →
      ∀ l : ℕ, 1 ≤ l → l ≤ Q → ∀ k, α k ≠ 0 →
        ‖betaWindowSum β ξ Y₁ Y k l‖ ≤ κ * Y / k + ν) :
    ∑ q ∈ Icc 1 Q, ‖apDiscrepancy (windowConv α β Y₁ Y) Y q 1‖ ≤
      Real.exp 1 * (1 + Real.log Q) *
        (L * (κ * Y * (1 + Real.log K₁) + ν * K₁) +
          5400 * Real.log Y ^ 3 * (2 * Y / L + 2 * Real.sqrt (K₁ * Y) + 2 * Y / Real.sqrt K₀) +
          7200 * Real.log Y ^ 2 * Q * Real.sqrt Y) := by
  set c := windowConv α β Y₁ Y with hc
  have hc0 : c 0 = 0 := windowConv_zero α β hY₁ Y
  have hα2 : ∀ k, α k ≠ 0 → 2 ≤ k := fun k hk => (hsupp k hk).1
  have hsupp' : ∀ k, α k ≠ 0 → K₀ ≤ (k : ℝ) ∧ (k : ℝ) ≤ K₁ :=
    fun k hk => ⟨(hsupp k hk).2.1, (hsupp k hk).2.2⟩
  have hsupp1 : ∀ k, α k ≠ 0 → 1 ≤ k ∧ (k : ℝ) ≤ K₁ :=
    fun k hk => ⟨by have := (hsupp k hk).1; omega, (hsupp k hk).2.2⟩
  have hlogY : 0 ≤ Real.log Y := Real.log_natCast_nonneg Y
  have hlogK : 0 ≤ Real.log K₁ := Real.log_nonneg hK₁
  set κc := κ * Y * (1 + Real.log K₁) + ν * K₁ with hκc
  have hκc0 : 0 ≤ κc := by
    have : 0 ≤ κ * (Y : ℝ) * (1 + Real.log K₁) := by positivity
    have : 0 ≤ ν * K₁ := mul_nonneg hν (by linarith)
    linarith
  set X := 2 * (Y : ℝ) / L + (2 * Real.sqrt (K₁ * Y) + 2 * Y / Real.sqrt K₀) with hX
  have hX0 : 0 ≤ X := by
    have : 0 ≤ 2 * (Y : ℝ) / L := div_nonneg (by positivity) (by linarith)
    have := Real.sqrt_nonneg (K₁ * Y)
    have : 0 ≤ 2 * (Y : ℝ) / Real.sqrt K₀ := div_nonneg (by positivity) (Real.sqrt_nonneg _)
    linarith
  set Lg := 600 * (3 * Real.log Y) * Real.log Y * (3 * Real.log Y * X + 4 * Q * Real.sqrt Y)
    with hLg
  -- step A: one modulus at a time
  have hA : ∑ q ∈ Icc 1 Q, ‖apDiscrepancy c Y q 1‖ ≤
      ∑ q ∈ Icc 1 Q, (Nat.totient q : ℝ)⁻¹ * ∑ d ∈ q.divisors, primSum c Y d (q / d) := by
    apply sum_le_sum
    intro q hq
    have : NeZero q := ⟨by have := (mem_Icc.mp hq).1; omega⟩
    exact norm_apDiscrepancy_one_le c hc0 Y q
  -- step B: regroup
  have hB := sum_inv_totient_sum_divisors_le Q (fun d l => primSum c Y d l)
    (fun d l => primSum_nonneg c Y d l)
  -- step C: the inner sums
  have hC : ∀ l ∈ Icc 1 Q, ∑ d ∈ Icc 1 (Q / l), (Nat.totient d : ℝ)⁻¹ * primSum c Y d l ≤
      L * κc + Lg := by
    intro l hl
    have hl1 : 1 ≤ l := (mem_Icc.mp hl).1
    have hlQ : l ≤ Q := (mem_Icc.mp hl).2
    rw [← sum_filter_add_sum_filter_not (Icc 1 (Q / l)) (fun d : ℕ => (d : ℝ) ≤ L)]
    have hcongr : (Icc 1 (Q / l)).filter (fun d : ℕ => ¬ (d : ℝ) ≤ L) =
        (Icc 1 (Q / l)).filter (fun d : ℕ => L < (d : ℝ)) :=
      filter_congr fun d _ => not_le
    rw [hcongr]
    have hs := small_le c Y l (Q / l) L κc (by linarith) hκc0 (fun d hd2 hdL ξ hξ =>
      norm_restrictedTwistedSum_windowConv_le_of_beta α β hα1 K₁ hK₁ hsupp1 ξ Y₁ Y l hY₁ κ ν
        hκ hν (fun k hk => hsmall d hd2 hdL ξ (ne_one_of_isPrimitive hd2 hξ) l hl1 hlQ k hk))
    have hlg := large_le α β hα1 hβ1 hβ0 K₀ K₁ hK₀ hα2 hsupp' Y₁ Y l (Q / l) L hY hY₁
      (by omega) hL
    -- the large part against `Lg`
    have hclog := clog_le_three_log Y hY
    have hJ : (((Nat.log 2 (Q / l) + 1 : ℕ)) : ℝ) ≤ 3 * Real.log Y := by
      have hle : Nat.log 2 (Q / l) ≤ Nat.log 2 Y :=
        Nat.log_mono_right ((Nat.div_le_self Q l).trans hQY)
      have h1 : (((Nat.log 2 (Q / l) + 1 : ℕ)) : ℝ) ≤ ((Nat.log 2 Y + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_succ hle
      exact h1.trans (block_count_le_three_log Y hY)
    have hQm : ((Q / l : ℕ) : ℝ) ≤ Q := by exact_mod_cast Nat.div_le_self Q l
    have hinner : (((Nat.log 2 (Q / l) + 1 : ℕ)) : ℝ) * X + 4 * ((Q / l : ℕ) : ℝ) * Real.sqrt Y ≤
        3 * Real.log Y * X + 4 * Q * Real.sqrt Y := by
      have h1 := mul_le_mul_of_nonneg_right hJ hX0
      have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQm (by norm_num : (0:ℝ) ≤ 4))
        (Real.sqrt_nonneg (Y : ℝ))
      linarith
    have hinner0 : 0 ≤ (((Nat.log 2 (Q / l) + 1 : ℕ)) : ℝ) * X +
        4 * ((Q / l : ℕ) : ℝ) * Real.sqrt Y := by
      have := Real.sqrt_nonneg (Y : ℝ)
      positivity
    have hfac : 600 * (Nat.clog 2 Y : ℝ) * Real.log Y ≤ 600 * (3 * Real.log Y) * Real.log Y := by
      have := mul_le_mul_of_nonneg_right hclog hlogY
      nlinarith
    have hlg' : ∑ d ∈ (Icc 1 (Q / l)).filter (fun d : ℕ => L < (d : ℝ)),
        (Nat.totient d : ℝ)⁻¹ * primSum c Y d l ≤ Lg := by
      refine hlg.trans ?_
      rw [hLg]
      exact mul_le_mul hfac hinner hinner0 (by positivity)
    linarith
  -- step D: the sum over the cofactors
  have hD : ∑ l ∈ Icc 1 Q, (Nat.totient l : ℝ)⁻¹ *
        ∑ d ∈ Icc 1 (Q / l), (Nat.totient d : ℝ)⁻¹ * primSum c Y d l ≤
      (L * κc + Lg) * (Real.exp 1 * (1 + Real.log Q)) := by
    have hLg0 : 0 ≤ L * κc + Lg := by
      have := Real.sqrt_nonneg (Y : ℝ)
      have : 0 ≤ L * κc := mul_nonneg (by linarith) hκc0
      have : 0 ≤ Lg := by rw [hLg]; positivity
      linarith
    calc ∑ l ∈ Icc 1 Q, (Nat.totient l : ℝ)⁻¹ *
          ∑ d ∈ Icc 1 (Q / l), (Nat.totient d : ℝ)⁻¹ * primSum c Y d l
        ≤ ∑ l ∈ Icc 1 Q, (L * κc + Lg) * (1 / (Nat.totient l : ℝ)) := by
          apply sum_le_sum
          intro l hl
          rw [one_div, mul_comm (L * κc + Lg)]
          exact mul_le_mul_of_nonneg_left (hC l hl) (inv_nonneg.mpr (Nat.cast_nonneg _))
      _ = (L * κc + Lg) * ∑ l ∈ Icc 1 Q, 1 / (Nat.totient l : ℝ) := by rw [mul_sum]
      _ ≤ (L * κc + Lg) * (Real.exp 1 * (1 + Real.log Q)) :=
          mul_le_mul_of_nonneg_left (sum_inv_totient_le_exp_mul_one_add_log Q) hLg0
  refine (hA.trans (hB.trans hD)).trans (le_of_eq ?_)
  rw [hLg, hX]
  ring

end ConvolutionBV

end PsiQ2
