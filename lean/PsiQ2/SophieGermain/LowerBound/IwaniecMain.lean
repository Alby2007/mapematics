import PsiQ2.SophieGermain.LowerBound.IwaniecWeights
import PsiQ2.SophieGermain.LowerBound.LinearSieveMain

namespace PsiQ2

open Finset

namespace IwaniecMain

attribute [local instance] Classical.propDecidable

open IwaniecWeights RosserWeights

/-! ### The boundary set and the pointwise comparison -/

/-- Admissibility is monotone in the level. -/
theorem rosserAdm_mono_level {lo hi : ℝ} (h : lo ≤ hi) {k m : ℕ} {S : Finset ℕ}
    (hS : rosserAdm lo k m S) : rosserAdm hi k m S :=
  fun q hq hk => lt_of_lt_of_le (hS q hq hk) h

/-- **The boundary set**: sets admissible at the higher level `hi` but not at the lower `lo`. -/
def Bdry (lo hi : ℝ) (k : ℕ) (T : Finset ℕ) : Prop :=
  rosserAdm hi k 1 T ∧ ¬ rosserAdm lo k 1 T

/-- A boundary set has a tested prime whose running product is in the shell `[lo, hi)`. -/
theorem Bdry_shell {lo hi : ℝ} {k : ℕ} {T : Finset ℕ} (h : Bdry lo hi k T) :
    ∃ q ∈ T, lo ≤ (((∏ r ∈ T.filter (fun r => q < r), r) * q ^ 3 : ℕ) : ℝ) ∧
      (((∏ r ∈ T.filter (fun r => q < r), r) * q ^ 3 : ℕ) : ℝ) < hi := by
  obtain ⟨h1, h2⟩ := h
  unfold rosserAdm at h2
  push_neg at h2
  obtain ⟨q, hq, hk, hle⟩ := h2
  refine ⟨q, hq, ?_, ?_⟩
  · simpa using hle
  · simpa using h1 q hq hk

section Levels

variable {D ε : ℝ}

theorem rpow_inv_le (hD : 1 < D) (hε : 0 < ε) : D ^ (1 / (1 + eta ε)) ≤ D := by
  have h1 : 1 / (1 + eta ε) ≤ 1 := by
    rw [div_le_one (by linarith [eta_pos hε])]; linarith [eta_pos hε]
  calc D ^ (1 / (1 + eta ε)) ≤ D ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD.le h1
    _ = D := Real.rpow_one D

theorem le_rpow_theta (hD : 1 < D) (hε : 0 < ε) : D ≤ D ^ (1 + eta ε) := by
  calc D = D ^ (1 : ℝ) := (Real.rpow_one D).symm
    _ ≤ D ^ (1 + eta ε) :=
      Real.rpow_le_rpow_of_exponent_le hD.le (by linarith [eta_pos hε])

theorem rpow_theta_inv (hD : 1 < D) (hε : 0 < ε) : (D ^ (1 + eta ε)) ^ (1 / (1 + eta ε)) = D := by
  rw [← Real.rpow_mul (by linarith)]
  have : (1 + eta ε) * (1 / (1 + eta ε)) = 1 :=
    mul_one_div_cancel (ne_of_gt (by linarith [eta_pos hε]))
  rw [this, Real.rpow_one]

/-- The boxed upper weight is at most Rosser's upper weight at level `D`, plus the indicator
of the boundary set between the levels `D^{1/θ}` and `D^θ`, `θ = 1 + η`. -/
theorem boxLam_upper_le {T : Finset ℕ} (hT : Large D ε T) :
    boxLam D (1 + eta ε) (gridPt D ε) 1 (sig (fun p => boxIdx D ε p) T) ≤
      rosserUpper D T + if Bdry (D ^ (1 / (1 + eta ε))) (D ^ (1 + eta ε)) 1 T then 1 else 0 := by
  have hD := hT.one_lt
  have hε := hT.pos
  have hD0 : 0 < D := by linarith
  unfold rosserUpper rosserLam boxLam
  rw [card_sig]
  rcases Nat.even_or_odd T.card with he | ho
  · have hlev : (T.card + 1) % 2 = 1 := by rcases he with ⟨j, hj⟩; omega
    rw [if_pos hlev]
    by_cases hr : rosserAdm D 1 1 T
    · rw [if_pos hr]
      split_ifs <;> simp [Even.neg_one_pow he] <;> linarith
    · rw [if_neg hr]
      by_cases hs : sigAdm D (gridPt D ε) 1 (sig (fun p => boxIdx D ε p) T)
      · have h1 : rosserAdm (D ^ (1 + eta ε)) 1 1 T := by
          refine rosserAdm_of_sigAdm hT (Real.rpow_pos_of_pos hD0 _) ?_
          rw [rpow_theta_inv hD hε]; exact hs
        have h2 : ¬ rosserAdm (D ^ (1 / (1 + eta ε))) 1 1 T := fun h =>
          hr (rosserAdm_mono_level (rpow_inv_le hD hε) h)
        rw [if_pos hs, if_pos ⟨h1, h2⟩, Even.neg_one_pow he]; norm_num
      · rw [if_neg hs]
        split_ifs <;> norm_num
  · have hlev : ¬ (T.card + 1) % 2 = 1 := by rcases ho with ⟨j, hj⟩; omega
    rw [if_neg hlev]
    by_cases hr : rosserAdm D 1 1 T
    · rw [if_pos hr]
      by_cases hs : sigAdm (D ^ (1 / (1 + eta ε))) (gridPt D ε) 1
          (sig (fun p => boxIdx D ε p) T)
      · rw [if_pos hs]
        split_ifs <;> simp [Odd.neg_one_pow ho]
      · rw [if_neg hs]
        have h1 : rosserAdm (D ^ (1 + eta ε)) 1 1 T :=
          rosserAdm_mono_level (le_rpow_theta hD hε) hr
        have h2 : ¬ rosserAdm (D ^ (1 / (1 + eta ε))) 1 1 T := fun h => hs (sigAdm_of_rosserAdm hT h)
        rw [if_pos ⟨h1, h2⟩, Odd.neg_one_pow ho]; norm_num
    · rw [if_neg hr]
      split_ifs <;> simp [Odd.neg_one_pow ho]

/-- The boxed lower weight is at least Rosser's lower weight at level `D`, minus the indicator
of the boundary set. -/
theorem boxLam_lower_ge {T : Finset ℕ} (hT : Large D ε T) :
    rosserLower D T - (if Bdry (D ^ (1 / (1 + eta ε))) (D ^ (1 + eta ε)) 0 T then 1 else 0) ≤
      boxLam D (1 + eta ε) (gridPt D ε) 0 (sig (fun p => boxIdx D ε p) T) := by
  have hD := hT.one_lt
  have hε := hT.pos
  have hD0 : 0 < D := by linarith
  unfold rosserLower rosserLam boxLam
  rw [card_sig]
  rcases Nat.even_or_odd T.card with he | ho
  · have hlev : ¬ (T.card + 0) % 2 = 1 := by rcases he with ⟨j, hj⟩; omega
    rw [if_neg hlev]
    by_cases hr : rosserAdm D 0 1 T
    · rw [if_pos hr]
      by_cases hs : sigAdm (D ^ (1 / (1 + eta ε))) (gridPt D ε) 0
          (sig (fun p => boxIdx D ε p) T)
      · rw [if_pos hs]
        split_ifs <;> simp [Even.neg_one_pow he] <;> linarith
      · rw [if_neg hs]
        have h1 : rosserAdm (D ^ (1 + eta ε)) 0 1 T :=
          rosserAdm_mono_level (le_rpow_theta hD hε) hr
        have h2 : ¬ rosserAdm (D ^ (1 / (1 + eta ε))) 0 1 T := fun h => hs (sigAdm_of_rosserAdm hT h)
        rw [if_pos ⟨h1, h2⟩, Even.neg_one_pow he]; norm_num
    · rw [if_neg hr]
      split_ifs <;> simp [Even.neg_one_pow he] <;> linarith
  · have hlev : (T.card + 0) % 2 = 1 := by rcases ho with ⟨j, hj⟩; omega
    rw [if_pos hlev]
    by_cases hr : rosserAdm D 0 1 T
    · rw [if_pos hr, if_pos (sigAdm_of_rosserAdm hT hr)]
      split_ifs <;> simp [Odd.neg_one_pow ho] <;> linarith
    · rw [if_neg hr]
      by_cases hs : sigAdm D (gridPt D ε) 0 (sig (fun p => boxIdx D ε p) T)
      · have h1 : rosserAdm (D ^ (1 + eta ε)) 0 1 T := by
          refine rosserAdm_of_sigAdm hT (Real.rpow_pos_of_pos hD0 _) ?_
          rw [rpow_theta_inv hD hε]; exact hs
        have h2 : ¬ rosserAdm (D ^ (1 / (1 + eta ε))) 0 1 T := fun h =>
          hr (rosserAdm_mono_level (rpow_inv_le hD hε) h)
        rw [if_pos hs, if_pos ⟨h1, h2⟩, Odd.neg_one_pow ho]; norm_num
      · rw [if_neg hs]
        split_ifs <;> simp [Odd.neg_one_pow ho] <;> linarith

end Levels

/-! ### The mass of the shell -/

section Mass

open LinearSieveMain (Vb Vb_nonneg Vb_pos Vb_antitone sum_delta_Vb)

variable {P : Finset ℕ} {δ : ℕ → ℝ}

/-- The shell condition on a set `T`: a prime `q ∈ T` whose running product `(∏_{r>q} r)·q³` lies
in `[lo, hi)`. -/
def ShellP (lo hi : ℝ) (T : Finset ℕ) : Prop :=
  ∃ q ∈ T, lo ≤ (((∏ r ∈ T.filter (fun r => q < r), r) * q ^ 3 : ℕ) : ℝ) ∧
    (((∏ r ∈ T.filter (fun r => q < r), r) * q ^ 3 : ℕ) : ℝ) < hi

theorem Bdry_shellP {lo hi : ℝ} {k : ℕ} {T : Finset ℕ} (h : Bdry lo hi k T) : ShellP lo hi T :=
  Bdry_shell h

/-- The window sum: the primes of `P` in `[a, b)` have `δ`-mass at most `V(a)/V(b) − 1`. -/
theorem window_sum_le (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) {a b K : ℝ} (hab : a ≤ b)
    (hK : Vb P δ a ≤ K * Vb P δ b) :
    ∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), δ p ≤ K - 1 := by
  have hV := Vb_pos hδ b
  have h1 : (∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), δ p) * Vb P δ b ≤
      Vb P δ a - Vb P δ b := by
    rw [← sum_delta_Vb P δ hab, sum_mul]
    refine sum_le_sum fun p hp => ?_
    have hp' := mem_filter.mp hp
    exact mul_le_mul_of_nonneg_left (Vb_antitone hδ hp'.2.2.le) (hδ p hp'.1).1
  have h2 : (∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), δ p) * Vb P δ b ≤
      (K - 1) * Vb P δ b := by linarith
  exact le_of_mul_le_mul_right h2 hV

/-- The logarithmic width of the shell over `3 log u`. -/
noncomputable def shellRho (lo hi u : ℝ) : ℝ := (Real.log hi - Real.log lo) / (3 * Real.log u)

theorem shellRho_nonneg {lo hi u : ℝ} (hu : 1 < u) (hlo : 0 < lo) (h : lo ≤ hi) :
    0 ≤ shellRho lo hi u := by
  unfold shellRho
  have := Real.log_le_log hlo h
  have := Real.log_pos hu
  positivity

/-- **The shell window** (Iwaniec p. 319, the display before (33)): for a fixed `m ⩾ 1`, the primes
`q ∈ P` with `q ⩾ u` and `lo ⩽ m q³ < hi` have `δ`-mass at most `(1 + ε₁)(1 + ρ) − 1`, where
`ρ = (log hi − log lo)/(3 log u)` is the width of the shell. -/
theorem shell_window_sum_le (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) {e1 : ℝ} (he1 : 0 ≤ e1)
    (hdim : ∀ u v, 1 < u → u ≤ v → Vb P δ u ≤ (1 + e1) * (Real.log v / Real.log u) * Vb P δ v)
    {u lo hi : ℝ} (hu : 1 < u) (hlo : 0 < lo) (hlohi : lo ≤ hi) {m : ℕ} (hm : 0 < m) :
    ∑ q ∈ P.filter (fun q : ℕ => u ≤ (q : ℝ)),
      (if lo ≤ ((m * q ^ 3 : ℕ) : ℝ) ∧ ((m * q ^ 3 : ℕ) : ℝ) < hi then δ q else 0) ≤
        (1 + e1) * (1 + shellRho lo hi u) - 1 := by
  have hρ := shellRho_nonneg hu hlo hlohi
  have hw0 : 0 ≤ (1 + e1) * (1 + shellRho lo hi u) - 1 := by nlinarith
  rw [← sum_filter]
  set S := (P.filter (fun q : ℕ => u ≤ (q : ℝ))).filter
    (fun q => lo ≤ ((m * q ^ 3 : ℕ) : ℝ) ∧ ((m * q ^ 3 : ℕ) : ℝ) < hi) with hS
  by_cases hne : S.Nonempty
  · obtain ⟨q0, hq0⟩ := hne
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    set a : ℝ := max u (Real.exp ((Real.log lo - Real.log m) / 3)) with ha
    set b : ℝ := Real.exp ((Real.log hi - Real.log m) / 3) with hb
    have hlu := Real.log_pos hu
    have hua : u ≤ a := le_max_left _ _
    have hea : Real.exp ((Real.log lo - Real.log m) / 3) ≤ a := le_max_right _ _
    -- membership in the window
    have hmem : ∀ q ∈ S, a ≤ (q : ℝ) ∧ (q : ℝ) < b := by
      intro q hq
      have hq' := mem_filter.mp hq
      have hq1 := mem_filter.mp hq'.1
      have hqu : u ≤ (q : ℝ) := hq1.2
      have hq0' : (0 : ℝ) < q := by linarith
      have hc : ((m * q ^ 3 : ℕ) : ℝ) = m * (q : ℝ) ^ 3 := by push_cast; ring
      have hpos : (0 : ℝ) < m * (q : ℝ) ^ 3 := by positivity
      have hlog : Real.log (m * (q : ℝ) ^ 3) = Real.log m + 3 * Real.log q := by
        rw [Real.log_mul hm'.ne' (by positivity), Real.log_pow]; push_cast; ring
      refine ⟨max_le hqu ?_, ?_⟩
      · rw [← Real.log_le_log_iff (Real.exp_pos _) hq0', Real.log_exp]
        have := Real.log_le_log hlo (hc ▸ hq'.2.1)
        linarith
      · rw [hb, ← Real.log_lt_log_iff hq0' (Real.exp_pos _), Real.log_exp]
        have := Real.log_lt_log hpos (hc ▸ hq'.2.2)
        linarith
    obtain ⟨hq0a, hq0b⟩ := hmem q0 hq0
    have hab : a ≤ b := (hq0a.trans hq0b.le)
    have hsub : S ⊆ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b) := by
      intro q hq
      have hq' := mem_filter.mp hq
      exact mem_filter.mpr ⟨(mem_filter.mp hq'.1).1, hmem q hq⟩
    have hau : 1 < a := lt_of_lt_of_le hu hua
    have hla : 0 < Real.log a := Real.log_pos hau
    have hlau : Real.log u ≤ Real.log a := Real.log_le_log (by linarith) hua
    have hlea : (Real.log lo - Real.log m) / 3 ≤ Real.log a := by
      have := Real.log_le_log (Real.exp_pos _) hea
      rwa [Real.log_exp] at this
    have hlb : Real.log b = (Real.log hi - Real.log m) / 3 := by rw [hb, Real.log_exp]
    have ht : Real.log b ≤ Real.log a + (Real.log hi - Real.log lo) / 3 := by
      rw [hlb]; linarith
    have hratio : Real.log b / Real.log a ≤ 1 + shellRho lo hi u := by
      have h1 : Real.log b / Real.log a ≤ 1 + ((Real.log hi - Real.log lo) / 3) / Real.log a := by
        rw [div_le_iff₀ hla]
        have : (1 + ((Real.log hi - Real.log lo) / 3) / Real.log a) * Real.log a =
            Real.log a + (Real.log hi - Real.log lo) / 3 := by field_simp
        rw [this]; exact ht
      have hnum : 0 ≤ (Real.log hi - Real.log lo) / 3 := by
        have := Real.log_le_log hlo hlohi
        linarith
      have h2 : ((Real.log hi - Real.log lo) / 3) / Real.log a ≤
          ((Real.log hi - Real.log lo) / 3) / Real.log u :=
        div_le_div_of_nonneg_left hnum hlu hlau
      have h3 : ((Real.log hi - Real.log lo) / 3) / Real.log u = shellRho lo hi u := by
        unfold shellRho; field_simp
      linarith
    have hK := hdim a b hau hab
    have hK' : Vb P δ a ≤ ((1 + e1) * (1 + shellRho lo hi u)) * Vb P δ b := by
      have hVb := Vb_nonneg hδ b
      calc Vb P δ a ≤ (1 + e1) * (Real.log b / Real.log a) * Vb P δ b := hK
        _ ≤ ((1 + e1) * (1 + shellRho lo hi u)) * Vb P δ b := by
          refine mul_le_mul_of_nonneg_right ?_ hVb
          exact mul_le_mul_of_nonneg_left hratio (by linarith)
    calc ∑ q ∈ S, δ q ≤ ∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), δ p :=
          sum_le_sum_of_subset_of_nonneg hsub fun i hi _ =>
            (hδ i (mem_filter.mp hi).1).1
      _ ≤ _ := window_sum_le hδ hab hK'
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, sum_empty]
    exact hw0

/-- Splitting a set at one of its elements. -/
theorem split_at {T : Finset ℕ} {q : ℕ} (hq : q ∈ T) :
    T = insert q (T.filter (fun r => q < r) ∪ T.filter (fun r => r < q)) := by
  ext r
  simp only [mem_insert, mem_union, mem_filter]
  constructor
  · intro hr
    rcases lt_trichotomy r q with h | h | h
    · exact Or.inr (Or.inr ⟨hr, h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨hr, h⟩)
  · rintro (rfl | ⟨hr, _⟩ | ⟨hr, _⟩)
    · exact hq
    · exact hr
    · exact hr

theorem split_at_notMem (T : Finset ℕ) (q : ℕ) :
    q ∉ T.filter (fun r => q < r) ∪ T.filter (fun r => r < q) := by
  simp [mem_union, mem_filter]

theorem split_at_disjoint (T : Finset ℕ) (q : ℕ) :
    Disjoint (T.filter (fun r => q < r)) (T.filter (fun r => r < q)) := by
  rw [Finset.disjoint_left]
  intro r h1 h2
  have := (mem_filter.mp h1).2
  have := (mem_filter.mp h2).2
  omega

theorem prod_split_at (f : ℕ → ℝ) {T : Finset ℕ} {q : ℕ} (hq : q ∈ T) :
    ∏ r ∈ T, f r = f q * ((∏ r ∈ T.filter (fun r => q < r), f r) *
      ∏ r ∈ T.filter (fun r => r < q), f r) := by
  conv_lhs => rw [split_at hq]
  rw [prod_insert (split_at_notMem T q), prod_union (split_at_disjoint T q)]

/-- **The mass of the shell sets** (Iwaniec p. 319, the factorisation `q = m·p·n`): the sets `T`
of primes `⩾ u` with a tested prime whose running product is in `[lo, hi)` have total `∏δ`-mass at
most `Π_L²·((1 + ε₁)(1 + ρ) − 1)`, `Π_L = ∏_{p ⩾ u}(1 + δ p)`. -/
theorem shell_mass_le (hP : ∀ p ∈ P, p.Prime) (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) {e1 : ℝ}
    (he1 : 0 ≤ e1)
    (hdim : ∀ u v, 1 < u → u ≤ v → Vb P δ u ≤ (1 + e1) * (Real.log v / Real.log u) * Vb P δ v)
    {u lo hi : ℝ} (hu : 1 < u) (hlo : 0 < lo) (hlohi : lo ≤ hi) :
    ∑ T ∈ (P.filter (fun p : ℕ => u ≤ (p : ℝ))).powerset,
        (if ShellP lo hi T then ∏ p ∈ T, δ p else 0) ≤
      (∏ p ∈ P.filter (fun p : ℕ => u ≤ (p : ℝ)), (1 + δ p)) ^ 2 *
        ((1 + e1) * (1 + shellRho lo hi u) - 1) := by
  set R := P.filter (fun p : ℕ => u ≤ (p : ℝ)) with hR
  have hRδ : ∀ p ∈ R, 0 ≤ δ p ∧ δ p < 1 := fun p hp => hδ p (mem_filter.mp hp).1
  have hRpos : ∀ p ∈ R, 0 < p := fun p hp => (hP p (mem_filter.mp hp).1).pos
  set w := (1 + e1) * (1 + shellRho lo hi u) - 1 with hwdef
  have hρ := shellRho_nonneg hu hlo hlohi
  have hw0 : 0 ≤ w := by rw [hwdef]; nlinarith
  -- the choice of the tested prime
  set qf : Finset ℕ → ℕ := fun T => if h : ShellP lo hi T then Classical.choose h else 0 with hqf
  have hspec : ∀ T, ShellP lo hi T → qf T ∈ T ∧
      lo ≤ (((∏ r ∈ T.filter (fun r => qf T < r), r) * (qf T) ^ 3 : ℕ) : ℝ) ∧
      (((∏ r ∈ T.filter (fun r => qf T < r), r) * (qf T) ^ 3 : ℕ) : ℝ) < hi := by
    intro T h
    simp only [hqf, dif_pos h]
    exact Classical.choose_spec h
  let g : (Finset ℕ × ℕ) × Finset ℕ → ℝ := fun x => (∏ p ∈ x.1.1, δ p) * δ x.1.2 * ∏ p ∈ x.2, δ p
  let ψ : Finset ℕ → (Finset ℕ × ℕ) × Finset ℕ := fun T =>
    ((T.filter (fun r => qf T < r), qf T), T.filter (fun r => r < qf T))
  let I := ((R.powerset ×ˢ R) ×ˢ R.powerset).filter (fun x =>
    lo ≤ (((∏ r ∈ x.1.1, r) * x.1.2 ^ 3 : ℕ) : ℝ) ∧
      (((∏ r ∈ x.1.1, r) * x.1.2 ^ 3 : ℕ) : ℝ) < hi)
  set B := R.powerset.filter (fun T => ShellP lo hi T) with hB
  have hLHS : ∑ T ∈ R.powerset, (if ShellP lo hi T then ∏ p ∈ T, δ p else 0) =
      ∑ T ∈ B, ∏ p ∈ T, δ p := by rw [hB, sum_filter]
  have hg0 : ∀ x ∈ I, 0 ≤ g x := by
    intro x hx
    have hx' := (mem_filter.mp hx).1
    have h1 := mem_product.mp hx'
    have h2 := mem_product.mp h1.1
    have hM : ∀ p ∈ x.1.1, 0 ≤ δ p := fun p hp =>
      (hRδ p (mem_powerset.mp h2.1 hp)).1
    have hN : ∀ p ∈ x.2, 0 ≤ δ p := fun p hp => (hRδ p (mem_powerset.mp h1.2 hp)).1
    exact mul_nonneg (mul_nonneg (prod_nonneg hM) (hRδ _ h2.2).1) (prod_nonneg hN)
  have hf : ∀ T ∈ B, ∏ p ∈ T, δ p = g (ψ T) := by
    intro T hT
    have hsh := (mem_filter.mp hT).2
    have hq := (hspec T hsh).1
    simp only [g, ψ]
    rw [prod_split_at δ hq]; ring
  have hinj : Set.InjOn ψ (B : Set (Finset ℕ)) := by
    intro T hT T' hT' h
    have hsh := (mem_filter.mp hT).2
    have hsh' := (mem_filter.mp hT').2
    have hq := (hspec T hsh).1
    have hq' := (hspec T' hsh').1
    simp only [ψ, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rw [h2] at h1 h3
    calc T = insert (qf T) (T.filter (fun r => qf T < r) ∪ T.filter (fun r => r < qf T)) :=
          split_at hq
      _ = insert (qf T') (T'.filter (fun r => qf T' < r) ∪ T'.filter (fun r => r < qf T')) := by
          rw [h2, h1, h3]
      _ = T' := (split_at hq').symm
  have hsub : B.image ψ ⊆ I := by
    intro x hx
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hx
    have hT' := mem_filter.mp hT
    have hTR : T ⊆ R := mem_powerset.mp hT'.1
    obtain ⟨hq, hc1, hc2⟩ := hspec T hT'.2
    refine mem_filter.mpr ⟨?_, hc1, hc2⟩
    refine mem_product.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr ?_, hTR hq⟩, mem_powerset.mpr ?_⟩
    · exact (filter_subset _ _).trans hTR
    · exact (filter_subset _ _).trans hTR
  have hstep1 : ∑ T ∈ B, ∏ p ∈ T, δ p ≤ ∑ x ∈ I, g x := by
    calc ∑ T ∈ B, ∏ p ∈ T, δ p = ∑ T ∈ B, g (ψ T) := sum_congr rfl hf
      _ = ∑ x ∈ B.image ψ, g x := (sum_image hinj).symm
      _ ≤ ∑ x ∈ I, g x := sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => hg0 x hx
  -- the sum over the triples
  have hPi : ∑ N ∈ R.powerset, ∏ p ∈ N, δ p = ∏ p ∈ R, (1 + δ p) := (prod_one_add R).symm
  have hstep2 : ∑ x ∈ I, g x ≤ (∏ p ∈ R, (1 + δ p)) ^ 2 * w := by
    have e1' : ∑ x ∈ I, g x = ∑ M ∈ R.powerset, (∑ q ∈ R,
        (if lo ≤ (((∏ r ∈ M, r) * q ^ 3 : ℕ) : ℝ) ∧ (((∏ r ∈ M, r) * q ^ 3 : ℕ) : ℝ) < hi then
          (∏ p ∈ M, δ p) * δ q else 0)) * ∑ N ∈ R.powerset, ∏ p ∈ N, δ p := by
      simp only [I, sum_filter, sum_product]
      refine sum_congr rfl fun M _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun q _ => ?_
      by_cases hc : lo ≤ (((∏ r ∈ M, r) * q ^ 3 : ℕ) : ℝ) ∧
          (((∏ r ∈ M, r) * q ^ 3 : ℕ) : ℝ) < hi
      · simp only [if_pos hc, g]
        rw [← mul_sum]
      · simp only [if_neg hc]
        simp
    rw [e1', hPi]
    have e2 : ∀ M ∈ R.powerset, ∑ q ∈ R,
        (if lo ≤ (((∏ r ∈ M, r) * q ^ 3 : ℕ) : ℝ) ∧ (((∏ r ∈ M, r) * q ^ 3 : ℕ) : ℝ) < hi then
          (∏ p ∈ M, δ p) * δ q else 0) ≤ (∏ p ∈ M, δ p) * w := by
      intro M hM
      have hMpos : 0 < ∏ r ∈ M, r :=
        prod_pos fun r hr => hRpos r (mem_powerset.mp hM hr)
      have := shell_window_sum_le hδ he1 hdim hu hlo hlohi hMpos
      have e3 : ∑ q ∈ R, (if lo ≤ (((∏ r ∈ M, r) * q ^ 3 : ℕ) : ℝ) ∧
          (((∏ r ∈ M, r) * q ^ 3 : ℕ) : ℝ) < hi then (∏ p ∈ M, δ p) * δ q else 0) =
          (∏ p ∈ M, δ p) * ∑ q ∈ R, (if lo ≤ (((∏ r ∈ M, r) * q ^ 3 : ℕ) : ℝ) ∧
            (((∏ r ∈ M, r) * q ^ 3 : ℕ) : ℝ) < hi then δ q else 0) := by
        rw [mul_sum]
        refine sum_congr rfl fun q _ => ?_
        split_ifs <;> simp
      rw [e3]
      exact mul_le_mul_of_nonneg_left this (prod_nonneg fun p hp =>
        (hRδ p (mem_powerset.mp hM hp)).1)
    calc ∑ M ∈ R.powerset, (∑ q ∈ R,
          (if lo ≤ (((∏ r ∈ M, r) * q ^ 3 : ℕ) : ℝ) ∧
            (((∏ r ∈ M, r) * q ^ 3 : ℕ) : ℝ) < hi then (∏ p ∈ M, δ p) * δ q else 0)) *
            ∏ p ∈ R, (1 + δ p)
        ≤ ∑ M ∈ R.powerset, ((∏ p ∈ M, δ p) * w) * ∏ p ∈ R, (1 + δ p) := by
          refine sum_le_sum fun M hM => ?_
          refine mul_le_mul_of_nonneg_right (e2 M hM) (prod_nonneg fun p hp => ?_)
          linarith [(hRδ p hp).1]
      _ = (∏ p ∈ R, (1 + δ p)) ^ 2 * w := by
          rw [← sum_mul, ← sum_mul, hPi]; ring
  rw [hLHS]
  exact hstep1.trans hstep2

end Mass

/-! ### Splitting at `u`: the dimension hypothesis for the large and the small primes -/

section Split

open LinearSieveMain (Vb Vb_nonneg Vb_pos Vb_antitone)

variable {P : Finset ℕ} {δ : ℕ → ℝ}

/-- The sum over the powerset of a disjoint union factorises. -/
theorem sum_powerset_union {A B : Finset ℕ} (h : Disjoint A B) (F : Finset ℕ → ℝ) :
    ∑ S ∈ (A ∪ B).powerset, F S = ∑ X ∈ A.powerset, ∑ Y ∈ B.powerset, F (X ∪ Y) := by
  induction B using Finset.induction_on generalizing F with
  | empty => simp
  | insert b B hb ih =>
    have hbA : b ∉ A := fun hbA => (Finset.disjoint_left.mp h hbA) (mem_insert_self b B)
    have hAB : Disjoint A B := Finset.disjoint_of_subset_right (subset_insert b B) h
    have hb' : b ∉ A ∪ B := by simp [hb, hbA]
    rw [Finset.union_insert, sum_powerset_insert hb', ih hAB, ih hAB (fun S => F (insert b S))]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun X _ => ?_
    rw [sum_powerset_insert hb (fun Y => F (X ∪ Y))]
    congr 1
    refine sum_congr rfl fun Y _ => ?_
    rw [Finset.union_insert]

theorem Vb_union {A B : Finset ℕ} (h : Disjoint A B) (x : ℝ) :
    Vb (A ∪ B) δ x = Vb A δ x * Vb B δ x := by
  unfold Vb
  rw [Finset.filter_union, prod_union]
  exact Finset.disjoint_filter_filter h

/-- The primes of `P` at or above `u` and below `u` are disjoint, with union `P`. -/
theorem large_small_disjoint (P : Finset ℕ) (u : ℝ) :
    Disjoint (P.filter (fun p : ℕ => u ≤ (p : ℝ))) (P.filter (fun p : ℕ => ¬ u ≤ (p : ℝ))) :=
  Finset.disjoint_filter_filter_not P P _

theorem large_small_union (P : Finset ℕ) (u : ℝ) :
    P.filter (fun p : ℕ => u ≤ (p : ℝ)) ∪ P.filter (fun p : ℕ => ¬ u ≤ (p : ℝ)) = P :=
  Finset.filter_union_filter_not_eq _ _

theorem Vb_small_of_le (hu : u ≤ x) :
    Vb (P.filter (fun p : ℕ => ¬ u ≤ (p : ℝ))) δ x = ∏ p ∈ P.filter (fun p : ℕ => ¬ u ≤ (p : ℝ)), (1 - δ p) := by
  unfold Vb
  congr 1
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hp, hpu⟩, _⟩; exact ⟨hp, hpu⟩
  · rintro ⟨hp, hpu⟩; exact ⟨⟨hp, hpu⟩, by linarith [not_le.mp hpu]⟩

theorem Vb_large_of_lt (hx : x ≤ u) :
    Vb (P.filter (fun p : ℕ => u ≤ (p : ℝ))) δ x = 1 := by
  unfold Vb
  rw [prod_eq_one]
  intro p hp
  have := mem_filter.mp hp
  have h1 := (mem_filter.mp this.1).2
  linarith [this.2]

theorem Vb_small_of_ge (hx : x ≤ u) :
    Vb (P.filter (fun p : ℕ => ¬ u ≤ (p : ℝ))) δ x = Vb P δ x := by
  unfold Vb
  congr 1
  ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨⟨hp, _⟩, h⟩; exact ⟨hp, h⟩
  · rintro ⟨hp, h⟩; exact ⟨⟨hp, by linarith⟩, h⟩

theorem Vb_split_P (P : Finset ℕ) (δ : ℕ → ℝ) (u x : ℝ) :
    Vb P δ x = Vb (P.filter (fun p : ℕ => u ≤ (p : ℝ))) δ x *
      Vb (P.filter (fun p : ℕ => ¬ u ≤ (p : ℝ))) δ x := by
  conv_lhs => rw [← large_small_union P u]
  exact Vb_union (large_small_disjoint P u) x

theorem small_prod_pos (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) (u : ℝ) :
    0 < ∏ p ∈ P.filter (fun p : ℕ => ¬ u ≤ (p : ℝ)), (1 - δ p) :=
  prod_pos fun p hp => by linarith [(hδ p (mem_filter.mp hp).1).2]

theorem ratio_ge_one {e1 u' v : ℝ} (he1 : 0 ≤ e1) (hu' : 1 < u') (h : u' ≤ v) :
    1 ≤ (1 + e1) * (Real.log v / Real.log u') := by
  have hl := Real.log_pos hu'
  have h1 : 1 ≤ Real.log v / Real.log u' := by
    rw [le_div_iff₀ hl]; linarith [Real.log_le_log (by linarith) h]
  nlinarith

/-- The dimension hypothesis for the large primes `p ⩾ u`. -/
theorem hdim_large (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) {e1 : ℝ} (he1 : 0 ≤ e1)
    (hdim : ∀ u v, 1 < u → u ≤ v → Vb P δ u ≤ (1 + e1) * (Real.log v / Real.log u) * Vb P δ v)
    {u : ℝ} (hu : 1 < u) :
    ∀ u' v, 1 < u' → u' ≤ v →
      Vb (P.filter (fun p : ℕ => u ≤ (p : ℝ))) δ u' ≤
        (1 + e1) * (Real.log v / Real.log u') * Vb (P.filter (fun p : ℕ => u ≤ (p : ℝ))) δ v := by
  intro u' v hu' hu'v
  set VS := ∏ p ∈ P.filter (fun p : ℕ => ¬ u ≤ (p : ℝ)), (1 - δ p) with hVS
  have hVS0 := small_prod_pos hδ u
  by_cases hvu : v < u
  · rw [Vb_large_of_lt (hu'v.trans hvu.le), Vb_large_of_lt hvu.le]
    have := ratio_ge_one he1 hu' hu'v
    linarith
  · push Not at hvu
    by_cases hu'u : u' < u
    · rw [Vb_large_of_lt hu'u.le]
      have h1 := hdim u v hu hvu
      rw [Vb_split_P P δ u u, Vb_split_P P δ u v, Vb_large_of_lt le_rfl,
        Vb_small_of_le le_rfl, Vb_small_of_le hvu] at h1
      rw [← hVS] at h1
      have h2 : 1 ≤ (1 + e1) * (Real.log v / Real.log u) *
          Vb (P.filter (fun p : ℕ => u ≤ (p : ℝ))) δ v := by
        have : VS * 1 ≤ VS * ((1 + e1) * (Real.log v / Real.log u) *
            Vb (P.filter (fun p : ℕ => u ≤ (p : ℝ))) δ v) := by nlinarith
        exact le_of_mul_le_mul_left this hVS0
      have h3 : Real.log v / Real.log u ≤ Real.log v / Real.log u' := by
        have hlv : 0 ≤ Real.log v := Real.log_nonneg (by linarith)
        exact div_le_div_of_nonneg_left hlv (Real.log_pos hu') (Real.log_le_log (by linarith) hu'u.le)
      have hVL := Vb_nonneg (P := P.filter (fun p : ℕ => u ≤ (p : ℝ)))
        (fun p hp => hδ p (mem_filter.mp hp).1) v
      calc (1 : ℝ) ≤ _ := h2
        _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hVL
          exact mul_le_mul_of_nonneg_left h3 (by linarith)
    · push Not at hu'u
      have h1 := hdim u' v hu' hu'v
      rw [Vb_split_P P δ u u', Vb_split_P P δ u v, Vb_small_of_le hu'u,
        Vb_small_of_le hvu] at h1
      rw [← hVS] at h1
      have : (Vb (P.filter (fun p : ℕ => u ≤ (p : ℝ))) δ u') * VS ≤
          ((1 + e1) * (Real.log v / Real.log u') *
            Vb (P.filter (fun p : ℕ => u ≤ (p : ℝ))) δ v) * VS := by nlinarith
      exact le_of_mul_le_mul_right this hVS0

/-- The dimension hypothesis for the small primes `p < u`. -/
theorem hdim_small (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) {e1 : ℝ} (he1 : 0 ≤ e1)
    (hdim : ∀ u v, 1 < u → u ≤ v → Vb P δ u ≤ (1 + e1) * (Real.log v / Real.log u) * Vb P δ v)
    {u : ℝ} (hu : 1 < u) :
    ∀ u' v, 1 < u' → u' ≤ v →
      Vb (P.filter (fun p : ℕ => ¬ u ≤ (p : ℝ))) δ u' ≤
        (1 + e1) * (Real.log v / Real.log u') *
          Vb (P.filter (fun p : ℕ => ¬ u ≤ (p : ℝ))) δ v := by
  intro u' v hu' hu'v
  set VS := ∏ p ∈ P.filter (fun p : ℕ => ¬ u ≤ (p : ℝ)), (1 - δ p) with hVS
  have hVS0 := small_prod_pos hδ u
  by_cases hvu : v ≤ u
  · rw [Vb_small_of_ge hvu, Vb_small_of_ge (hu'v.trans hvu)]
    exact hdim u' v hu' hu'v
  · push Not at hvu
    rw [Vb_small_of_le hvu.le, ← hVS]
    by_cases hu'u : u' ≤ u
    · rw [Vb_small_of_ge hu'u]
      have h1 := hdim u' u hu' hu'u
      have h2 : Vb P δ u = VS := by
        rw [← Vb_small_of_ge (le_refl u) (P := P) (δ := δ), Vb_small_of_le le_rfl]
      rw [h2] at h1
      have h3 : Real.log u / Real.log u' ≤ Real.log v / Real.log u' :=
        div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hvu.le)
          (Real.log_pos hu').le
      calc Vb P δ u' ≤ (1 + e1) * (Real.log u / Real.log u') * VS := h1
        _ ≤ _ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h3 (by linarith)) hVS0.le
    · push Not at hu'u
      rw [Vb_small_of_le hu'u.le, ← hVS]
      have := ratio_ge_one he1 hu' hu'v
      nlinarith

end Split

/-! ### The sum over the powerset, split into large and small primes -/

section Assembly

open LinearSieveMain (Vb Vb_nonneg Vb_pos)

variable {P : Finset ℕ} {δ : ℕ → ℝ} {D ε : ℝ}

theorem largePart_union {T U : Finset ℕ} (hT : ∀ p ∈ T, gridPt D ε 0 ≤ (p : ℝ))
    (hU : ∀ p ∈ U, ¬ gridPt D ε 0 ≤ (p : ℝ)) : largePart D ε (T ∪ U) = T := by
  ext p
  simp only [largePart, mem_filter, mem_union]
  constructor
  · rintro ⟨h | h, hp⟩
    · exact h
    · exact absurd hp (hU p h)
  · intro h; exact ⟨Or.inl h, hT p h⟩

theorem smallPart_union {T U : Finset ℕ} (hT : ∀ p ∈ T, gridPt D ε 0 ≤ (p : ℝ))
    (hU : ∀ p ∈ U, ¬ gridPt D ε 0 ≤ (p : ℝ)) : smallPart D ε (T ∪ U) = U := by
  ext p
  simp only [smallPart, mem_filter, mem_union]
  constructor
  · rintro ⟨h | h, hp⟩
    · exact absurd (hT p h) hp
    · exact h
  · intro h; exact ⟨Or.inr h, hU p h⟩

theorem disjoint_large_small {T U : Finset ℕ} (hT : ∀ p ∈ T, gridPt D ε 0 ≤ (p : ℝ))
    (hU : ∀ p ∈ U, ¬ gridPt D ε 0 ≤ (p : ℝ)) : Disjoint T U := by
  rw [Finset.disjoint_left]
  intro p h1 h2
  exact hU p h2 (hT p h1)

theorem mem_largePart_ge {T : Finset ℕ} (hT : T ⊆ largePart D ε P) :
    ∀ p ∈ T, gridPt D ε 0 ≤ (p : ℝ) := fun p hp => (mem_filter.mp (hT hp)).2

theorem mem_smallPart_lt {U : Finset ℕ} (hU : U ⊆ smallPart D ε P) :
    ∀ p ∈ U, ¬ gridPt D ε 0 ≤ (p : ℝ) := fun p hp => (mem_filter.mp (hU hp)).2

/-- The inner sum of the upper main term: the large part `T` fixes the coefficient `c`, and the
small part is summed by Rosser's weights at level `D^ε`. -/
theorem inner_upper {T : Finset ℕ} (hT : T ⊆ largePart D ε P) :
    ∑ U ∈ (smallPart D ε P).powerset, boxUpperW D ε (T ∪ U) * ∏ p ∈ T ∪ U, δ p =
      boxCoef D ε 1 T * (∏ p ∈ T, δ p) *
        (if 0 ≤ boxCoef D ε 1 T then rosserG (D ^ ε) 1 δ (smallPart D ε P)
          else rosserG (D ^ ε) 0 δ (smallPart D ε P)) := by
  have hT' := mem_largePart_ge hT
  have key : ∀ U ∈ (smallPart D ε P).powerset,
      boxUpperW D ε (T ∪ U) * ∏ p ∈ T ∪ U, δ p =
      (boxCoef D ε 1 T * (∏ p ∈ T, δ p)) *
        (if 0 ≤ boxCoef D ε 1 T then rosserLam (D ^ ε) 1 U * ∏ p ∈ U, δ p
          else rosserLam (D ^ ε) 0 U * ∏ p ∈ U, δ p) := by
    intro U hU
    have hU' := mem_smallPart_lt (mem_powerset.mp hU)
    rw [prod_union (disjoint_large_small hT' hU')]
    unfold boxUpperW
    rw [largePart_union hT' hU', smallPart_union hT' hU']
    split_ifs <;> simp only [rosserUpper, rosserLower] <;> ring
  rw [sum_congr rfl key, ← mul_sum]
  by_cases hc : 0 ≤ boxCoef D ε 1 T
  · simp only [if_pos hc]; rfl
  · simp only [if_neg hc]; rfl

/-- The inner sum of the lower main term. -/
theorem inner_lower {T : Finset ℕ} (hT : T ⊆ largePart D ε P) :
    ∑ U ∈ (smallPart D ε P).powerset, boxLowerW D ε (T ∪ U) * ∏ p ∈ T ∪ U, δ p =
      boxCoef D ε 0 T * (∏ p ∈ T, δ p) *
        (if 0 ≤ boxCoef D ε 0 T then rosserG (D ^ ε) 0 δ (smallPart D ε P)
          else rosserG (D ^ ε) 1 δ (smallPart D ε P)) := by
  have hT' := mem_largePart_ge hT
  have key : ∀ U ∈ (smallPart D ε P).powerset,
      boxLowerW D ε (T ∪ U) * ∏ p ∈ T ∪ U, δ p =
      (boxCoef D ε 0 T * (∏ p ∈ T, δ p)) *
        (if 0 ≤ boxCoef D ε 0 T then rosserLam (D ^ ε) 0 U * ∏ p ∈ U, δ p
          else rosserLam (D ^ ε) 1 U * ∏ p ∈ U, δ p) := by
    intro U hU
    have hU' := mem_smallPart_lt (mem_powerset.mp hU)
    rw [prod_union (disjoint_large_small hT' hU')]
    unfold boxLowerW
    rw [largePart_union hT' hU', smallPart_union hT' hU']
    split_ifs <;> simp only [rosserUpper, rosserLower] <;> ring
  rw [sum_congr rfl key, ← mul_sum]
  by_cases hc : 0 ≤ boxCoef D ε 0 T
  · simp only [if_pos hc]; rfl
  · simp only [if_neg hc]; rfl

/-- The sign trick (Iwaniec p. 317): `c·(Σφ^{sgn c})` is at most `c·V + V·e`. -/
theorem sign_bound_upper {c Gp Gm V e : ℝ} (hc : |c| ≤ 1) (hV : 0 ≤ V) (he : 0 ≤ e)
    (hGp : Gp ≤ V * (1 + e)) (hGm : V * (1 - e) ≤ Gm) :
    c * (if 0 ≤ c then Gp else Gm) ≤ c * V + V * e := by
  have h1 := (abs_le.mp hc)
  by_cases h : 0 ≤ c
  · rw [if_pos h]
    nlinarith [mul_nonneg h hV, mul_nonneg hV he]
  · rw [if_neg h]
    push Not at h
    nlinarith [mul_nonneg hV he]

theorem sign_bound_lower {c Gp Gm V e : ℝ} (hc : |c| ≤ 1) (hV : 0 ≤ V) (he : 0 ≤ e)
    (hGp : Gp ≤ V * (1 + e)) (hGm : V * (1 - e) ≤ Gm) :
    c * V - V * e ≤ c * (if 0 ≤ c then Gm else Gp) := by
  have h1 := (abs_le.mp hc)
  by_cases h : 0 ≤ c
  · rw [if_pos h]
    nlinarith [mul_nonneg h hV, mul_nonneg hV he]
  · rw [if_neg h]
    push Not at h
    nlinarith [mul_nonneg hV he]

/-- The width `w` of the boundary mass: `(1 + ε₁)(1 + ρ) − 1`, `ρ` the shell width. -/
noncomputable def shellW (D ε e1 : ℝ) : ℝ :=
  (1 + e1) * (1 + shellRho (D ^ (1 / (1 + eta ε))) (D ^ (1 + eta ε)) (gridPt D ε 0)) - 1

theorem one_lt_gridPt_zero (hD : 1 < D) (hε : 0 < ε) : 1 < gridPt D ε 0 := by
  rw [gridPt_zero]
  exact Real.one_lt_rpow hD (by positivity)

theorem prod_nonneg_of_subset {T R : Finset ℕ} (hTR : T ⊆ R) (hδ : ∀ p ∈ R, 0 ≤ δ p ∧ δ p < 1) :
    0 ≤ ∏ p ∈ T, δ p := prod_nonneg fun p hp => (hδ p (hTR hp)).1

/-- **The boundary mass** over the large primes, in the form used below. -/
theorem boundary_mass_le (hD : 1 < D) (hε : 0 < ε) (hP : ∀ p ∈ P, p.Prime)
    (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) {e1 : ℝ} (he1 : 0 ≤ e1)
    (hdim : ∀ u v, 1 < u → u ≤ v → Vb P δ u ≤ (1 + e1) * (Real.log v / Real.log u) * Vb P δ v)
    (k : ℕ) :
    ∑ T ∈ (largePart D ε P).powerset,
        (if Bdry (D ^ (1 / (1 + eta ε))) (D ^ (1 + eta ε)) k T then (1 : ℝ) else 0) *
          ∏ p ∈ T, δ p ≤
      (∏ p ∈ largePart D ε P, (1 + δ p)) ^ 2 * shellW D ε e1 := by
  have hD0 : 0 < D := by linarith
  have hlo : 0 < D ^ (1 / (1 + eta ε)) := Real.rpow_pos_of_pos hD0 _
  have hlohi : D ^ (1 / (1 + eta ε)) ≤ D ^ (1 + eta ε) :=
    (rpow_inv_le hD hε).trans (le_rpow_theta hD hε)
  have hmass := shell_mass_le hP hδ he1 hdim (one_lt_gridPt_zero hD hε) hlo hlohi
  have hnn : ∀ T ∈ (largePart D ε P).powerset, 0 ≤ ∏ p ∈ T, δ p := fun T hT =>
    prod_nonneg_of_subset (mem_powerset.mp hT |>.trans (filter_subset _ _)) hδ
  refine le_trans (sum_le_sum fun T hT => ?_) hmass
  by_cases hB : Bdry (D ^ (1 / (1 + eta ε))) (D ^ (1 + eta ε)) k T
  · rw [if_pos hB, if_pos (Bdry_shellP hB), one_mul]
  · rw [if_neg hB, zero_mul]
    split_ifs
    · exact hnn T hT
    · exact le_refl _

theorem sum_prod_eq (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) (R : Finset ℕ) :
    ∑ T ∈ R.powerset, ∏ p ∈ T, δ p = ∏ p ∈ R, (1 + δ p) := (prod_one_add R).symm

/-- **The upper main term, abstractly** (Iwaniec (25), (29)–(33)): the boxed main term is at most
`V_small·(G⁺_large + Π_L²·w) + V_small·e·Π_L`, given the fundamental-lemma bounds for the small
primes. -/
theorem boxUpperMain_abstract (hD : 1 < D) (hε : 0 < ε) (hP : ∀ p ∈ P, p.Prime)
    (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) {e1 : ℝ} (he1 : 0 ≤ e1)
    (hdim : ∀ u v, 1 < u → u ≤ v → Vb P δ u ≤ (1 + e1) * (Real.log v / Real.log u) * Vb P δ v)
    {e : ℝ} (he : 0 ≤ e)
    (hGp : rosserG (D ^ ε) 1 δ (smallPart D ε P) ≤
      (∏ p ∈ smallPart D ε P, (1 - δ p)) * (1 + e))
    (hGm : (∏ p ∈ smallPart D ε P, (1 - δ p)) * (1 - e) ≤
      rosserG (D ^ ε) 0 δ (smallPart D ε P)) :
    ∑ S ∈ P.powerset, boxUpperW D ε S * ∏ p ∈ S, δ p ≤
      (∏ p ∈ smallPart D ε P, (1 - δ p)) *
          (rosserG D 1 δ (largePart D ε P) +
            (∏ p ∈ largePart D ε P, (1 + δ p)) ^ 2 * shellW D ε e1) +
        (∏ p ∈ smallPart D ε P, (1 - δ p)) * e * ∏ p ∈ largePart D ε P, (1 + δ p) := by
  set VS := ∏ p ∈ smallPart D ε P, (1 - δ p) with hVS
  have hVS0 : 0 ≤ VS := (small_prod_pos hδ (gridPt D ε 0)).le
  have hsplit : ∑ S ∈ P.powerset, boxUpperW D ε S * ∏ p ∈ S, δ p =
      ∑ T ∈ (largePart D ε P).powerset, ∑ U ∈ (smallPart D ε P).powerset,
        boxUpperW D ε (T ∪ U) * ∏ p ∈ T ∪ U, δ p := by
    have := sum_powerset_union (large_small_disjoint P (gridPt D ε 0))
      (fun S => boxUpperW D ε S * ∏ p ∈ S, δ p)
    rw [large_small_union P] at this
    exact this
  have hnn : ∀ T ∈ (largePart D ε P).powerset, 0 ≤ ∏ p ∈ T, δ p := fun T hT =>
    prod_nonneg_of_subset (mem_powerset.mp hT |>.trans (filter_subset _ _)) hδ
  have hstep1 : ∑ T ∈ (largePart D ε P).powerset, ∑ U ∈ (smallPart D ε P).powerset,
        boxUpperW D ε (T ∪ U) * ∏ p ∈ T ∪ U, δ p ≤
      ∑ T ∈ (largePart D ε P).powerset,
        (∏ p ∈ T, δ p) * (boxCoef D ε 1 T * VS + VS * e) := by
    refine sum_le_sum fun T hT => ?_
    rw [inner_upper (mem_powerset.mp hT)]
    have hc : |boxCoef D ε 1 T| ≤ 1 := abs_boxLam_le _ _ _ _ _
    have := sign_bound_upper hc hVS0 he hGp hGm
    have h0 := hnn T hT
    calc boxCoef D ε 1 T * (∏ p ∈ T, δ p) * _ =
          (∏ p ∈ T, δ p) * (boxCoef D ε 1 T * (if 0 ≤ boxCoef D ε 1 T then
            rosserG (D ^ ε) 1 δ (smallPart D ε P) else rosserG (D ^ ε) 0 δ (smallPart D ε P))) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this h0
  have hLarge : ∀ T ∈ (largePart D ε P).powerset, Large D ε T := fun T hT =>
    ⟨hD, hε, mem_largePart_ge (mem_powerset.mp hT)⟩
  have hbd := boundary_mass_le hD hε hP hδ he1 hdim 1
  have hPiL : ∑ T ∈ (largePart D ε P).powerset, ∏ p ∈ T, δ p =
      ∏ p ∈ largePart D ε P, (1 + δ p) := sum_prod_eq hδ _
  have hcoef : ∑ T ∈ (largePart D ε P).powerset, boxCoef D ε 1 T * ∏ p ∈ T, δ p ≤
      rosserG D 1 δ (largePart D ε P) +
        (∏ p ∈ largePart D ε P, (1 + δ p)) ^ 2 * shellW D ε e1 := by
    have h1 : ∑ T ∈ (largePart D ε P).powerset, boxCoef D ε 1 T * ∏ p ∈ T, δ p ≤
        ∑ T ∈ (largePart D ε P).powerset, (rosserLam D 1 T * ∏ p ∈ T, δ p +
          (if Bdry (D ^ (1 / (1 + eta ε))) (D ^ (1 + eta ε)) 1 T then (1 : ℝ) else 0) *
            ∏ p ∈ T, δ p) := by
      refine sum_le_sum fun T hT => ?_
      have := boxLam_upper_le (hLarge T hT)
      have h0 := hnn T hT
      calc boxCoef D ε 1 T * ∏ p ∈ T, δ p ≤
            (rosserUpper D T + if Bdry (D ^ (1 / (1 + eta ε))) (D ^ (1 + eta ε)) 1 T then
              (1 : ℝ) else 0) * ∏ p ∈ T, δ p := mul_le_mul_of_nonneg_right this h0
        _ = _ := by unfold rosserUpper; ring
    rw [sum_add_distrib] at h1
    unfold rosserG
    linarith
  calc ∑ S ∈ P.powerset, boxUpperW D ε S * ∏ p ∈ S, δ p
      ≤ ∑ T ∈ (largePart D ε P).powerset,
          (∏ p ∈ T, δ p) * (boxCoef D ε 1 T * VS + VS * e) := by rw [hsplit]; exact hstep1
    _ = VS * ∑ T ∈ (largePart D ε P).powerset, boxCoef D ε 1 T * ∏ p ∈ T, δ p +
          VS * e * ∑ T ∈ (largePart D ε P).powerset, ∏ p ∈ T, δ p := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun T _ => ?_
        ring
    _ ≤ _ := by
        rw [hPiL]
        have := mul_le_mul_of_nonneg_left hcoef hVS0
        linarith

/-- **The lower main term, abstractly** (the twin of `boxUpperMain_abstract`). -/
theorem boxLowerMain_abstract (hD : 1 < D) (hε : 0 < ε) (hP : ∀ p ∈ P, p.Prime)
    (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) {e1 : ℝ} (he1 : 0 ≤ e1)
    (hdim : ∀ u v, 1 < u → u ≤ v → Vb P δ u ≤ (1 + e1) * (Real.log v / Real.log u) * Vb P δ v)
    {e : ℝ} (he : 0 ≤ e)
    (hGp : rosserG (D ^ ε) 1 δ (smallPart D ε P) ≤
      (∏ p ∈ smallPart D ε P, (1 - δ p)) * (1 + e))
    (hGm : (∏ p ∈ smallPart D ε P, (1 - δ p)) * (1 - e) ≤
      rosserG (D ^ ε) 0 δ (smallPart D ε P)) :
    (∏ p ∈ smallPart D ε P, (1 - δ p)) *
          (rosserG D 0 δ (largePart D ε P) -
            (∏ p ∈ largePart D ε P, (1 + δ p)) ^ 2 * shellW D ε e1) -
        (∏ p ∈ smallPart D ε P, (1 - δ p)) * e * ∏ p ∈ largePart D ε P, (1 + δ p) ≤
      ∑ S ∈ P.powerset, boxLowerW D ε S * ∏ p ∈ S, δ p := by
  set VS := ∏ p ∈ smallPart D ε P, (1 - δ p) with hVS
  have hVS0 : 0 ≤ VS := (small_prod_pos hδ (gridPt D ε 0)).le
  have hsplit : ∑ S ∈ P.powerset, boxLowerW D ε S * ∏ p ∈ S, δ p =
      ∑ T ∈ (largePart D ε P).powerset, ∑ U ∈ (smallPart D ε P).powerset,
        boxLowerW D ε (T ∪ U) * ∏ p ∈ T ∪ U, δ p := by
    have := sum_powerset_union (large_small_disjoint P (gridPt D ε 0))
      (fun S => boxLowerW D ε S * ∏ p ∈ S, δ p)
    rw [large_small_union P] at this
    exact this
  have hnn : ∀ T ∈ (largePart D ε P).powerset, 0 ≤ ∏ p ∈ T, δ p := fun T hT =>
    prod_nonneg_of_subset (mem_powerset.mp hT |>.trans (filter_subset _ _)) hδ
  have hstep1 : ∑ T ∈ (largePart D ε P).powerset,
        (∏ p ∈ T, δ p) * (boxCoef D ε 0 T * VS - VS * e) ≤
      ∑ T ∈ (largePart D ε P).powerset, ∑ U ∈ (smallPart D ε P).powerset,
        boxLowerW D ε (T ∪ U) * ∏ p ∈ T ∪ U, δ p := by
    refine sum_le_sum fun T hT => ?_
    rw [inner_lower (mem_powerset.mp hT)]
    have hc : |boxCoef D ε 0 T| ≤ 1 := abs_boxLam_le _ _ _ _ _
    have := sign_bound_lower hc hVS0 he hGp hGm
    have h0 := hnn T hT
    calc (∏ p ∈ T, δ p) * (boxCoef D ε 0 T * VS - VS * e) ≤
          (∏ p ∈ T, δ p) * (boxCoef D ε 0 T * (if 0 ≤ boxCoef D ε 0 T then
            rosserG (D ^ ε) 0 δ (smallPart D ε P) else rosserG (D ^ ε) 1 δ (smallPart D ε P))) :=
          mul_le_mul_of_nonneg_left this h0
      _ = _ := by ring
  have hLarge : ∀ T ∈ (largePart D ε P).powerset, Large D ε T := fun T hT =>
    ⟨hD, hε, mem_largePart_ge (mem_powerset.mp hT)⟩
  have hbd := boundary_mass_le hD hε hP hδ he1 hdim 0
  have hPiL : ∑ T ∈ (largePart D ε P).powerset, ∏ p ∈ T, δ p =
      ∏ p ∈ largePart D ε P, (1 + δ p) := sum_prod_eq hδ _
  have hcoef : rosserG D 0 δ (largePart D ε P) -
      (∏ p ∈ largePart D ε P, (1 + δ p)) ^ 2 * shellW D ε e1 ≤
      ∑ T ∈ (largePart D ε P).powerset, boxCoef D ε 0 T * ∏ p ∈ T, δ p := by
    have h1 : ∑ T ∈ (largePart D ε P).powerset, (rosserLam D 0 T * ∏ p ∈ T, δ p -
          (if Bdry (D ^ (1 / (1 + eta ε))) (D ^ (1 + eta ε)) 0 T then (1 : ℝ) else 0) *
            ∏ p ∈ T, δ p) ≤
        ∑ T ∈ (largePart D ε P).powerset, boxCoef D ε 0 T * ∏ p ∈ T, δ p := by
      refine sum_le_sum fun T hT => ?_
      have := boxLam_lower_ge (hLarge T hT)
      have h0 := hnn T hT
      calc _ = (rosserLower D T - if Bdry (D ^ (1 / (1 + eta ε))) (D ^ (1 + eta ε)) 0 T then
              (1 : ℝ) else 0) * ∏ p ∈ T, δ p := by unfold rosserLower; ring
        _ ≤ boxCoef D ε 0 T * ∏ p ∈ T, δ p := mul_le_mul_of_nonneg_right this h0
    rw [sum_sub_distrib] at h1
    unfold rosserG
    linarith
  calc VS * (rosserG D 0 δ (largePart D ε P) -
          (∏ p ∈ largePart D ε P, (1 + δ p)) ^ 2 * shellW D ε e1) -
        VS * e * ∏ p ∈ largePart D ε P, (1 + δ p)
      ≤ VS * ∑ T ∈ (largePart D ε P).powerset, boxCoef D ε 0 T * ∏ p ∈ T, δ p -
          VS * e * ∑ T ∈ (largePart D ε P).powerset, ∏ p ∈ T, δ p := by
        rw [hPiL]
        have := mul_le_mul_of_nonneg_left hcoef hVS0
        linarith
    _ = ∑ T ∈ (largePart D ε P).powerset,
          (∏ p ∈ T, δ p) * (boxCoef D ε 0 T * VS - VS * e) := by
        rw [mul_sum, mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun T _ => ?_
        ring
    _ ≤ _ := hsplit ▸ hstep1

/-- The shell width is at most `ε⁷`: `ρ = (θ − 1/θ)/(3ε²) ⩽ η/ε²` with `η = ε⁹`. -/
theorem shellRho_le (hD : 1 < D) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    shellRho (D ^ (1 / (1 + eta ε))) (D ^ (1 + eta ε)) (gridPt D ε 0) ≤ ε ^ 7 := by
  have hD0 : 0 < D := by linarith
  have hL : 0 < Real.log D := Real.log_pos hD
  have hη : 0 < eta ε := eta_pos hε
  have hη1 : eta ε ≤ 1 := by unfold eta; exact pow_le_one₀ hε.le hε1
  set θ := 1 + eta ε with hθ
  have hθ0 : 0 < θ := by linarith
  unfold shellRho
  rw [gridPt_zero, Real.log_rpow hD0, Real.log_rpow hD0, Real.log_rpow hD0]
  have h1 : θ - 1 / θ ≤ 3 * eta ε := by
    have : θ - 3 * eta ε ≤ 1 / θ := by
      rw [le_div_iff₀ hθ0, hθ]; nlinarith
    linarith
  have hpos : 0 < 3 * (ε ^ 2 * Real.log D) := by positivity
  rw [div_le_iff₀ hpos]
  have hE : ε ^ 7 * (3 * (ε ^ 2 * Real.log D)) = 3 * eta ε * Real.log D := by
    unfold eta; ring
  rw [hE]
  have : θ * Real.log D - 1 / θ * Real.log D = (θ - 1 / θ) * Real.log D := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_right h1 hL.le

theorem shellW_le (hD : 1 < D) (hε : 0 < ε) (hε1 : ε ≤ 1) {e1 : ℝ} (he1 : 0 ≤ e1) :
    shellW D ε e1 ≤ 2 * e1 + ε ^ 7 := by
  have hρ := shellRho_le hD hε hε1
  have hρ0 : 0 ≤ shellRho (D ^ (1 / (1 + eta ε))) (D ^ (1 + eta ε)) (gridPt D ε 0) := by
    have hD0 : 0 < D := by linarith
    have hη : 0 < eta ε := eta_pos hε
    refine shellRho_nonneg (one_lt_gridPt_zero hD hε) (Real.rpow_pos_of_pos hD0 _) ?_
    exact (rpow_inv_le hD hε).trans (le_rpow_theta hD hε)
  have h7 : ε ^ 7 ≤ 1 := pow_le_one₀ hε.le hε1
  unfold shellW
  nlinarith

/-- The small-prime error `e = 3cε·e^{-1/ε} + 29600ε₁`: the fundamental lemma at `s = 1/ε`. -/
noncomputable def smallErr (ε e1 : ℝ) : ℝ :=
  3 * LinearSieveFF.cDecay * ε * Real.exp (-(1 / ε)) + 29600 * e1

theorem smallErr_nonneg (hε : 0 < ε) {e1 : ℝ} (he1 : 0 ≤ e1) : 0 ≤ smallErr ε e1 := by
  unfold smallErr
  have := LinearSieveFF.cDecay_pos
  positivity

theorem small_level_ratio (hD : 1 < D) (hε : 0 < ε) :
    Real.log (D ^ ε) / Real.log (gridPt D ε 0) = 1 / ε := by
  have hD0 : 0 < D := by linarith
  have hL : 0 < Real.log D := Real.log_pos hD
  rw [gridPt_zero, Real.log_rpow hD0, Real.log_rpow hD0]
  field_simp

theorem decay_at_inv {ε : ℝ} (hε : 0 < ε) :
    LinearSieveFF.cDecay * 3 * Real.exp (-(1 / ε)) / (1 / ε) =
      3 * LinearSieveFF.cDecay * ε * Real.exp (-(1 / ε)) := by
  field_simp

theorem three_le_inv {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) : 3 ≤ 1 / ε := by
  rw [le_div_iff₀ hε]; linarith

theorem FF_near {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) :
    |LinearSieveFF.FF (1 / ε) - 1| ≤ 3 * LinearSieveFF.cDecay * ε * Real.exp (-(1 / ε)) := by
  have h := LinearSieveFF.abs_FF_sub_one_le_exp (three_le_inv hε hε3)
  rwa [decay_at_inv hε] at h

theorem ff_near {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) :
    |LinearSieveFF.ff (1 / ε) - 1| ≤ 3 * LinearSieveFF.cDecay * ε * Real.exp (-(1 / ε)) := by
  have h := LinearSieveFF.abs_ff_sub_one_le_exp (three_le_inv hε hε3)
  rwa [decay_at_inv hε] at h

theorem small_prod_nonneg (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) (D ε : ℝ) :
    0 ≤ ∏ p ∈ smallPart D ε P, (1 - δ p) :=
  (small_prod_pos hδ (gridPt D ε 0)).le

/-- **The small primes** (fundamental lemma at `s = 1/ε`, both sides). -/
theorem small_bounds (hD : 1 < D) (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) (hP : ∀ p ∈ P, p.Prime)
    (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) {e1 : ℝ} (he1 : 0 ≤ e1) (he1' : e1 ≤ 1 / 150)
    (hdim : ∀ u v, 1 < u → u ≤ v → Vb P δ u ≤ (1 + e1) * (Real.log v / Real.log u) * Vb P δ v) :
    rosserG (D ^ ε) 1 δ (smallPart D ε P) ≤
        (∏ p ∈ smallPart D ε P, (1 - δ p)) * (1 + smallErr ε e1) ∧
      (∏ p ∈ smallPart D ε P, (1 - δ p)) * (1 - smallErr ε e1) ≤
        rosserG (D ^ ε) 0 δ (smallPart D ε P) := by
  have hPz : ∀ p ∈ smallPart D ε P, (p : ℝ) < gridPt D ε 0 := fun p hp =>
    not_le.mp (mem_filter.mp hp).2
  have hδS : ∀ p ∈ smallPart D ε P, 0 ≤ δ p ∧ δ p < 1 := fun p hp =>
    hδ p (mem_filter.mp hp).1
  have hPS : ∀ p ∈ smallPart D ε P, p.Prime := fun p hp => hP p (mem_filter.mp hp).1
  have hu1 := one_lt_gridPt_zero hD hε
  have hD' : 1 < D ^ ε := Real.one_lt_rpow hD hε
  have hratio := small_level_ratio hD hε
  have h3 := three_le_inv hε hε3
  have hdS := hdim_small hδ he1 hdim (u := gridPt D ε 0) hu1
  have hVS0 := small_prod_nonneg hδ D ε (P := P)
  have hFF := abs_le.mp (FF_near hε hε3)
  have hff := abs_le.mp (ff_near hε hε3)
  constructor
  · have hs : 1 ≤ Real.log (D ^ ε) / Real.log (gridPt D ε 0) := by
      rw [hratio]; linarith
    have key := LinearSieveMain.rosserG_upper_le hPS hPz hδS he1 he1' hdS hD' hu1 hs
    rw [hratio, LinearSieveMain.Vb_eq_prod hPz] at key
    refine key.trans (mul_le_mul_of_nonneg_left ?_ hVS0)
    unfold smallErr; linarith [hFF.2]
  · have hs : 2 ≤ Real.log (D ^ ε) / Real.log (gridPt D ε 0) := by
      rw [hratio]; linarith
    have key := LinearSieveMain.rosserG_lower_ge hPS hPz hδS he1 he1' hdS hD' hu1 hs
    rw [hratio, LinearSieveMain.Vb_eq_prod hPz] at key
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hVS0) key
    unfold smallErr; linarith [hff.1]

theorem exp_neg_inv_le {ε : ℝ} (hε : 0 < ε) : Real.exp (-(1 / ε)) ≤ 120 * ε ^ 5 := by
  have hx : 0 ≤ 1 / ε := by positivity
  have h := Real.pow_div_factorial_le_exp (1 / ε) hx 5
  have hf : ((5 : ℕ).factorial : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hf] at h
  have hpos : 0 < Real.exp (1 / ε) := Real.exp_pos _
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ hpos]
  have h5 : (1 / ε) ^ 5 / 120 * (120 * ε ^ 5) = 1 := by field_simp
  calc (1 : ℝ) = (1 / ε) ^ 5 / 120 * (120 * ε ^ 5) := h5.symm
    _ ≤ Real.exp (1 / ε) * (120 * ε ^ 5) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = 120 * ε ^ 5 * Real.exp (1 / ε) := by ring

/-- **The explicit error** of the boxed main terms against Rosser's:
`8ε + 1440·c·ε² + ε₁·(29600 + 16/ε⁶ + 118400/ε⁴)`. -/
noncomputable def boxMainErr (ε e1 : ℝ) : ℝ :=
  8 * ε + 1440 * LinearSieveFF.cDecay * ε ^ 2 + e1 * (29600 + 16 / ε ^ 6 + 118400 / ε ^ 4)

theorem err_le {ε e1 : ℝ} (hε : 0 < ε) (he1 : 0 ≤ e1) :
    29600 * e1 + (2 / ε ^ 2) ^ 3 * (2 * e1 + ε ^ 7) + (2 / ε ^ 2) ^ 2 * smallErr ε e1 ≤
      boxMainErr ε e1 := by
  have hc := LinearSieveFF.cDecay_pos
  have hx := exp_neg_inv_le hε
  have hx0 : 0 ≤ Real.exp (-(1 / ε)) := (Real.exp_pos _).le
  have h1 : (2 / ε ^ 2) ^ 3 * (2 * e1 + ε ^ 7) = 16 * e1 / ε ^ 6 + 8 * ε := by
    field_simp; ring
  have h2 : (2 / ε ^ 2) ^ 2 * (3 * LinearSieveFF.cDecay * ε * Real.exp (-(1 / ε))) ≤
      1440 * LinearSieveFF.cDecay * ε ^ 2 := by
    have : (2 / ε ^ 2) ^ 2 * (3 * LinearSieveFF.cDecay * ε * Real.exp (-(1 / ε))) =
        (12 * LinearSieveFF.cDecay / ε ^ 3) * Real.exp (-(1 / ε)) := by field_simp; ring
    rw [this]
    calc (12 * LinearSieveFF.cDecay / ε ^ 3) * Real.exp (-(1 / ε))
        ≤ (12 * LinearSieveFF.cDecay / ε ^ 3) * (120 * ε ^ 5) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
      _ = 1440 * LinearSieveFF.cDecay * ε ^ 2 := by field_simp; ring
  have h3 : (2 / ε ^ 2) ^ 2 * (29600 * e1) = 118400 * e1 / ε ^ 4 := by
    field_simp; ring
  have h4 : (2 / ε ^ 2) ^ 2 * smallErr ε e1 =
      (2 / ε ^ 2) ^ 2 * (3 * LinearSieveFF.cDecay * ε * Real.exp (-(1 / ε))) +
        (2 / ε ^ 2) ^ 2 * (29600 * e1) := by unfold smallErr; ring
  unfold boxMainErr
  rw [h1, h4]
  have : e1 * (29600 + 16 / ε ^ 6 + 118400 / ε ^ 4) =
      29600 * e1 + 16 * e1 / ε ^ 6 + 118400 * e1 / ε ^ 4 := by ring
  rw [this]
  linarith

theorem Vb_large_prod {z : ℝ} (hPz : ∀ p ∈ P, (p : ℝ) < z) :
    Vb (largePart D ε P) δ z = ∏ p ∈ largePart D ε P, (1 - δ p) :=
  LinearSieveMain.Vb_eq_prod fun p hp => hPz p (mem_filter.mp hp).1

theorem Vb_small_prod {z : ℝ} (hPz : ∀ p ∈ P, (p : ℝ) < z) :
    Vb (smallPart D ε P) δ z = ∏ p ∈ smallPart D ε P, (1 - δ p) :=
  LinearSieveMain.Vb_eq_prod fun p hp => hPz p (mem_filter.mp hp).1

theorem Vb_factor {z : ℝ} (hPz : ∀ p ∈ P, (p : ℝ) < z) :
    Vb P δ z = (∏ p ∈ largePart D ε P, (1 - δ p)) * ∏ p ∈ smallPart D ε P, (1 - δ p) := by
  rw [Vb_split_P P δ (gridPt D ε 0) z]
  have h1 := Vb_large_prod (D := D) (ε := ε) (δ := δ) hPz
  have h2 := Vb_small_prod (D := D) (ε := ε) (δ := δ) hPz
  unfold largePart smallPart at *
  rw [h1, h2]

/-- The large primes contribute at least `ε²/2` to `V(z)`, from the dimension hypothesis between
`u = D^{ε²}` and `z`. -/
theorem large_lower (hD : 1 < D) (hε : 0 < ε) (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) {e1 : ℝ}
    (he1 : 0 ≤ e1) (he1' : e1 ≤ 1 / 150)
    (hdim : ∀ u v, 1 < u → u ≤ v → Vb P δ u ≤ (1 + e1) * (Real.log v / Real.log u) * Vb P δ v)
    {z : ℝ} (hPz : ∀ p ∈ P, (p : ℝ) < z) (hz : 1 < z) (hu : gridPt D ε 0 ≤ z)
    (hs : 1 ≤ Real.log D / Real.log z) :
    1 ≤ (2 / ε ^ 2) * ∏ p ∈ largePart D ε P, (1 - δ p) := by
  have hD0 : 0 < D := by linarith
  have hL : 0 < Real.log D := Real.log_pos hD
  have hlz : 0 < Real.log z := Real.log_pos hz
  have hu1 := one_lt_gridPt_zero hD hε
  have hlu : Real.log (gridPt D ε 0) = ε ^ 2 * Real.log D := by
    rw [gridPt_zero, Real.log_rpow hD0]
  have hzD : Real.log z ≤ Real.log D := by
    have := (one_le_div hlz).mp hs
    exact this
  have h := hdim_large hδ he1 hdim (u := gridPt D ε 0) hu1 (gridPt D ε 0) z hu1 hu
  have hV := Vb_large_prod (D := D) (ε := ε) (δ := δ) hPz
  unfold largePart at hV
  rw [Vb_large_of_lt le_rfl, hV] at h
  have hr : Real.log z / Real.log (gridPt D ε 0) ≤ 1 / ε ^ 2 := by
    rw [hlu, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hr0 : 0 ≤ Real.log z / Real.log (gridPt D ε 0) := by
    have := Real.log_pos hu1
    positivity
  have hVL0 : 0 ≤ ∏ p ∈ largePart D ε P, (1 - δ p) :=
    prod_nonneg fun p hp => by linarith [(hδ p (mem_filter.mp hp).1).2]
  have hfac : (1 + e1) * (Real.log z / Real.log (gridPt D ε 0)) ≤ 2 / ε ^ 2 := by
    calc (1 + e1) * (Real.log z / Real.log (gridPt D ε 0)) ≤ 2 * (1 / ε ^ 2) :=
          mul_le_mul (by linarith) hr hr0 (by norm_num)
      _ = 2 / ε ^ 2 := by ring
  calc (1 : ℝ) ≤ (1 + e1) * (Real.log z / Real.log (gridPt D ε 0)) *
        ∏ p ∈ largePart D ε P, (1 - δ p) := h
    _ ≤ _ := mul_le_mul_of_nonneg_right hfac hVL0

theorem pi_mul_V_le_one (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) (D ε : ℝ) :
    (∏ p ∈ largePart D ε P, (1 + δ p)) * ∏ p ∈ largePart D ε P, (1 - δ p) ≤ 1 := by
  rw [← prod_mul_distrib]
  refine Finset.prod_le_one₀ (fun p hp => ?_) (fun p hp => ?_)
  · have := hδ p (mem_filter.mp hp).1
    nlinarith [this.1, this.2]
  · have := hδ p (mem_filter.mp hp).1
    nlinarith [this.1, this.2]

theorem pi_le (hD : 1 < D) (hε : 0 < ε) (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) {e1 : ℝ}
    (he1 : 0 ≤ e1) (he1' : e1 ≤ 1 / 150)
    (hdim : ∀ u v, 1 < u → u ≤ v → Vb P δ u ≤ (1 + e1) * (Real.log v / Real.log u) * Vb P δ v)
    {z : ℝ} (hPz : ∀ p ∈ P, (p : ℝ) < z) (hz : 1 < z) (hu : gridPt D ε 0 ≤ z)
    (hs : 1 ≤ Real.log D / Real.log z) :
    ∏ p ∈ largePart D ε P, (1 + δ p) ≤ 2 / ε ^ 2 := by
  have h1 := large_lower hD hε hδ he1 he1' hdim hPz hz hu hs
  have h2 := pi_mul_V_le_one hδ D ε (P := P)
  have hPi0 : 0 ≤ ∏ p ∈ largePart D ε P, (1 + δ p) :=
    prod_nonneg fun p hp => by linarith [(hδ p (mem_filter.mp hp).1).1]
  calc ∏ p ∈ largePart D ε P, (1 + δ p)
      ≤ (∏ p ∈ largePart D ε P, (1 + δ p)) *
          ((2 / ε ^ 2) * ∏ p ∈ largePart D ε P, (1 - δ p)) := by nlinarith
    _ = (2 / ε ^ 2) * ((∏ p ∈ largePart D ε P, (1 + δ p)) *
          ∏ p ∈ largePart D ε P, (1 - δ p)) := by ring
    _ ≤ (2 / ε ^ 2) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 / ε ^ 2 := by ring

theorem shellW_nonneg (hD : 1 < D) (hε : 0 < ε) {e1 : ℝ} (he1 : 0 ≤ e1) :
    0 ≤ shellW D ε e1 := by
  have hD0 : 0 < D := by linarith
  have hρ0 : 0 ≤ shellRho (D ^ (1 / (1 + eta ε))) (D ^ (1 + eta ε)) (gridPt D ε 0) :=
    shellRho_nonneg (one_lt_gridPt_zero hD hε) (Real.rpow_pos_of_pos hD0 _)
      ((rpow_inv_le hD hε).trans (le_rpow_theta hD hε))
  unfold shellW
  nlinarith

/-- **The upper main term** (Iwaniec 1980 §5, against Rosser's `F(s)`): for the boxed upper
weights, `X`-free, `Σ_S λ⁺_box(S)·∏δ ⩽ V(z)·(F(s) + E)`, `E = boxMainErr ε ε₁`.
Unconditional (the dimension hypothesis is a premise of the statement, not an obligation). -/
theorem boxUpperMain_le (hD : 1 < D) (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) (hP : ∀ p ∈ P, p.Prime)
    (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) {e1 : ℝ} (he1 : 0 ≤ e1) (he1' : e1 ≤ 1 / 150)
    (hdim : ∀ u v, 1 < u → u ≤ v → Vb P δ u ≤ (1 + e1) * (Real.log v / Real.log u) * Vb P δ v)
    {z : ℝ} (hPz : ∀ p ∈ P, (p : ℝ) < z) (hz : 1 < z) (hu : gridPt D ε 0 ≤ z)
    (hs : 1 ≤ Real.log D / Real.log z) :
    ∑ S ∈ P.powerset, boxUpperW D ε S * ∏ p ∈ S, δ p ≤
      Vb P δ z * (LinearSieveFF.FF (Real.log D / Real.log z) + boxMainErr ε e1) := by
  obtain ⟨hGp, hGm⟩ := small_bounds hD hε hε3 hP hδ he1 he1' hdim
  have habs := boxUpperMain_abstract hD hε hP hδ he1 hdim (smallErr_nonneg hε he1) hGp hGm
  have hdimL := hdim_large hδ he1 hdim (u := gridPt D ε 0) (one_lt_gridPt_zero hD hε)
  have hLP : ∀ p ∈ largePart D ε P, p.Prime := fun p hp => hP p (mem_filter.mp hp).1
  have hLPz : ∀ p ∈ largePart D ε P, (p : ℝ) < z := fun p hp => hPz p (mem_filter.mp hp).1
  have hLδ : ∀ p ∈ largePart D ε P, 0 ≤ δ p ∧ δ p < 1 := fun p hp => hδ p (mem_filter.mp hp).1
  have hGL := LinearSieveMain.rosserG_upper_le hLP hLPz hLδ he1 he1' hdimL hD hz hs
  rw [Vb_large_prod hPz] at hGL
  -- notation
  set VL := ∏ p ∈ largePart D ε P, (1 - δ p) with hVL
  set VS := ∏ p ∈ smallPart D ε P, (1 - δ p) with hVS
  set Pi := ∏ p ∈ largePart D ε P, (1 + δ p) with hPi
  set K : ℝ := 2 / ε ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hVS0 : 0 ≤ VS := small_prod_nonneg hδ D ε
  have hVL0 : 0 ≤ VL := prod_nonneg fun p hp => by linarith [(hLδ p hp).2]
  have hPi0 : 0 ≤ Pi := prod_nonneg fun p hp => by linarith [(hLδ p hp).1]
  have hVLK : 1 ≤ K * VL := large_lower hD hε hδ he1 he1' hdim hPz hz hu hs
  have hPiK : Pi ≤ K := pi_le hD hε hδ he1 he1' hdim hPz hz hu hs
  have hw0 := shellW_nonneg hD hε he1 (e1 := e1)
  have hw1 := shellW_le hD hε (by linarith) he1 (e1 := e1)
  have hV : Vb P δ z = VL * VS := Vb_factor hPz
  have hV0 : 0 ≤ Vb P δ z := by rw [hV]; positivity
  have hVSK : VS ≤ K * Vb P δ z := by
    rw [hV]; nlinarith [mul_le_mul_of_nonneg_right hVLK hVS0]
  have he0 := smallErr_nonneg hε he1
  have t1 : VS * rosserG D 1 δ (largePart D ε P) ≤
      Vb P δ z * (LinearSieveFF.FF (Real.log D / Real.log z) + 29600 * e1) := by
    rw [hV]
    calc VS * rosserG D 1 δ (largePart D ε P) ≤
          VS * (VL * (LinearSieveFF.FF (Real.log D / Real.log z) + 29600 * e1)) :=
          mul_le_mul_of_nonneg_left hGL hVS0
      _ = _ := by ring
  have t2 : VS * (Pi ^ 2 * shellW D ε e1) ≤ K * Vb P δ z * (K ^ 2 * shellW D ε e1) :=
    mul_le_mul hVSK (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hPi0 hPiK 2) hw0)
      (by positivity) (by positivity)
  have t3 : VS * smallErr ε e1 * Pi ≤ K * Vb P δ z * smallErr ε e1 * K :=
    mul_le_mul (mul_le_mul_of_nonneg_right hVSK he0) hPiK hPi0 (by positivity)
  have herr := err_le hε he1
  have hKw : K ^ 3 * shellW D ε e1 ≤ K ^ 3 * (2 * e1 + ε ^ 7) :=
    mul_le_mul_of_nonneg_left hw1 (by positivity)
  have hE : 29600 * e1 + K ^ 3 * shellW D ε e1 + K ^ 2 * smallErr ε e1 ≤ boxMainErr ε e1 := by
    linarith
  have hfin : Vb P δ z * (29600 * e1 + K ^ 3 * shellW D ε e1 + K ^ 2 * smallErr ε e1) ≤
      Vb P δ z * boxMainErr ε e1 := mul_le_mul_of_nonneg_left hE hV0
  calc ∑ S ∈ P.powerset, boxUpperW D ε S * ∏ p ∈ S, δ p
      ≤ VS * (rosserG D 1 δ (largePart D ε P) + Pi ^ 2 * shellW D ε e1) +
          VS * smallErr ε e1 * Pi := habs
    _ ≤ Vb P δ z * (LinearSieveFF.FF (Real.log D / Real.log z) + 29600 * e1) +
          K * Vb P δ z * (K ^ 2 * shellW D ε e1) + K * Vb P δ z * smallErr ε e1 * K := by
        nlinarith [t1, t2, t3]
    _ = Vb P δ z * (LinearSieveFF.FF (Real.log D / Real.log z) +
          (29600 * e1 + K ^ 3 * shellW D ε e1 + K ^ 2 * smallErr ε e1)) := by ring
    _ ≤ _ := by nlinarith [hfin]

/-- **The lower main term** (Iwaniec 1980 §5, against Rosser's `f(s)`): the twin of
`boxUpperMain_le`, for `2 ⩽ s`. -/
theorem boxLowerMain_ge (hD : 1 < D) (hε : 0 < ε) (hε3 : ε ≤ 1 / 3) (hP : ∀ p ∈ P, p.Prime)
    (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) {e1 : ℝ} (he1 : 0 ≤ e1) (he1' : e1 ≤ 1 / 150)
    (hdim : ∀ u v, 1 < u → u ≤ v → Vb P δ u ≤ (1 + e1) * (Real.log v / Real.log u) * Vb P δ v)
    {z : ℝ} (hPz : ∀ p ∈ P, (p : ℝ) < z) (hz : 1 < z) (hu : gridPt D ε 0 ≤ z)
    (hs : 2 ≤ Real.log D / Real.log z) :
    Vb P δ z * (LinearSieveFF.ff (Real.log D / Real.log z) - boxMainErr ε e1) ≤
      ∑ S ∈ P.powerset, boxLowerW D ε S * ∏ p ∈ S, δ p := by
  have hs1 : 1 ≤ Real.log D / Real.log z := by linarith
  obtain ⟨hGp, hGm⟩ := small_bounds hD hε hε3 hP hδ he1 he1' hdim
  have habs := boxLowerMain_abstract hD hε hP hδ he1 hdim (smallErr_nonneg hε he1) hGp hGm
  have hdimL := hdim_large hδ he1 hdim (u := gridPt D ε 0) (one_lt_gridPt_zero hD hε)
  have hLP : ∀ p ∈ largePart D ε P, p.Prime := fun p hp => hP p (mem_filter.mp hp).1
  have hLPz : ∀ p ∈ largePart D ε P, (p : ℝ) < z := fun p hp => hPz p (mem_filter.mp hp).1
  have hLδ : ∀ p ∈ largePart D ε P, 0 ≤ δ p ∧ δ p < 1 := fun p hp => hδ p (mem_filter.mp hp).1
  have hGL := LinearSieveMain.rosserG_lower_ge hLP hLPz hLδ he1 he1' hdimL hD hz hs
  rw [Vb_large_prod hPz] at hGL
  set VL := ∏ p ∈ largePart D ε P, (1 - δ p) with hVL
  set VS := ∏ p ∈ smallPart D ε P, (1 - δ p) with hVS
  set Pi := ∏ p ∈ largePart D ε P, (1 + δ p) with hPi
  set K : ℝ := 2 / ε ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hVS0 : 0 ≤ VS := small_prod_nonneg hδ D ε
  have hVL0 : 0 ≤ VL := prod_nonneg fun p hp => by linarith [(hLδ p hp).2]
  have hPi0 : 0 ≤ Pi := prod_nonneg fun p hp => by linarith [(hLδ p hp).1]
  have hVLK : 1 ≤ K * VL := large_lower hD hε hδ he1 he1' hdim hPz hz hu hs1
  have hPiK : Pi ≤ K := pi_le hD hε hδ he1 he1' hdim hPz hz hu hs1
  have hw0 := shellW_nonneg hD hε he1 (e1 := e1)
  have hw1 := shellW_le hD hε (by linarith) he1 (e1 := e1)
  have hV : Vb P δ z = VL * VS := Vb_factor hPz
  have hV0 : 0 ≤ Vb P δ z := by rw [hV]; positivity
  have hVSK : VS ≤ K * Vb P δ z := by
    rw [hV]; nlinarith [mul_le_mul_of_nonneg_right hVLK hVS0]
  have he0 := smallErr_nonneg hε he1
  have t1 : Vb P δ z * (LinearSieveFF.ff (Real.log D / Real.log z) - 29600 * e1) ≤
      VS * rosserG D 0 δ (largePart D ε P) := by
    rw [hV]
    calc _ = VS * (VL * (LinearSieveFF.ff (Real.log D / Real.log z) - 29600 * e1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hGL hVS0
  have t2 : VS * (Pi ^ 2 * shellW D ε e1) ≤ K * Vb P δ z * (K ^ 2 * shellW D ε e1) :=
    mul_le_mul hVSK (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hPi0 hPiK 2) hw0)
      (by positivity) (by positivity)
  have t3 : VS * smallErr ε e1 * Pi ≤ K * Vb P δ z * smallErr ε e1 * K :=
    mul_le_mul (mul_le_mul_of_nonneg_right hVSK he0) hPiK hPi0 (by positivity)
  have herr := err_le hε he1
  have hKw : K ^ 3 * shellW D ε e1 ≤ K ^ 3 * (2 * e1 + ε ^ 7) :=
    mul_le_mul_of_nonneg_left hw1 (by positivity)
  have hE : 29600 * e1 + K ^ 3 * shellW D ε e1 + K ^ 2 * smallErr ε e1 ≤ boxMainErr ε e1 := by
    linarith
  have hfin : Vb P δ z * (29600 * e1 + K ^ 3 * shellW D ε e1 + K ^ 2 * smallErr ε e1) ≤
      Vb P δ z * boxMainErr ε e1 := mul_le_mul_of_nonneg_left hE hV0
  calc Vb P δ z * (LinearSieveFF.ff (Real.log D / Real.log z) - boxMainErr ε e1)
      ≤ Vb P δ z * (LinearSieveFF.ff (Real.log D / Real.log z) -
          (29600 * e1 + K ^ 3 * shellW D ε e1 + K ^ 2 * smallErr ε e1)) := by nlinarith [hfin]
    _ = Vb P δ z * (LinearSieveFF.ff (Real.log D / Real.log z) - 29600 * e1) -
          K * Vb P δ z * (K ^ 2 * shellW D ε e1) - K * Vb P δ z * smallErr ε e1 * K := by ring
    _ ≤ VS * rosserG D 0 δ (largePart D ε P) - VS * (Pi ^ 2 * shellW D ε e1) -
          VS * smallErr ε e1 * Pi := by nlinarith [t1, t2, t3]
    _ = VS * (rosserG D 0 δ (largePart D ε P) - Pi ^ 2 * shellW D ε e1) -
          VS * smallErr ε e1 * Pi := by ring
    _ ≤ _ := habs

/-- **The error can be made small.** For every `η₀ > 0` there are `ε ∈ (0, 1/3]` and
`ε₁₀ ∈ (0, 1/150]` with `boxMainErr ε ε₁ ⩽ η₀` for all `0 ⩽ ε₁ ⩽ ε₁₀`. -/
theorem boxMainError_small {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 3 ∧ ∃ e10 : ℝ, 0 < e10 ∧ e10 ≤ 1 / 150 ∧
      ∀ e1 : ℝ, 0 ≤ e1 → e1 ≤ e10 → boxMainErr ε e1 ≤ η₀ := by
  have hc := LinearSieveFF.cDecay_pos
  set A : ℝ := 8 + 1440 * LinearSieveFF.cDecay with hA
  have hA0 : 0 < A := by rw [hA]; positivity
  set ε : ℝ := min (1 / 3) (η₀ / (2 * A)) with hε
  have hε0 : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε3 : ε ≤ 1 / 3 := min_le_left _ _
  have hεA : ε ≤ η₀ / (2 * A) := min_le_right _ _
  have hAε : A * ε ≤ η₀ / 2 := by
    calc A * ε ≤ A * (η₀ / (2 * A)) := mul_le_mul_of_nonneg_left hεA hA0.le
      _ = η₀ / 2 := by field_simp
  set M : ℝ := 29600 + 16 / ε ^ 6 + 118400 / ε ^ 4 with hM
  have hM0 : 0 < M := by rw [hM]; positivity
  refine ⟨ε, hε0, hε3, min (1 / 150) (η₀ / 2 / M), lt_min (by norm_num) (by positivity),
    min_le_left _ _, fun e1 he1 he1' => ?_⟩
  have h1 : e1 ≤ η₀ / 2 / M := he1'.trans (min_le_right _ _)
  have h2 : e1 * M ≤ η₀ / 2 := by
    calc e1 * M ≤ η₀ / 2 / M * M := mul_le_mul_of_nonneg_right h1 hM0.le
      _ = η₀ / 2 := by field_simp
  have hε1 : ε ≤ 1 := by linarith
  have h3 : 8 * ε + 1440 * LinearSieveFF.cDecay * ε ^ 2 ≤ A * ε := by
    rw [hA]
    have : ε ^ 2 ≤ ε := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 1440 * LinearSieveFF.cDecay)]
  unfold boxMainErr
  linarith

end Assembly

end IwaniecMain
end PsiQ2
