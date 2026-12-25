import PsiQ2.SophieGermain.LowerBound.RosserWeights

/-!
# Iwaniec's boxed Rosser weights (Brief 105, WS1)

**Unconditional file.** This is the combinatorial part of Iwaniec's Theorem 4, H. Iwaniec, *A new
form of the error term in the linear sieve*, Acta Arith. 37 (1980), 307–320, pp. 310–316 (notes
§59.0, §60). Nothing here concerns the distribution of any sequence, and no obligation changes
status.

* **The grid** (p. 311). For `0 < ε` and `D > 1`, with `η = ε⁹`, the points
  `D_n = D^{ε²(1+η)^n}` (`gridPt`). Since `D_{n+1} = D_n^{1+η}`, the intervals
  `I_n = [D_n, D_n^{1+η}) = [D_n, D_{n+1})` cover `[D^{ε²}, ∞)` without overlap
  (`gridPt_boxIdx_le`, `lt_gridPt_boxIdx_succ`, `boxIdx_unique`); `boxIdx y` is the index of the
  interval containing `y`.
* **Signatures.** A set `T` of primes `⩾ D^{ε²}` has the signature `sig T`, the multiset of the
  interval indices of its elements; the sequence `(D₁, …, D_r)` of the source is the signature
  sorted downwards, with `D_i = D_{n_i}`.
* **The boxed weights** (pp. 313–315, (17)–(18)). Rosser's conditions are imposed on the interval
  endpoints, `D₁⋯D_{m−1}D_m³ < D'` at the tested positions, with `D' = D` for the terms whose
  sign makes dropping a term harmless and `D' = D^{1/(1+η)}` for the others (`boxLam`). They are
  functions of the signature alone, which is what makes the remainder bilinear (Lemma 1, in
  `IwaniecSplit.lean`).
* **The sandwich** (Iwaniec's (15)–(18) with Lemma 4, the combinatorial part of Theorem 4):
  `boxUpper_sandwich`, `boxLower_sandwich`, pointwise in `n`, and the sieve inequalities
  `siftedSum_le_box`, `siftedSum_ge_box`.

**Our completion, and a deviation from the source** (notes §60.1). Iwaniec writes the boxed sums
with ordered tuples of primes, `H_{(D₁,…,D_r)} = Σ*` over `D_i ⩽ p_i < D_i^{1+η}`, and needs the
subtracted sums over strictly decreasing sequences (`D₁ > ⋯ > D_{2r+1}`) so that no squarefree
`d` is counted twice. Here the weights live on sets of primes, as in `RosserWeights.lean`, so
every `d` is counted once whatever its signature, and the strictness condition is not needed. The
comparison with Rosser's weights is then pointwise: `rosserUpper ⩽ boxLam` and
`boxLam ⩽ rosserLower` on every set of large primes (`rosserUpper_le_boxLam`,
`boxLam_le_rosserLower`), because the endpoints satisfy `D_n ⩽ p < D_n^{1+η}`. The pre-sifting
weights `φ^±` of Lemma 4 (p. 316) are Rosser's weights at level `D^ε` on the primes below
`D^{ε²}`, as the source takes them.

Reused from `RosserWeights.lean`: `rosserLam`, `rosserAdm`, `rosserUpper_sandwich`,
`rosserLower_sandwich`, `prod_dvd_iff_of_prime`, `sum_mul_sum_rosser`, `siftedSum_eq_sum_mul`,
`abs_rosserLam_le`; from `FundamentalLemma.lean`: `pos`, `pos_insert_self`, `pos_insert_of_mem`.
-/

namespace PsiQ2

open Finset

namespace IwaniecWeights

attribute [local instance] Classical.propDecidable

open FundamentalLemma (pos)
open RosserWeights (rosserAdm rosserLam rosserUpper rosserLower)

/-! ### The grid -/

/-- `η = ε⁹` (p. 311). -/
noncomputable def eta (ε : ℝ) : ℝ := ε ^ 9

/-- The grid point `D_n = D^{ε²(1+η)^n}` (p. 311). -/
noncomputable def gridPt (D ε : ℝ) (n : ℕ) : ℝ := D ^ (ε ^ 2 * (1 + eta ε) ^ n)

variable {D ε : ℝ}

theorem eta_pos (hε : 0 < ε) : 0 < eta ε := by unfold eta; positivity

theorem gridPt_pos (hD : 0 < D) (n : ℕ) : 0 < gridPt D ε n := Real.rpow_pos_of_pos hD _

/-- `D_{n+1} = D_n^{1+η}`: the interval `[D_n, D_n^{1+η})` of the source is `[D_n, D_{n+1})`. -/
theorem gridPt_succ (hD : 0 ≤ D) (n : ℕ) :
    gridPt D ε (n + 1) = gridPt D ε n ^ (1 + eta ε) := by
  unfold gridPt
  rw [← Real.rpow_mul hD, pow_succ]
  ring_nf

theorem gridPt_zero : gridPt D ε 0 = D ^ (ε ^ 2) := by simp [gridPt]

theorem gridPt_strictMono (hD : 1 < D) (hε : 0 < ε) : StrictMono (gridPt D ε) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  unfold gridPt
  apply Real.rpow_lt_rpow_of_exponent_lt hD
  have h1 : 1 < 1 + eta ε := by linarith [eta_pos hε]
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ h1 (Nat.lt_succ_self n)) (by positivity)

theorem one_le_gridPt (hD : 1 ≤ D) (hε : 0 < ε) (n : ℕ) : 1 ≤ gridPt D ε n := by
  unfold gridPt
  apply Real.one_le_rpow hD
  have : 0 ≤ (1 + eta ε) ^ n := by have := eta_pos hε; positivity
  positivity

/-- The grid is unbounded. -/
theorem exists_lt_gridPt (hD : 1 < D) (hε : 0 < ε) (y : ℝ) : ∃ n, y < gridPt D ε (n + 1) := by
  have hL : 0 < Real.log D := Real.log_pos hD
  have hη := eta_pos hε
  obtain ⟨n, hn⟩ := exists_nat_gt (y / (ε ^ 2 * eta ε * Real.log D))
  refine ⟨n, ?_⟩
  have hpow : 1 + (n + 1 : ℕ) * eta ε ≤ (1 + eta ε) ^ (n + 1) :=
    one_add_mul_le_pow (by linarith) _
  have hexp : ε ^ 2 * (1 + (n + 1 : ℕ) * eta ε) ≤ ε ^ 2 * (1 + eta ε) ^ (n + 1) :=
    mul_le_mul_of_nonneg_left hpow (by positivity)
  unfold gridPt
  rw [Real.rpow_def_of_pos (by linarith)]
  have h1 := Real.add_one_le_exp (Real.log D * (ε ^ 2 * (1 + eta ε) ^ (n + 1)))
  have h2 : Real.log D * (ε ^ 2 * (1 + (n + 1 : ℕ) * eta ε)) ≤
      Real.log D * (ε ^ 2 * (1 + eta ε) ^ (n + 1)) := mul_le_mul_of_nonneg_left hexp hL.le
  have h3 : y < Real.log D * (ε ^ 2 * (1 + (n + 1 : ℕ) * eta ε)) := by
    have hc : 0 < ε ^ 2 * eta ε * Real.log D := by positivity
    rw [div_lt_iff₀ hc] at hn
    push_cast
    nlinarith [sq_nonneg ε, hη.le, hL.le]
  linarith

/-- The index of the grid interval containing `y`: the least `n` with `y < D_{n+1}`. -/
noncomputable def boxIdx (D ε : ℝ) (y : ℝ) : ℕ :=
  if h : ∃ n, y < gridPt D ε (n + 1) then Nat.find h else 0

theorem lt_gridPt_boxIdx_succ (hD : 1 < D) (hε : 0 < ε) (y : ℝ) :
    y < gridPt D ε (boxIdx D ε y + 1) := by
  have h := exists_lt_gridPt hD hε y
  unfold boxIdx
  rw [dif_pos h]
  exact Nat.find_spec h

/-- **Covering**: every `y ⩾ D^{ε²}` lies in the interval `[D_n, D_{n+1})` of index
`n = boxIdx y`. -/
theorem gridPt_boxIdx_le (hD : 1 < D) (hε : 0 < ε) {y : ℝ} (hy : gridPt D ε 0 ≤ y) :
    gridPt D ε (boxIdx D ε y) ≤ y := by
  have h := exists_lt_gridPt hD hε y
  unfold boxIdx
  rw [dif_pos h]
  rcases hn : Nat.find h with _ | n
  · exact hy
  · have := Nat.find_min h (by rw [hn]; exact Nat.lt_succ_self n)
    exact not_lt.mp this

/-- **Disjointness**: the interval containing `y` is unique. -/
theorem boxIdx_unique (hD : 1 < D) (hε : 0 < ε) {y : ℝ} {n : ℕ} (h1 : gridPt D ε n ≤ y)
    (h2 : y < gridPt D ε (n + 1)) : boxIdx D ε y = n := by
  have h := exists_lt_gridPt hD hε y
  have hle : boxIdx D ε y ≤ n := by
    unfold boxIdx; rw [dif_pos h]; exact Nat.find_min' h h2
  refine le_antisymm hle (not_lt.mp fun hlt => ?_)
  have := lt_gridPt_boxIdx_succ hD hε y
  have hmono := (gridPt_strictMono hD hε).monotone (Nat.succ_le_of_lt hlt)
  linarith

theorem boxIdx_mono (hD : 1 < D) (hε : 0 < ε) : Monotone (boxIdx D ε) := by
  intro y y' hyy
  have h := exists_lt_gridPt hD hε y
  have h' := exists_lt_gridPt hD hε y'
  unfold boxIdx
  rw [dif_pos h, dif_pos h']
  exact Nat.find_mono fun n hn => lt_of_le_of_lt hyy hn

/-- The upper end of the interval: `y < D_n^{1+η}` for `n = boxIdx y`. -/
theorem lt_gridPt_boxIdx_rpow (hD : 1 < D) (hε : 0 < ε) (y : ℝ) :
    y < gridPt D ε (boxIdx D ε y) ^ (1 + eta ε) := by
  rw [← gridPt_succ (by linarith)]
  exact lt_gridPt_boxIdx_succ hD hε y

/-! ### Rosser's conditions with weights -/

/-- Rosser's admissibility with the primes replaced by weights `w`: every `q ∈ S` at a tested
position (`k + pos S q` even) has `m · ∏_{r ∈ S, r > q} w r · (w q)³ < D'`. With `w p = p` this
is `rosserAdm`; with `w p = D_{boxIdx p}` it is the condition on the interval endpoints. -/
def admW (Dl : ℝ) (w : ℕ → ℝ) (k : ℕ) (m : ℝ) (S : Finset ℕ) : Prop :=
  ∀ q ∈ S, (k + pos S q) % 2 = 0 →
    m * (∏ r ∈ S.filter (fun r => q < r), w r) * w q ^ 3 < Dl

theorem prod_filter_lt_insert_w (w : ℕ → ℝ) {S : Finset ℕ} {p q : ℕ} (hS : ∀ r ∈ S, r < p)
    (hq : q ∈ S) :
    ∏ r ∈ (insert p S).filter (fun r => q < r), w r =
      w p * ∏ r ∈ S.filter (fun r => q < r), w r := by
  have hpS : p ∉ S := fun h => lt_irrefl p (hS p h)
  rw [filter_insert, if_pos (hS q hq), prod_insert (fun h => hpS (mem_filter.mp h).1)]

/-- The insertion rule, as `RosserWeights.rosserAdm_insert`. -/
theorem admW_insert {Dl : ℝ} {w : ℕ → ℝ} {k : ℕ} {m : ℝ} {S : Finset ℕ} {p : ℕ}
    (hS : ∀ r ∈ S, r < p) :
    admW Dl w k m (insert p S) ↔
      ((k + 1) % 2 = 0 → m * w p ^ 3 < Dl) ∧ admW Dl w (k + 1) (m * w p) S := by
  constructor
  · intro h
    refine ⟨fun hk => ?_, fun q hq hk => ?_⟩
    · have := h p (mem_insert_self p S) (by rwa [FundamentalLemma.pos_insert_self hS])
      rwa [RosserWeights.filter_lt_insert_self hS, prod_empty, mul_one] at this
    · have := h q (mem_insert_of_mem hq)
        (by rwa [FundamentalLemma.pos_insert_of_mem hS hq, ← add_assoc, add_right_comm])
      rwa [prod_filter_lt_insert_w w hS hq, ← mul_assoc] at this
  · rintro ⟨h1, h2⟩ q hq hk
    rcases mem_insert.mp hq with rfl | hq
    · rw [FundamentalLemma.pos_insert_self hS] at hk
      rw [RosserWeights.filter_lt_insert_self hS, prod_empty, mul_one]
      exact h1 hk
    · rw [FundamentalLemma.pos_insert_of_mem hS hq, ← add_assoc, add_right_comm] at hk
      rw [prod_filter_lt_insert_w w hS hq, ← mul_assoc]
      exact h2 q hq hk

/-- `rosserAdm` is `admW` with the primes as weights. -/
theorem rosserAdm_iff_admW (Dl : ℝ) (k : ℕ) (S : Finset ℕ) :
    rosserAdm Dl k 1 S ↔ admW Dl (fun p => (p : ℝ)) k 1 S := by
  unfold rosserAdm admW
  refine forall₂_congr fun q _ => imp_congr_right fun _ => ?_
  push_cast
  rfl

/-- Smaller weights keep admissibility. -/
theorem admW_mono {Dl : ℝ} {w₁ w₂ : ℕ → ℝ} {k : ℕ} {m : ℝ} {S : Finset ℕ}
    (hw : ∀ q ∈ S, 0 ≤ w₁ q ∧ w₁ q ≤ w₂ q) (hm : 0 ≤ m) :
    admW Dl w₂ k m S → admW Dl w₁ k m S := by
  intro h q hq hk
  refine lt_of_le_of_lt ?_ (h q hq hk)
  have hp : ∏ r ∈ S.filter (fun r => q < r), w₁ r ≤ ∏ r ∈ S.filter (fun r => q < r), w₂ r :=
    Finset.prod_le_prod₀ (fun r hr => (hw r (mem_filter.mp hr).1).1)
      (fun r hr => (hw r (mem_filter.mp hr).1).2)
  have hp0 : 0 ≤ ∏ r ∈ S.filter (fun r => q < r), w₁ r :=
    prod_nonneg fun r hr => (hw r (mem_filter.mp hr).1).1
  have hq3 : w₁ q ^ 3 ≤ w₂ q ^ 3 := pow_le_pow_left₀ (hw q hq).1 (hw q hq).2 3
  have h30 : 0 ≤ w₁ q ^ 3 := pow_nonneg (hw q hq).1 3
  calc m * (∏ r ∈ S.filter (fun r => q < r), w₁ r) * w₁ q ^ 3
      ≤ m * (∏ r ∈ S.filter (fun r => q < r), w₂ r) * w₂ q ^ 3 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hp hm) hq3 h30
        exact mul_nonneg hm (hp0.trans hp)

/-- The power transfer: weights `w₁ ⩽ w₂^θ` turn admissibility at level `D'^{1/θ}` for `w₂`
into admissibility at level `D'` for `w₁` (used with `p < D_n^{1+η}`). -/
theorem admW_rpow {Dl θ : ℝ} {w₁ w₂ : ℕ → ℝ} {k : ℕ} {S : Finset ℕ} (hθ : 0 < θ) (hDl : 0 < Dl)
    (hw : ∀ q ∈ S, 0 ≤ w₁ q ∧ 0 ≤ w₂ q ∧ w₁ q ≤ w₂ q ^ θ) :
    admW (Dl ^ (1 / θ)) w₂ k 1 S → admW Dl w₁ k 1 S := by
  intro h q hq hk
  have h2 := h q hq hk
  rw [one_mul] at h2 ⊢
  set F := S.filter (fun r => q < r)
  have hF : ∀ r ∈ F, r ∈ S := fun r hr => (mem_filter.mp hr).1
  have hX0 : 0 ≤ (∏ r ∈ F, w₂ r) * w₂ q ^ 3 :=
    mul_nonneg (prod_nonneg fun r hr => (hw r (hF r hr)).2.1) (pow_nonneg (hw q hq).2.1 3)
  have hle : (∏ r ∈ F, w₁ r) * w₁ q ^ 3 ≤ ((∏ r ∈ F, w₂ r) * w₂ q ^ 3) ^ θ := by
    rw [Real.mul_rpow (prod_nonneg fun r hr => (hw r (hF r hr)).2.1)
      (pow_nonneg (hw q hq).2.1 3), ← Real.finsetProd_rpow F _ (fun r hr => (hw r (hF r hr)).2.1)]
    have hq3 : w₁ q ^ 3 ≤ (w₂ q ^ 3) ^ θ := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (hw q hq).2.1, mul_comm,
        Real.rpow_mul (hw q hq).2.1]
      exact Real.rpow_le_rpow (hw q hq).1 (hw q hq).2.2 (by norm_num)
    apply mul_le_mul (Finset.prod_le_prod₀ (fun r hr => (hw r (hF r hr)).1)
      (fun r hr => (hw r (hF r hr)).2.2)) hq3 (pow_nonneg (hw q hq).1 3)
    exact prod_nonneg fun r hr => Real.rpow_nonneg (hw r (hF r hr)).2.1 θ
  refine lt_of_le_of_lt hle ?_
  have := Real.rpow_lt_rpow hX0 h2 hθ
  rwa [← Real.rpow_mul hDl.le, one_div, inv_mul_cancel₀ hθ.ne', Real.rpow_one] at this

/-! ### Signatures and Rosser's conditions on lists -/

/-- The signature of a set `S`: the multiset of the interval indices `b p` of its elements. -/
def sig (b : ℕ → ℕ) (S : Finset ℕ) : Multiset ℕ := S.val.map b

/-- Rosser's conditions on a list of weights read from the top (largest first): the head is at
position one and tested iff `k + 1` is even, with running product `m`. -/
def admL (Dl : ℝ) : ℕ → ℝ → List ℝ → Prop
  | _, _, [] => True
  | k, m, x :: L => ((k + 1) % 2 = 0 → m * x ^ 3 < Dl) ∧ admL Dl (k + 1) (m * x) L

theorem sort_insert_ge {S : Finset ℕ} {p : ℕ} (hS : ∀ r ∈ S, r < p) :
    p :: S.sort (· ≥ ·) = (insert p S).sort (· ≥ ·) := by
  have hpS : p ∉ S := fun h => lt_irrefl p (hS p h)
  rw [Finset.sort_insert (r := (· ≥ ·)) (fun b hb => (hS b hb).le) hpS]

/-- On sets, `admW` is `admL` on the weights of the elements sorted downwards. -/
theorem admW_iff_admL (Dl : ℝ) (w : ℕ → ℝ) (S : Finset ℕ) :
    ∀ (k : ℕ) (m : ℝ), admW Dl w k m S ↔ admL Dl k m ((S.sort (· ≥ ·)).map w) := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro k m
    simp only [Finset.sort_empty, List.map_nil, admL, iff_true]
    intro q hq; exact absurd hq (notMem_empty q)
  | insert p S hS ih =>
    intro k m
    rw [admW_insert hS, ← sort_insert_ge hS, List.map_cons, admL, ih]

/-- For monotone `b`, sorting the set and reading off `b` gives the sorted signature. -/
theorem sort_map_eq_sort_sig {b : ℕ → ℕ} (hb : Monotone b) (S : Finset ℕ) :
    (S.sort (· ≥ ·)).map b = (sig b S).sort (· ≥ ·) := by
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·))
  · have := Finset.pairwise_sort S (· ≥ ·)
    exact List.pairwise_map.mpr (this.imp fun h => hb h)
  · exact Multiset.pairwise_sort _ _
  · rw [← Multiset.coe_eq_coe, Multiset.sort_eq, sig, ← Multiset.map_coe, Finset.sort_eq]

/-- Rosser's conditions on a signature, with the interval endpoints `g n` as weights. -/
def sigAdm (Dl : ℝ) (g : ℕ → ℝ) (k : ℕ) (σ : Multiset ℕ) : Prop :=
  admL Dl k 1 ((σ.sort (· ≥ ·)).map g)

/-- `admW` with weights `g ∘ b` depends on `S` only through its signature. -/
theorem admW_comp_iff_sigAdm (Dl : ℝ) (g : ℕ → ℝ) {b : ℕ → ℕ} (hb : Monotone b) (k : ℕ)
    (S : Finset ℕ) : admW Dl (fun p => g (b p)) k 1 S ↔ sigAdm Dl g k (sig b S) := by
  rw [admW_iff_admL, sigAdm, ← sort_map_eq_sort_sig hb, List.map_map]
  rfl

/-! ### The boxed weights -/

/-- **The boxed Rosser weight** on a signature `σ` (Iwaniec (17)–(18)): `(−1)^{|σ|}` if Rosser's
conditions at offset `k` (`k = 1` upper, `k = 0` lower) hold on the interval endpoints `g` at
level `D'`, else `0`. The level is `D' = D` when `|σ| + k` is odd (the terms that can be enlarged
harmlessly) and `D' = D^{1/θ}` otherwise, with `θ = 1 + η`. -/
noncomputable def boxLam (D θ : ℝ) (g : ℕ → ℝ) (k : ℕ) (σ : Multiset ℕ) : ℝ :=
  if sigAdm (if (Multiset.card σ + k) % 2 = 1 then D else D ^ (1 / θ)) g k σ then
    (-1 : ℝ) ^ Multiset.card σ else 0

theorem abs_boxLam_le (D θ : ℝ) (g : ℕ → ℝ) (k : ℕ) (σ : Multiset ℕ) :
    |boxLam D θ g k σ| ≤ 1 := by
  unfold boxLam
  split_ifs <;> simp

theorem boxLam_zero (D θ : ℝ) (g : ℕ → ℝ) (k : ℕ) : boxLam D θ g k 0 = 1 := by
  unfold boxLam
  rw [if_pos] <;> simp [sigAdm, admL]

/-- The setting for the comparison: primes `⩾ D^{ε²}`, signature through `boxIdx`, endpoints
`gridPt`, `θ = 1 + η`. -/
structure Large (D ε : ℝ) (T : Finset ℕ) : Prop where
  one_lt : 1 < D
  pos : 0 < ε
  ge : ∀ p ∈ T, gridPt D ε 0 ≤ p

theorem large_weights {T : Finset ℕ} (hT : Large D ε T) :
    ∀ q ∈ T, 0 ≤ gridPt D ε (boxIdx D ε q) ∧ gridPt D ε (boxIdx D ε q) ≤ (q : ℝ) := fun q hq =>
  ⟨(gridPt_pos (by linarith [hT.one_lt]) _).le,
    gridPt_boxIdx_le hT.one_lt hT.pos (hT.ge q hq)⟩

/-- Rosser's conditions on the primes imply them on the interval endpoints. -/
theorem sigAdm_of_rosserAdm {T : Finset ℕ} (hT : Large D ε T) {Dl : ℝ} {k : ℕ}
    (h : rosserAdm Dl k 1 T) :
    sigAdm Dl (gridPt D ε) k (sig (fun p => boxIdx D ε p) T) := by
  have hb : Monotone (fun p : ℕ => boxIdx D ε p) := fun x y hxy =>
    boxIdx_mono hT.one_lt hT.pos (Nat.cast_le.mpr hxy)
  rw [← admW_comp_iff_sigAdm Dl (gridPt D ε) hb]
  exact admW_mono (large_weights hT) zero_le_one ((rosserAdm_iff_admW Dl k T).mp h)

/-- Rosser's conditions on the endpoints at level `D'^{1/(1+η)}` imply them on the primes at
level `D'`, since `p < D_n^{1+η}`. -/
theorem rosserAdm_of_sigAdm {T : Finset ℕ} (hT : Large D ε T) {Dl : ℝ} (hDl : 0 < Dl) {k : ℕ}
    (h : sigAdm (Dl ^ (1 / (1 + eta ε))) (gridPt D ε) k (sig (fun p => boxIdx D ε p) T)) :
    rosserAdm Dl k 1 T := by
  have hb : Monotone (fun p : ℕ => boxIdx D ε p) := fun x y hxy =>
    boxIdx_mono hT.one_lt hT.pos (Nat.cast_le.mpr hxy)
  rw [← admW_comp_iff_sigAdm _ (gridPt D ε) hb] at h
  rw [rosserAdm_iff_admW]
  refine admW_rpow (by linarith [eta_pos hT.pos]) hDl (fun q hq => ⟨Nat.cast_nonneg q,
    (gridPt_pos (by linarith [hT.one_lt]) _).le, ?_⟩) h
  exact (lt_gridPt_boxIdx_rpow hT.one_lt hT.pos q).le

theorem card_sig (b : ℕ → ℕ) (T : Finset ℕ) : Multiset.card (sig b T) = T.card := by
  simp [sig]

/-- **The upper comparison**: `λ⁺_D(T) ⩽ c⁺(sig T)` on every set of large primes. -/
theorem rosserUpper_le_boxLam {T : Finset ℕ} (hT : Large D ε T) :
    rosserUpper D T ≤ boxLam D (1 + eta ε) (gridPt D ε) 1 (sig (fun p => boxIdx D ε p) T) := by
  have hD0 : 0 < D := by linarith [hT.one_lt]
  unfold rosserUpper rosserLam boxLam
  rw [card_sig]
  rcases Nat.even_or_odd T.card with he | ho
  · have hlev : (T.card + 1) % 2 = 1 := by rcases he with ⟨j, hj⟩; omega
    rw [if_pos hlev]
    by_cases hr : rosserAdm D 1 1 T
    · rw [if_pos hr, if_pos (sigAdm_of_rosserAdm hT hr)]
    · rw [if_neg hr]
      split_ifs
      · rw [Even.neg_one_pow he]; norm_num
      · exact le_refl _
  · have hlev : ¬ (T.card + 1) % 2 = 1 := by rcases ho with ⟨j, hj⟩; omega
    rw [if_neg hlev]
    by_cases hc : sigAdm (D ^ (1 / (1 + eta ε))) (gridPt D ε) 1 (sig (fun p => boxIdx D ε p) T)
    · rw [if_pos hc, if_pos (rosserAdm_of_sigAdm hT hD0 hc)]
    · rw [if_neg hc]
      split_ifs
      · rw [Odd.neg_one_pow ho]; norm_num
      · exact le_refl _

/-- **The lower comparison**: `c⁻(sig T) ⩽ λ⁻_D(T)` on every set of large primes. -/
theorem boxLam_le_rosserLower {T : Finset ℕ} (hT : Large D ε T) :
    boxLam D (1 + eta ε) (gridPt D ε) 0 (sig (fun p => boxIdx D ε p) T) ≤ rosserLower D T := by
  have hD0 : 0 < D := by linarith [hT.one_lt]
  unfold rosserLower rosserLam boxLam
  rw [card_sig]
  rcases Nat.even_or_odd T.card with he | ho
  · have hlev : ¬ (T.card + 0) % 2 = 1 := by rcases he with ⟨j, hj⟩; omega
    rw [if_neg hlev]
    by_cases hc : sigAdm (D ^ (1 / (1 + eta ε))) (gridPt D ε) 0 (sig (fun p => boxIdx D ε p) T)
    · rw [if_pos hc, if_pos (rosserAdm_of_sigAdm hT hD0 hc)]
    · rw [if_neg hc]
      split_ifs
      · rw [Even.neg_one_pow he]; norm_num
      · exact le_refl _
  · have hlev : (T.card + 0) % 2 = 1 := by rcases ho with ⟨j, hj⟩; omega
    rw [if_pos hlev]
    by_cases hr : rosserAdm D 0 1 T
    · rw [if_pos hr, if_pos (sigAdm_of_rosserAdm hT hr)]
    · rw [if_neg hr]
      split_ifs
      · rw [Odd.neg_one_pow ho]; norm_num
      · exact le_refl _

/-! ### The boxed sieve: large primes in boxes, small primes pre-sifted (Lemma 4) -/

/-- The primes of `P` at or above `u = D^{ε²}` (boxed). -/
noncomputable def largePart (D ε : ℝ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun p => gridPt D ε 0 ≤ p)

/-- The primes of `P` below `u = D^{ε²}` (pre-sifted by the fundamental lemma). -/
noncomputable def smallPart (D ε : ℝ) (S : Finset ℕ) : Finset ℕ :=
  S.filter (fun p => ¬ gridPt D ε 0 ≤ p)

/-- The boxed coefficient of the large part: `c^ν(sig T)`. -/
noncomputable def boxCoef (D ε : ℝ) (k : ℕ) (T : Finset ℕ) : ℝ :=
  boxLam D (1 + eta ε) (gridPt D ε) k (sig (fun p => boxIdx D ε p) T)

/-- **The upper boxed weight** on `S ⊆ P`, Iwaniec's (17) combined with Lemma 4: the boxed
coefficient `c⁺` of the large part times the fundamental-lemma weight `φ⁺` (Rosser's upper
weight at level `D^ε`) of the small part when `c⁺ ⩾ 0`, and `φ⁻` when `c⁺ < 0`. -/
noncomputable def boxUpperW (D ε : ℝ) (S : Finset ℕ) : ℝ :=
  if 0 ≤ boxCoef D ε 1 (largePart D ε S) then
    boxCoef D ε 1 (largePart D ε S) * rosserUpper (D ^ ε) (smallPart D ε S)
  else boxCoef D ε 1 (largePart D ε S) * rosserLower (D ^ ε) (smallPart D ε S)

/-- **The lower boxed weight**, Iwaniec's (18) combined with Lemma 4: `c⁻` times `φ⁻` when
`c⁻ ⩾ 0`, and times `φ⁺` when `c⁻ < 0`. -/
noncomputable def boxLowerW (D ε : ℝ) (S : Finset ℕ) : ℝ :=
  if 0 ≤ boxCoef D ε 0 (largePart D ε S) then
    boxCoef D ε 0 (largePart D ε S) * rosserLower (D ^ ε) (smallPart D ε S)
  else boxCoef D ε 0 (largePart D ε S) * rosserUpper (D ^ ε) (smallPart D ε S)

theorem abs_boxUpperW_le (D ε : ℝ) (S : Finset ℕ) : |boxUpperW D ε S| ≤ 1 := by
  unfold boxUpperW boxCoef
  have h1 := abs_boxLam_le D (1 + eta ε) (gridPt D ε) 1 (sig (fun p => boxIdx D ε p)
    (largePart D ε S))
  split_ifs
  · rw [abs_mul]
    exact mul_le_one₀ h1 (abs_nonneg _) (RosserWeights.abs_rosserUpper_le _ _)
  · rw [abs_mul]
    exact mul_le_one₀ h1 (abs_nonneg _) (RosserWeights.abs_rosserLower_le _ _)

theorem abs_boxLowerW_le (D ε : ℝ) (S : Finset ℕ) : |boxLowerW D ε S| ≤ 1 := by
  unfold boxLowerW boxCoef
  have h1 := abs_boxLam_le D (1 + eta ε) (gridPt D ε) 0 (sig (fun p => boxIdx D ε p)
    (largePart D ε S))
  split_ifs
  · rw [abs_mul]
    exact mul_le_one₀ h1 (abs_nonneg _) (RosserWeights.abs_rosserLower_le _ _)
  · rw [abs_mul]
    exact mul_le_one₀ h1 (abs_nonneg _) (RosserWeights.abs_rosserUpper_le _ _)

/-- Splitting a sum over the divisors `∏ S ∣ n`, `S ⊆ P`, into the large and the small part. -/
theorem sum_dvd_split (D ε : ℝ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (n : ℕ)
    (f : Finset ℕ → Finset ℕ → ℝ) :
    ∑ S ∈ P.powerset.filter (fun S => (∏ p ∈ S, p) ∣ n), f (largePart D ε S) (smallPart D ε S) =
      ∑ T ∈ (largePart D ε P).powerset.filter (fun T => (∏ p ∈ T, p) ∣ n),
        ∑ d ∈ (smallPart D ε P).powerset.filter (fun d => (∏ p ∈ d, p) ∣ n), f T d := by
  rw [← sum_product']
  have hPr : ∀ S ⊆ P, ∀ p ∈ S, p.Prime := fun S hS p hp => hP p (hS hp)
  refine sum_nbij' (fun S => (largePart D ε S, smallPart D ε S)) (fun x => x.1 ∪ x.2)
    ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_powerset] at hS
    obtain ⟨hSP, hdvd⟩ := hS
    have hall := (RosserWeights.prod_dvd_iff_of_prime (hPr S hSP) n).mp hdvd
    simp only [mem_product, mem_filter, mem_powerset, largePart, smallPart]
    refine ⟨⟨filter_subset_filter _ hSP, ?_⟩, ⟨filter_subset_filter _ hSP, ?_⟩⟩
    · exact (RosserWeights.prod_dvd_iff_of_prime (fun p hp => hP p (hSP (mem_filter.mp hp).1))
        n).mpr fun p hp => hall p (mem_filter.mp hp).1
    · exact (RosserWeights.prod_dvd_iff_of_prime (fun p hp => hP p (hSP (mem_filter.mp hp).1))
        n).mpr fun p hp => hall p (mem_filter.mp hp).1
  · rintro ⟨T, d⟩ hx
    simp only [mem_product, mem_filter, mem_powerset, largePart, smallPart] at hx
    obtain ⟨⟨hT, hTd⟩, ⟨hd, hdd⟩⟩ := hx
    have hTP : T ⊆ P := hT.trans (filter_subset _ _)
    have hdP : d ⊆ P := hd.trans (filter_subset _ _)
    simp only [mem_filter, mem_powerset]
    refine ⟨union_subset hTP hdP, ?_⟩
    refine (RosserWeights.prod_dvd_iff_of_prime (hPr _ (union_subset hTP hdP)) n).mpr ?_
    intro p hp
    rcases mem_union.mp hp with hp | hp
    · exact (RosserWeights.prod_dvd_iff_of_prime (hPr T hTP) n).mp hTd p hp
    · exact (RosserWeights.prod_dvd_iff_of_prime (hPr d hdP) n).mp hdd p hp
  · intro S _
    simp only [largePart, smallPart]
    exact filter_union_filter_not_eq _ _
  · rintro ⟨T, d⟩ hx
    simp only [mem_product, mem_filter, mem_powerset, largePart, smallPart] at hx
    obtain ⟨⟨hT, _⟩, ⟨hd, _⟩⟩ := hx
    simp only [largePart, smallPart, Prod.mk.injEq]
    constructor
    · ext p
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hp | hp, hge⟩
        · exact hp
        · exact absurd hge (mem_filter.mp (hd hp)).2
      · intro hp; exact ⟨Or.inl hp, (mem_filter.mp (hT hp)).2⟩
    · ext p
      simp only [mem_filter, mem_union]
      constructor
      · rintro ⟨hp | hp, hge⟩
        · exact absurd (mem_filter.mp (hT hp)).2 hge
        · exact hp
      · intro hp; exact ⟨Or.inr hp, (mem_filter.mp (hd hp)).2⟩
  · intro S _
    rfl

theorem indicator_split (D ε : ℝ) (P : Finset ℕ) (n : ℕ) :
    (if ∀ p ∈ P, ¬ p ∣ n then (1 : ℝ) else 0) =
      (if ∀ p ∈ smallPart D ε P, ¬ p ∣ n then 1 else 0) *
        (if ∀ p ∈ largePart D ε P, ¬ p ∣ n then 1 else 0) := by
  have hiff : (∀ p ∈ P, ¬ p ∣ n) ↔
      (∀ p ∈ smallPart D ε P, ¬ p ∣ n) ∧ ∀ p ∈ largePart D ε P, ¬ p ∣ n := by
    simp only [smallPart, largePart, mem_filter]
    constructor
    · intro h; exact ⟨fun p hp => h p hp.1, fun p hp => h p hp.1⟩
    · intro h p hp
      by_cases hge : gridPt D ε 0 ≤ p
      · exact h.2 p ⟨hp, hge⟩
      · exact h.1 p ⟨hp, hge⟩
  rw [if_congr hiff rfl rfl]
  by_cases h1 : ∀ p ∈ smallPart D ε P, ¬ p ∣ n
  · by_cases h2 : ∀ p ∈ largePart D ε P, ¬ p ∣ n
    · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2, mul_one]
    · rw [if_neg (fun h => h2 h.2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 h.1), if_neg h1, zero_mul]

theorem large_of_largePart (hD : 1 < D) (hε : 0 < ε) {P T : Finset ℕ}
    (hT : T ⊆ largePart D ε P) : Large D ε T :=
  ⟨hD, hε, fun _ hp => (mem_filter.mp (hT hp)).2⟩

/-- **The upper boxed sandwich** (Iwaniec (15), (17) and Lemma 4, pointwise): for every `n`,
`1_{no p ∈ P divides n} ⩽ Σ_{S ⊆ P, ∏ S ∣ n} λ⁺_box(S)`. -/
theorem boxUpper_sandwich (hD : 1 < D) (hε : 0 < ε) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (n : ℕ) :
    (if ∀ p ∈ P, ¬ p ∣ n then (1 : ℝ) else 0) ≤
      ∑ S ∈ P.powerset.filter (fun S => (∏ p ∈ S, p) ∣ n), boxUpperW D ε S := by
  have hPs : ∀ p ∈ smallPart D ε P, p.Prime := fun p hp => hP p (mem_filter.mp hp).1
  have hPl : ∀ p ∈ largePart D ε P, p.Prime := fun p hp => hP p (mem_filter.mp hp).1
  set Is : ℝ := if ∀ p ∈ smallPart D ε P, ¬ p ∣ n then 1 else 0
  set Il : ℝ := if ∀ p ∈ largePart D ε P, ¬ p ∣ n then 1 else 0
  have hIs0 : 0 ≤ Is := by simp only [Is]; split_ifs <;> norm_num
  have hup := RosserWeights.rosserUpper_sandwich (D ^ ε) hPs n
  have hlow := RosserWeights.rosserLower_sandwich (D ^ ε) hPs n
  have hsum : ∑ S ∈ P.powerset.filter (fun S => (∏ p ∈ S, p) ∣ n), boxUpperW D ε S =
      ∑ T ∈ (largePart D ε P).powerset.filter (fun T => (∏ p ∈ T, p) ∣ n),
        ∑ d ∈ (smallPart D ε P).powerset.filter (fun d => (∏ p ∈ d, p) ∣ n),
          (if 0 ≤ boxCoef D ε 1 T then boxCoef D ε 1 T * rosserUpper (D ^ ε) d
            else boxCoef D ε 1 T * rosserLower (D ^ ε) d) :=
    sum_dvd_split D ε hP n (fun T d => if 0 ≤ boxCoef D ε 1 T then
      boxCoef D ε 1 T * rosserUpper (D ^ ε) d else boxCoef D ε 1 T * rosserLower (D ^ ε) d)
  rw [hsum, indicator_split D ε P n]
  have hterm : ∀ T, boxCoef D ε 1 T * Is ≤
      ∑ d ∈ (smallPart D ε P).powerset.filter (fun d => (∏ p ∈ d, p) ∣ n),
        (if 0 ≤ boxCoef D ε 1 T then boxCoef D ε 1 T * rosserUpper (D ^ ε) d
          else boxCoef D ε 1 T * rosserLower (D ^ ε) d) := by
    intro T
    by_cases hc : 0 ≤ boxCoef D ε 1 T
    · simp only [if_pos hc, ← mul_sum]
      exact mul_le_mul_of_nonneg_left hup hc
    · simp only [if_neg hc, ← mul_sum]
      exact mul_le_mul_of_nonpos_left hlow (le_of_not_ge hc)
  have hcomp : Il ≤ ∑ T ∈ (largePart D ε P).powerset.filter (fun T => (∏ p ∈ T, p) ∣ n),
      boxCoef D ε 1 T := by
    refine (RosserWeights.rosserUpper_sandwich D hPl n).trans (sum_le_sum fun T hT => ?_)
    exact rosserUpper_le_boxLam (large_of_largePart hD hε (mem_powerset.mp (mem_filter.mp hT).1))
  calc Is * Il ≤ Is * ∑ T ∈ (largePart D ε P).powerset.filter (fun T => (∏ p ∈ T, p) ∣ n),
        boxCoef D ε 1 T := mul_le_mul_of_nonneg_left hcomp hIs0
    _ = ∑ T ∈ (largePart D ε P).powerset.filter (fun T => (∏ p ∈ T, p) ∣ n),
        boxCoef D ε 1 T * Is := by rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ _ := sum_le_sum fun T _ => hterm T

/-- **The lower boxed sandwich** (Iwaniec (16), (18) and Lemma 4, pointwise): for every `n`,
`Σ_{S ⊆ P, ∏ S ∣ n} λ⁻_box(S) ⩽ 1_{no p ∈ P divides n}`. -/
theorem boxLower_sandwich (hD : 1 < D) (hε : 0 < ε) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (n : ℕ) :
    ∑ S ∈ P.powerset.filter (fun S => (∏ p ∈ S, p) ∣ n), boxLowerW D ε S ≤
      if ∀ p ∈ P, ¬ p ∣ n then (1 : ℝ) else 0 := by
  have hPs : ∀ p ∈ smallPart D ε P, p.Prime := fun p hp => hP p (mem_filter.mp hp).1
  have hPl : ∀ p ∈ largePart D ε P, p.Prime := fun p hp => hP p (mem_filter.mp hp).1
  set Is : ℝ := if ∀ p ∈ smallPart D ε P, ¬ p ∣ n then 1 else 0
  set Il : ℝ := if ∀ p ∈ largePart D ε P, ¬ p ∣ n then 1 else 0
  have hIs0 : 0 ≤ Is := by simp only [Is]; split_ifs <;> norm_num
  have hup := RosserWeights.rosserUpper_sandwich (D ^ ε) hPs n
  have hlow := RosserWeights.rosserLower_sandwich (D ^ ε) hPs n
  have hsum : ∑ S ∈ P.powerset.filter (fun S => (∏ p ∈ S, p) ∣ n), boxLowerW D ε S =
      ∑ T ∈ (largePart D ε P).powerset.filter (fun T => (∏ p ∈ T, p) ∣ n),
        ∑ d ∈ (smallPart D ε P).powerset.filter (fun d => (∏ p ∈ d, p) ∣ n),
          (if 0 ≤ boxCoef D ε 0 T then boxCoef D ε 0 T * rosserLower (D ^ ε) d
            else boxCoef D ε 0 T * rosserUpper (D ^ ε) d) :=
    sum_dvd_split D ε hP n (fun T d => if 0 ≤ boxCoef D ε 0 T then
      boxCoef D ε 0 T * rosserLower (D ^ ε) d else boxCoef D ε 0 T * rosserUpper (D ^ ε) d)
  rw [hsum, indicator_split D ε P n]
  have hterm : ∀ T,
      ∑ d ∈ (smallPart D ε P).powerset.filter (fun d => (∏ p ∈ d, p) ∣ n),
        (if 0 ≤ boxCoef D ε 0 T then boxCoef D ε 0 T * rosserLower (D ^ ε) d
          else boxCoef D ε 0 T * rosserUpper (D ^ ε) d) ≤ boxCoef D ε 0 T * Is := by
    intro T
    by_cases hc : 0 ≤ boxCoef D ε 0 T
    · simp only [if_pos hc, ← mul_sum]
      exact mul_le_mul_of_nonneg_left hlow hc
    · simp only [if_neg hc, ← mul_sum]
      exact mul_le_mul_of_nonpos_left hup (le_of_not_ge hc)
  have hcomp : ∑ T ∈ (largePart D ε P).powerset.filter (fun T => (∏ p ∈ T, p) ∣ n),
      boxCoef D ε 0 T ≤ Il := by
    refine (sum_le_sum fun T hT => ?_).trans (RosserWeights.rosserLower_sandwich D hPl n)
    exact boxLam_le_rosserLower (large_of_largePart hD hε (mem_powerset.mp (mem_filter.mp hT).1))
  calc _ ≤ ∑ T ∈ (largePart D ε P).powerset.filter (fun T => (∏ p ∈ T, p) ∣ n),
        boxCoef D ε 0 T * Is := sum_le_sum fun T _ => hterm T
    _ = Is * ∑ T ∈ (largePart D ε P).powerset.filter (fun T => (∏ p ∈ T, p) ∣ n),
        boxCoef D ε 0 T := by rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _
    _ ≤ Is * Il := mul_le_mul_of_nonneg_left hcomp hIs0

open LinearSieve (siftedSum divSum sieveRemainder)

/-- The weighted divisor sums split into main term and remainder, for any weights. -/
theorem sum_lam_divSum_gen (a : ℕ → ℝ) (N : ℕ) (X : ℝ) (δ : ℕ → ℝ) (P : Finset ℕ)
    (lam : Finset ℕ → ℝ) :
    ∑ S ∈ P.powerset, lam S * divSum a N (∏ p ∈ S, p) =
      X * ∑ S ∈ P.powerset, lam S * ∏ p ∈ S, δ p +
        ∑ S ∈ P.powerset, lam S * sieveRemainder a N X δ S := by
  unfold sieveRemainder
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  ring

/-- **The upper sieve inequality with boxed weights** (Iwaniec's (10), combinatorial part):
for `a ⩾ 0` on `[1, N]`,
`S(a, P) ⩽ X·Σ_S λ⁺_box(S) ∏_{p∈S} δ(p) + Σ_S λ⁺_box(S) r_S`. Unconditional. -/
theorem siftedSum_le_box (hD : 1 < D) (hε : 0 < ε) (a : ℕ → ℝ) (N : ℕ) (X : ℝ) (δ : ℕ → ℝ)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (ha : ∀ n ∈ Icc 1 N, 0 ≤ a n) :
    siftedSum a N P ≤ X * ∑ S ∈ P.powerset, boxUpperW D ε S * ∏ p ∈ S, δ p +
      ∑ S ∈ P.powerset, boxUpperW D ε S * sieveRemainder a N X δ S := by
  rw [← sum_lam_divSum_gen, ← RosserWeights.sum_mul_sum_rosser, RosserWeights.siftedSum_eq_sum_mul]
  exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (boxUpper_sandwich hD hε hP n) (ha n hn)

/-- **The lower sieve inequality with boxed weights** (Iwaniec's (11), combinatorial part):
for `a ⩾ 0` on `[1, N]`,
`X·Σ_S λ⁻_box(S) ∏_{p∈S} δ(p) + Σ_S λ⁻_box(S) r_S ⩽ S(a, P)`. Unconditional. -/
theorem siftedSum_ge_box (hD : 1 < D) (hε : 0 < ε) (a : ℕ → ℝ) (N : ℕ) (X : ℝ) (δ : ℕ → ℝ)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (ha : ∀ n ∈ Icc 1 N, 0 ≤ a n) :
    X * ∑ S ∈ P.powerset, boxLowerW D ε S * ∏ p ∈ S, δ p +
      ∑ S ∈ P.powerset, boxLowerW D ε S * sieveRemainder a N X δ S ≤ siftedSum a N P := by
  rw [← sum_lam_divSum_gen, ← RosserWeights.sum_mul_sum_rosser, RosserWeights.siftedSum_eq_sum_mul]
  exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (boxLower_sandwich hD hε hP n) (ha n hn)

end IwaniecWeights

end PsiQ2
