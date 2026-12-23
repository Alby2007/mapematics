import PsiQ2.SophieGermain.LowerBound.FundamentalLemma
import PsiQ2.SophieGermain.LowerBound.LinearSieve

/-!
# Rosser's weights at `β = 2` and the sandwich property (Brief 77, WS2)

**Unconditional file.** This is the first stage of the proof of `linearSieve_obligation`
(blueprint §34.2 of `docs/sg_character_large_sieve.md`, nodes A1–A6). Nothing here
changes the status of any obligation. The sandwich and the reduction to `G±` are
classical and elementary; the analytic part of the linear sieve (the main-term
analysis `G± ≈ V·F(s)`, `V·f(s)`) is later work.

The weights follow Kumchev–Tolev, arXiv math/0412220, (4.17)–(4.18), PDF p. 32. For
squarefree `d = p₁ ⋯ p_r` with `p₁ > ⋯ > p_r`:
* `λ⁺(d) = (−1)^r` if `p₁ ⋯ p_{m−1} p_m³ < D` at every **odd** position `m`;
* `λ⁻(d) = (−1)^r` if the same holds at every **even** position `m`;
* `λ±(d) = 0` otherwise, and `λ±(1) = 1`.

Squarefree `d` are represented by subsets `S` of the sifting set `P`, with `d = ∏ S`, as
in `LinearSieve.divSum` and `LinearSieve.sieveRemainder`. Positions are counted from
the largest element (`FundamentalLemma.pos`).

`rosserAdm D k m S` is admissibility at offset `k`, with the running product scaled by
`m`. Then `λ⁻` is offset `0` and `λ⁺` offset `1`, both at `m = 1`. The scale `m` makes
the insertion rule `rosserAdm_insert` exact without division: putting `p` on top of `S`
multiplies the running product of every element of `S` by `p`.

The sandwich (`rosserLower_sandwich`, `rosserUpper_sandwich`) is the sign induction
`rosserW_sign`, the proof of Lichtman, arXiv 2109.02851, Lemma 4.3 (PDF p. 15),
organised as in `FundamentalLemma.sieve_sign` with the level carried along. The
reduction (`siftedSum_le_rosser`, `siftedSum_ge_rosser`) is Kumchev–Tolev (4.13)–(4.14).

Note on the support (`rosserLower_support`). Read literally, Kumchev–Tolev (4.11)
claims `λ⁻(d) = 0` for `d ⩾ D`. That fails at a single prime, since `λ⁻(p) = −1` for
every `p`: no condition applies at `r = 1`. The statement here assumes every prime of `P`
is `< D`, which holds where the source uses the weights.
-/

namespace PsiQ2

open Finset

namespace RosserWeights

attribute [local instance] Classical.propDecidable

open FundamentalLemma (pos below E)

/-! ### The weights -/

/-- **Admissibility** at offset `k` with scale `m`. Every `q ∈ S` whose position `pos S q`
has `k + pos S q` even satisfies `m · (∏_{r ∈ S, r > q} r) · q³ < D`. -/
def rosserAdm (D : ℝ) (k m : ℕ) (S : Finset ℕ) : Prop :=
  ∀ q ∈ S, (k + pos S q) % 2 = 0 →
    ((m * (∏ r ∈ S.filter (fun r => q < r), r) * q ^ 3 : ℕ) : ℝ) < D

/-- The weight at offset `k`: `(−1)^{|S|}` on admissible `S`, else `0`. -/
noncomputable def rosserLam (D : ℝ) (k : ℕ) (S : Finset ℕ) : ℝ :=
  if rosserAdm D k 1 S then (-1 : ℝ) ^ S.card else 0

/-- **Rosser's lower weight** `λ⁻` (Kumchev–Tolev (4.18)): conditions at even positions. -/
noncomputable def rosserLower (D : ℝ) (S : Finset ℕ) : ℝ := rosserLam D 0 S

/-- **Rosser's upper weight** `λ⁺` (Kumchev–Tolev (4.17)): conditions at odd positions. -/
noncomputable def rosserUpper (D : ℝ) (S : Finset ℕ) : ℝ := rosserLam D 1 S

/-- The weight as a function of `d`: the weight of the subset of `P` whose product is `d`
(and `0` if there is none). `rosserWeight_prod` identifies it with the subset view. -/
noncomputable def rosserWeight (D : ℝ) (k : ℕ) (P : Finset ℕ) (d : ℕ) : ℝ :=
  ∑ S ∈ P.powerset.filter (fun S => ∏ p ∈ S, p = d), rosserLam D k S

/-! ### The insertion rule -/

theorem filter_lt_insert_self {S : Finset ℕ} {p : ℕ} (hS : ∀ r ∈ S, r < p) :
    (insert p S).filter (fun r => p < r) = ∅ := by
  refine filter_eq_empty_iff.mpr fun r hr => ?_
  rcases mem_insert.mp hr with rfl | hr
  · exact lt_irrefl r
  · exact not_lt.mpr (hS r hr).le

theorem prod_filter_lt_insert_of_mem {S : Finset ℕ} {p q : ℕ} (hS : ∀ r ∈ S, r < p)
    (hq : q ∈ S) :
    ∏ r ∈ (insert p S).filter (fun r => q < r), r = p * ∏ r ∈ S.filter (fun r => q < r), r := by
  have hpS : p ∉ S := fun h => lt_irrefl p (hS p h)
  rw [filter_insert, ite_eq_left (hS q hq), prod_insert (fun h => hpS (mem_filter.mp h).1)]

/-- **The insertion rule** (blueprint A2). For `p` above every element of `S`, `p` sits at
position one: it is tested iff `k + 1` is even, with running product `1`; every element
of `S` moves down one position and its running product gains the factor `p`. -/
theorem rosserAdm_insert {D : ℝ} {k m : ℕ} {S : Finset ℕ} {p : ℕ} (hS : ∀ r ∈ S, r < p) :
    rosserAdm D k m (insert p S) ↔
      ((k + 1) % 2 = 0 → ((m * p ^ 3 : ℕ) : ℝ) < D) ∧ rosserAdm D (k + 1) (m * p) S := by
  constructor
  · intro h
    refine ⟨fun hk => ?_, fun q hq hk => ?_⟩
    · have := h p (mem_insert_self p S) (by rwa [FundamentalLemma.pos_insert_self hS])
      rwa [filter_lt_insert_self hS, prod_empty, mul_one] at this
    · have := h q (mem_insert_of_mem hq)
        (by rwa [FundamentalLemma.pos_insert_of_mem hS hq, ← add_assoc, add_right_comm])
      rwa [prod_filter_lt_insert_of_mem hS hq, ← mul_assoc] at this
  · rintro ⟨h1, h2⟩ q hq hk
    rcases mem_insert.mp hq with rfl | hq
    · rw [FundamentalLemma.pos_insert_self hS] at hk
      rw [filter_lt_insert_self hS, prod_empty, mul_one]
      exact h1 hk
    · rw [FundamentalLemma.pos_insert_of_mem hS hq, ← add_assoc, add_right_comm] at hk
      rw [prod_filter_lt_insert_of_mem hS hq, ← mul_assoc]
      exact h2 q hq hk

theorem rosserAdm_empty (D : ℝ) (k m : ℕ) : rosserAdm D k m ∅ :=
  fun q hq => absurd hq (notMem_empty q)

/-! ### The recursion and the sign induction -/

section Sign

variable (P : Finset ℕ) (D : ℝ)

/-- The truncated weighted sum `Σ_{S ⊆ P ∩ [0, t), admissible} (−1)^{|S|} ∏_{q∈S} h(q)`. -/
noncomputable def rosserW (h : ℕ → ℝ) (t k m : ℕ) : ℝ :=
  ∑ S ∈ (below P t).powerset.filter (rosserAdm D k m), (-1 : ℝ) ^ S.card * ∏ q ∈ S, h q

variable {P D}

theorem rosserW_zero (h : ℕ → ℝ) (k m : ℕ) : rosserW P D h 0 k m = 1 := by
  unfold rosserW
  rw [FundamentalLemma.below_zero, powerset_empty, filter_singleton,
    ite_eq_left (rosserAdm_empty D k m), sum_singleton]
  simp

/-- **The recursion** (blueprint A3). Adding the prime `t` peels off the sets with largest
element `t`: `W(t + 1, k, m) = W(t, k, m) − 1_{t ∈ P, allowed} h(t) W(t, k + 1, m t)`. -/
theorem rosserW_succ (h : ℕ → ℝ) (t k m : ℕ) :
    rosserW P D h (t + 1) k m = rosserW P D h t k m -
      (if t ∈ P ∧ ((k + 1) % 2 = 0 → ((m * t ^ 3 : ℕ) : ℝ) < D) then
        h t * rosserW P D h t (k + 1) (m * t) else 0) := by
  by_cases ht : t ∈ P
  · unfold rosserW
    rw [FundamentalLemma.below_succ_of_mem ht, sum_filter,
      sum_powerset_insert (FundamentalLemma.notMem_below t), ← sum_filter]
    have hlt : ∀ S ∈ (below P t).powerset, ∀ r ∈ S, r < t := fun S hS r hr =>
      FundamentalLemma.lt_of_mem_below (mem_powerset.mp hS hr)
    have hnot : ∀ S ∈ (below P t).powerset, t ∉ S := fun S hS htS =>
      FundamentalLemma.notMem_below t (mem_powerset.mp hS htS)
    have key : ∑ S ∈ (below P t).powerset,
        (if rosserAdm D k m (insert t S) then
          (-1 : ℝ) ^ (insert t S).card * ∏ q ∈ insert t S, h q else 0) =
        -(if t ∈ P ∧ ((k + 1) % 2 = 0 → ((m * t ^ 3 : ℕ) : ℝ) < D) then
          h t * ∑ S ∈ (below P t).powerset.filter (rosserAdm D (k + 1) (m * t)),
            (-1 : ℝ) ^ S.card * ∏ q ∈ S, h q else 0) := by
      by_cases ha : (k + 1) % 2 = 0 → ((m * t ^ 3 : ℕ) : ℝ) < D
      · rw [ite_eq_left ⟨ht, ha⟩, sum_filter, mul_sum, ← sum_neg_distrib]
        refine sum_congr rfl fun S hS => ?_
        rw [rosserAdm_insert (hlt S hS), card_insert_of_notMem (hnot S hS),
          prod_insert (hnot S hS)]
        by_cases hA : rosserAdm D (k + 1) (m * t) S
        · rw [ite_eq_left ⟨ha, hA⟩, ite_eq_left hA]; ring
        · rw [ite_eq_right (fun h' => hA h'.2), ite_eq_right hA]; ring
      · rw [ite_eq_right (fun h' => ha h'.2), neg_zero]
        refine sum_eq_zero fun S hS => ?_
        rw [ite_eq_right]
        rw [rosserAdm_insert (hlt S hS)]
        exact fun h' => ha h'.1
    rw [key, sub_eq_add_neg]
  · unfold rosserW
    rw [FundamentalLemma.below_succ_of_notMem ht, ite_eq_right (fun h' => ht h'.1), sub_zero]

/-- **The sign pattern** (Lichtman, Lemma 4.3). For `0 ⩽ h ⩽ 1` on `P`: `E ⩾ 0`, and
`W(t, k, m) ⩽ E(t)` at even offsets, `W(t, k, m) ⩾ E(t)` at odd ones, for every level
`D` and scale `m`. -/
theorem rosserW_sign (h : ℕ → ℝ) (hh : ∀ q ∈ P, 0 ≤ h q ∧ h q ≤ 1) :
    ∀ t k m : ℕ, 0 ≤ E P h t ∧ (k % 2 = 0 → rosserW P D h t k m ≤ E P h t) ∧
      (k % 2 = 1 → E P h t ≤ rosserW P D h t k m) := by
  intro t
  induction t with
  | zero => intro k m; simp [rosserW_zero, FundamentalLemma.E_zero]
  | succ t ih =>
    intro k m
    have hE := (ih 0 1).1
    rw [rosserW_succ, FundamentalLemma.E_succ]
    refine ⟨?_, fun hk => ?_, fun hk => ?_⟩
    · split_ifs with ht
      · exact mul_nonneg hE (by linarith [(hh t ht).2])
      · linarith
    · have ha : (k + 1) % 2 = 0 → ((m * t ^ 3 : ℕ) : ℝ) < D := fun h' => by omega
      have h1 := (ih k m).2.1 hk
      have h2 := (ih (k + 1) (m * t)).2.2 (by omega)
      by_cases ht : t ∈ P
      · rw [ite_eq_left ⟨ht, ha⟩, ite_eq_left ht]
        have := (hh t ht).1
        nlinarith
      · rw [ite_eq_right (fun h' => ht h'.1), ite_eq_right ht]; linarith
    · have h1 := (ih k m).2.2 hk
      by_cases ht : t ∈ P
      · rw [ite_eq_left ht]
        have h0 := (hh t ht).1
        by_cases ha : (k + 1) % 2 = 0 → ((m * t ^ 3 : ℕ) : ℝ) < D
        · rw [ite_eq_left ⟨ht, ha⟩]
          have h2 := (ih (k + 1) (m * t)).2.1 (by omega)
          nlinarith
        · rw [ite_eq_right (fun h' => ha h'.2)]
          nlinarith
      · rw [ite_eq_right ht, ite_eq_right (fun h' => ht h'.1)]; linarith

end Sign

/-! ### Support and size (blueprint A5) -/

theorem nat_mul_le_cube {p q : ℕ} (hq : q < p) : p * q ≤ p ^ 3 := by
  have h1 : q ≤ p * p := le_trans hq.le (Nat.le_mul_self p)
  calc p * q ≤ p * (p * p) := Nat.mul_le_mul_left p h1
    _ = p ^ 3 := by ring

/-- The last tested position bounds the whole product. (i) At odd offset the top element
is tested, and a nonempty admissible `S` has `m · ∏ S < D`. (ii) At even offset the same
holds once `S` has two elements. -/
theorem rosserAdm_prod_lt {D : ℝ} (S : Finset ℕ) :
    ∀ k m : ℕ, rosserAdm D k m S →
      (k % 2 = 1 → S.Nonempty → ((m * ∏ p ∈ S, p : ℕ) : ℝ) < D) ∧
      (k % 2 = 0 → 2 ≤ S.card → ((m * ∏ p ∈ S, p : ℕ) : ℝ) < D) := by
  induction S using Finset.induction_on_max with
  | empty =>
    intro k m _
    exact ⟨fun _ h => absurd h (not_nonempty_empty), fun _ h => by simp at h⟩
  | insert p T hT ih =>
    intro k m hA
    have hpT : p ∉ T := fun h => lt_irrefl p (hT p h)
    obtain ⟨h1, h2⟩ := (rosserAdm_insert hT).mp hA
    have hprod : (m * ∏ q ∈ insert p T, q : ℕ) = m * p * ∏ q ∈ T, q := by
      rw [prod_insert hpT]; ring
    refine ⟨fun hk _ => ?_, fun hk hcard => ?_⟩
    · have hp3 := h1 (by omega)
      rw [hprod]
      rcases Nat.lt_or_ge T.card 2 with hc | hc
      · have hle : m * p * ∏ q ∈ T, q ≤ m * p ^ 3 := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | hc
          · rw [Nat.lt_one_iff, card_eq_zero] at hc
            subst hc
            rw [prod_empty, mul_one]
            exact Nat.mul_le_mul_left m (Nat.le_self_pow (by norm_num) p)
          · obtain ⟨q, rfl⟩ := card_eq_one.mp hc
            rw [prod_singleton, mul_assoc]
            exact Nat.mul_le_mul_left m (nat_mul_le_cube (hT q (mem_singleton_self q)))
        exact lt_of_le_of_lt (by exact_mod_cast hle) hp3
      · exact (ih (k + 1) (m * p) h2).2 (by omega) hc
    · rw [hprod]
      have hTne : T.Nonempty := by
        rw [card_insert_of_notMem hpT] at hcard
        exact card_pos.mp (by omega)
      exact (ih (k + 1) (m * p) h2).1 (by omega) hTne

theorem rosserAdm_one_of_rosserLam_ne_zero {D : ℝ} {k : ℕ} {S : Finset ℕ}
    (h : rosserLam D k S ≠ 0) : rosserAdm D k 1 S := by
  unfold rosserLam at h
  by_contra hA
  exact h (ite_eq_right hA)

/-- `|λ±| ⩽ 1` (Kumchev–Tolev (4.11)). -/
theorem abs_rosserLam_le (D : ℝ) (k : ℕ) (S : Finset ℕ) : |rosserLam D k S| ≤ 1 := by
  unfold rosserLam
  split_ifs
  · rw [abs_pow, abs_neg, abs_one, one_pow]
  · rw [abs_zero]; exact zero_le_one

theorem abs_rosserUpper_le (D : ℝ) (S : Finset ℕ) : |rosserUpper D S| ≤ 1 :=
  abs_rosserLam_le D 1 S

theorem abs_rosserLower_le (D : ℝ) (S : Finset ℕ) : |rosserLower D S| ≤ 1 :=
  abs_rosserLam_le D 0 S

/-- **The support of `λ⁺`** (Kumchev–Tolev (4.11)): `λ⁺(S) ≠ 0` forces `∏ S < D`. -/
theorem rosserUpper_support {D : ℝ} (hD : 1 < D) {S : Finset ℕ} (h : rosserUpper D S ≠ 0) :
    ((∏ p ∈ S, p : ℕ) : ℝ) < D := by
  have hA := rosserAdm_one_of_rosserLam_ne_zero h
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simpa using hD
  · simpa using (rosserAdm_prod_lt S 1 1 hA).1 rfl hne

/-- **The support of `λ⁻`**: `λ⁻(S) ≠ 0` forces `∏ S < D`, when every prime of `P` is
`< D` (needed: `λ⁻(p) = −1` for every single prime `p`). -/
theorem rosserLower_support {D : ℝ} (hD : 1 < D) {P S : Finset ℕ} (hPD : ∀ p ∈ P, (p : ℝ) < D)
    (hS : S ⊆ P) (h : rosserLower D S ≠ 0) : ((∏ p ∈ S, p : ℕ) : ℝ) < D := by
  have hA := rosserAdm_one_of_rosserLam_ne_zero h
  rcases Nat.lt_or_ge S.card 2 with hc | hc
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hc | hc
    · rw [Nat.lt_one_iff, card_eq_zero] at hc
      subst hc; simpa using hD
    · obtain ⟨q, rfl⟩ := card_eq_one.mp hc
      rw [prod_singleton]
      exact hPD q (hS (mem_singleton_self q))
  · simpa using (rosserAdm_prod_lt S 0 1 hA).2 rfl hc

/-- **The trivial case.** If the level is at most every prime of `P`, then `λ⁺` lives on
`S = ∅` (that is, `d = 1`) and `λ⁻` on `|S| ⩽ 1` (`d = 1` and the single primes). -/
theorem rosserUpper_trivial {D : ℝ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hDP : ∀ p ∈ P, D ≤ p) (hS : S ⊆ P) (h : rosserUpper D S ≠ 0) : S = ∅ := by
  by_contra hne
  obtain ⟨q, hq⟩ := nonempty_iff_ne_empty.mpr hne
  have hlt := (rosserAdm_prod_lt S 1 1 (rosserAdm_one_of_rosserLam_ne_zero h)).1 rfl ⟨q, hq⟩
  have hpos : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hP p (hS hp)).pos
  have hle : q ≤ ∏ p ∈ S, p := Nat.le_of_dvd hpos (dvd_prod_of_mem _ hq)
  have : (q : ℝ) ≤ ((1 * ∏ p ∈ S, p : ℕ) : ℝ) := by rw [one_mul]; exact_mod_cast hle
  linarith [hDP q (hS hq)]

theorem rosserLower_trivial {D : ℝ} {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hDP : ∀ p ∈ P, D ≤ p) (hS : S ⊆ P) (h : rosserLower D S ≠ 0) : S.card ≤ 1 := by
  by_contra hc
  rw [not_le] at hc
  have hlt := (rosserAdm_prod_lt S 0 1 (rosserAdm_one_of_rosserLam_ne_zero h)).2 rfl hc
  obtain ⟨q, hq⟩ := card_pos.mp (by omega : 0 < S.card)
  have hpos : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hP p (hS hp)).pos
  have hle : q ≤ ∏ p ∈ S, p := Nat.le_of_dvd hpos (dvd_prod_of_mem _ hq)
  have : (q : ℝ) ≤ ((1 * ∏ p ∈ S, p : ℕ) : ℝ) := by rw [one_mul]; exact_mod_cast hle
  linarith [hDP q (hS hq)]

/-! ### The view as a function of `d` -/

/-- On subsets of a set of primes, the weight of `d = ∏ S` is the weight of `S`. -/
theorem rosserWeight_prod (D : ℝ) (k : ℕ) {P S : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hS : S ⊆ P) : rosserWeight D k P (∏ p ∈ S, p) = rosserLam D k S := by
  unfold rosserWeight
  have : P.powerset.filter (fun T => ∏ p ∈ T, p = ∏ p ∈ S, p) = {S} := by
    ext T
    simp only [mem_filter, mem_powerset, mem_singleton]
    constructor
    · rintro ⟨hT, heq⟩
      rw [← Nat.primeFactors_prod fun p hp => hP p (hT hp), heq,
        Nat.primeFactors_prod fun p hp => hP p (hS hp)]
    · rintro rfl; exact ⟨hS, rfl⟩
  rw [this, sum_singleton]

/-! ### The sandwich (blueprint A4) -/

theorem prod_dvd_iff_of_prime {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    (∏ p ∈ S, p) ∣ n ↔ ∀ p ∈ S, p ∣ n :=
  ⟨fun h _ hp => dvd_trans (dvd_prod_of_mem _ hp) h,
    fun h => Finset.prod_primes_dvd n (fun p hp => (hS p hp).prime) h⟩

theorem below_sup_succ (P : Finset ℕ) : below P (P.sup id + 1) = P := by
  ext q
  simp only [FundamentalLemma.below, mem_filter, and_iff_left_iff_imp]
  intro hq
  exact Nat.lt_succ_of_le (le_sup (f := id) hq)

/-- The divisibility indicator `h_n(q) = 1_{q ∣ n}`. -/
noncomputable def dvdInd (n : ℕ) (q : ℕ) : ℝ := if q ∣ n then 1 else 0

theorem sum_rosserLam_dvd_eq_W (D : ℝ) (k : ℕ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    ∑ S ∈ P.powerset.filter (fun S => (∏ p ∈ S, p) ∣ n), rosserLam D k S =
      rosserW P D (dvdInd n) (P.sup id + 1) k 1 := by
  unfold rosserW
  rw [below_sup_succ, sum_filter, sum_filter]
  refine sum_congr rfl fun S hS => ?_
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => hP p (mem_powerset.mp hS hp)
  have hprod : ∏ q ∈ S, dvdInd n q = if ∀ q ∈ S, q ∣ n then 1 else 0 := by
    unfold dvdInd; exact prod_boole
  rw [hprod]
  have hiff := prod_dvd_iff_of_prime hSp n
  unfold rosserLam
  by_cases hd : (∏ p ∈ S, p) ∣ n
  · rw [ite_eq_left hd, ite_eq_left (hiff.mp hd)]
    split_ifs <;> simp
  · rw [ite_eq_right hd, ite_eq_right (fun h => hd (hiff.mpr h))]
    split_ifs <;> simp

theorem E_dvdInd (P : Finset ℕ) (n : ℕ) :
    E P (dvdInd n) (P.sup id + 1) = if ∀ p ∈ P, ¬ p ∣ n then 1 else 0 := by
  unfold FundamentalLemma.E
  rw [below_sup_succ]
  have : ∀ q, 1 - dvdInd n q = if ¬ q ∣ n then 1 else 0 := by
    intro q; unfold dvdInd; split_ifs <;> simp
  simp_rw [this]
  exact prod_boole

theorem dvdInd_mem (n : ℕ) {P : Finset ℕ} : ∀ q ∈ P, 0 ≤ dvdInd n q ∧ dvdInd n q ≤ 1 := by
  intro q _; unfold dvdInd; split_ifs <;> norm_num

/-- **The lower sandwich** (Kumchev–Tolev (4.12)): for every `n`,
`Σ_{S ⊆ P, ∏ S ∣ n} λ⁻(S) ⩽ 1_{no p ∈ P divides n}`. Any level `D`. -/
theorem rosserLower_sandwich (D : ℝ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    ∑ S ∈ P.powerset.filter (fun S => (∏ p ∈ S, p) ∣ n), rosserLower D S ≤
      if ∀ p ∈ P, ¬ p ∣ n then 1 else 0 := by
  unfold rosserLower
  rw [sum_rosserLam_dvd_eq_W D 0 hP n, ← E_dvdInd P n]
  exact ((rosserW_sign (dvdInd n) (dvdInd_mem n) (P.sup id + 1) 0 1).2.1 rfl)

/-- **The upper sandwich** (Kumchev–Tolev (4.12)): for every `n`,
`1_{no p ∈ P divides n} ⩽ Σ_{S ⊆ P, ∏ S ∣ n} λ⁺(S)`. Any level `D`. -/
theorem rosserUpper_sandwich (D : ℝ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    (if ∀ p ∈ P, ¬ p ∣ n then 1 else 0) ≤
      ∑ S ∈ P.powerset.filter (fun S => (∏ p ∈ S, p) ∣ n), rosserUpper D S := by
  unfold rosserUpper
  rw [sum_rosserLam_dvd_eq_W D 1 hP n, ← E_dvdInd P n]
  exact ((rosserW_sign (dvdInd n) (dvdInd_mem n) (P.sup id + 1) 1 1).2.2 rfl)

/-! ### The reduction to `G±` (blueprint A6) -/

open LinearSieve (siftedSum divSum sieveRemainder)

/-- The weighted main term `G = Σ_{S ⊆ P} λ(S) ∏_{p∈S} δ(p)`. -/
noncomputable def rosserG (D : ℝ) (k : ℕ) (δ : ℕ → ℝ) (P : Finset ℕ) : ℝ :=
  ∑ S ∈ P.powerset, rosserLam D k S * ∏ p ∈ S, δ p

/-- The remainder sum over the subsets of `P` with product below the level. -/
noncomputable def rosserRem (a : ℕ → ℝ) (N : ℕ) (X : ℝ) (δ : ℕ → ℝ) (P : Finset ℕ)
    (D : ℝ) : ℝ :=
  ∑ S ∈ P.powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) < D),
    |sieveRemainder a N X δ S|

/-- The remainder sum is part of the registered Axiom 3 sum (`LinearSieve.LinearSieveHyp`,
subsets with product `⩽ y^u`) whenever the level is at most `y^u`. -/
theorem rosserRem_le_axiom3 (a : ℕ → ℝ) (N : ℕ) (X : ℝ) (δ : ℕ → ℝ) (P : Finset ℕ)
    {D E : ℝ} (hDE : D ≤ E) :
    rosserRem a N X δ P D ≤
      ∑ S ∈ P.powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ E),
        |sieveRemainder a N X δ S| := by
  unfold rosserRem
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => abs_nonneg _
  intro S hS
  rw [mem_filter] at hS ⊢
  exact ⟨hS.1, hS.2.le.trans hDE⟩

theorem siftedSum_eq_sum_mul (a : ℕ → ℝ) (N : ℕ) (P : Finset ℕ) :
    siftedSum a N P = ∑ n ∈ Icc 1 N, a n * (if ∀ p ∈ P, ¬ p ∣ n then 1 else 0) := by
  unfold siftedSum
  rw [sum_filter]
  refine sum_congr rfl fun n _ => ?_
  split_ifs <;> ring

/-- Swapping the sums: `Σ_n a(n) Σ_{∏S ∣ n} λ(S) = Σ_S λ(S) A_{∏S}`. -/
theorem sum_mul_sum_rosser (a : ℕ → ℝ) (N : ℕ) (P : Finset ℕ) (lam : Finset ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, a n * ∑ S ∈ P.powerset.filter (fun S => (∏ p ∈ S, p) ∣ n), lam S =
      ∑ S ∈ P.powerset, lam S * divSum a N (∏ p ∈ S, p) := by
  unfold divSum
  simp_rw [sum_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => sum_congr rfl fun n _ => ?_
  split_ifs <;> ring

theorem sum_lam_divSum (a : ℕ → ℝ) (N : ℕ) (X : ℝ) (δ : ℕ → ℝ) (P : Finset ℕ)
    (D : ℝ) (k : ℕ) :
    ∑ S ∈ P.powerset, rosserLam D k S * divSum a N (∏ p ∈ S, p) =
      X * rosserG D k δ P + ∑ S ∈ P.powerset, rosserLam D k S * sieveRemainder a N X δ S := by
  unfold rosserG sieveRemainder
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  ring

/-- The weighted remainder is at most the remainder sum, given the support. -/
theorem abs_sum_lam_rem_le (a : ℕ → ℝ) (N : ℕ) (X : ℝ) (δ : ℕ → ℝ) (P : Finset ℕ)
    (D : ℝ) (k : ℕ)
    (hsupp : ∀ S ∈ P.powerset, rosserLam D k S ≠ 0 → ((∏ p ∈ S, p : ℕ) : ℝ) < D) :
    |∑ S ∈ P.powerset, rosserLam D k S * sieveRemainder a N X δ S| ≤ rosserRem a N X δ P D := by
  unfold rosserRem
  rw [sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun S hS => ?_)
  rw [abs_mul]
  by_cases h0 : rosserLam D k S = 0
  · rw [h0, abs_zero, zero_mul]
    split_ifs <;> simp
  · rw [ite_eq_left (hsupp S hS h0)]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_rosserLam_le D k S)

/-- **The upper reduction** (Kumchev–Tolev (4.14)): for `a ⩾ 0` on `[1, N]`, any `X` and
`δ`, and a level `D > 1`, `S(a, P) ⩽ X·G⁺ + Σ_{S ⊆ P, ∏ S < D} |r_S|`. -/
theorem siftedSum_le_rosser (a : ℕ → ℝ) (N : ℕ) (X : ℝ) (δ : ℕ → ℝ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (ha : ∀ n ∈ Icc 1 N, 0 ≤ a n) {D : ℝ} (hD : 1 < D) :
    siftedSum a N P ≤ X * rosserG D 1 δ P + rosserRem a N X δ P D := by
  have h1 : siftedSum a N P ≤ ∑ n ∈ Icc 1 N,
      a n * ∑ S ∈ P.powerset.filter (fun S => (∏ p ∈ S, p) ∣ n), rosserLam D 1 S := by
    rw [siftedSum_eq_sum_mul]
    exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (rosserUpper_sandwich D hP n) (ha n hn)
  rw [sum_mul_sum_rosser, sum_lam_divSum a N X δ P D 1] at h1
  have h2 := abs_sum_lam_rem_le a N X δ P D 1 fun S _ h => rosserUpper_support hD h
  linarith [le_abs_self (∑ S ∈ P.powerset, rosserLam D 1 S * sieveRemainder a N X δ S)]

/-- **The lower reduction** (Kumchev–Tolev (4.14)): for `a ⩾ 0` on `[1, N]`, any `X` and
`δ`, a level `D > 1` above every prime of `P`, `S(a, P) ⩾ X·G⁻ − Σ_{S ⊆ P, ∏ S < D} |r_S|`. -/
theorem siftedSum_ge_rosser (a : ℕ → ℝ) (N : ℕ) (X : ℝ) (δ : ℕ → ℝ) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (ha : ∀ n ∈ Icc 1 N, 0 ≤ a n) {D : ℝ} (hD : 1 < D)
    (hPD : ∀ p ∈ P, (p : ℝ) < D) :
    X * rosserG D 0 δ P - rosserRem a N X δ P D ≤ siftedSum a N P := by
  have h1 : ∑ n ∈ Icc 1 N,
      a n * ∑ S ∈ P.powerset.filter (fun S => (∏ p ∈ S, p) ∣ n), rosserLam D 0 S ≤
        siftedSum a N P := by
    rw [siftedSum_eq_sum_mul]
    exact sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (rosserLower_sandwich D hP n) (ha n hn)
  rw [sum_mul_sum_rosser, sum_lam_divSum a N X δ P D 0] at h1
  have h2 := abs_sum_lam_rem_le a N X δ P D 0 fun S hS h =>
    rosserLower_support hD hPD (mem_powerset.mp hS) h
  linarith [neg_abs_le (∑ S ∈ P.powerset, rosserLam D 0 S * sieveRemainder a N X δ S)]

/-- In the trivial case (level at most every prime of `P`), `G⁺ = 1`. -/
theorem rosserG_upper_trivial {D : ℝ} (δ : ℕ → ℝ) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hDP : ∀ p ∈ P, D ≤ p) : rosserG D 1 δ P = 1 := by
  unfold rosserG
  rw [sum_eq_single (∅ : Finset ℕ)]
  · simp [rosserLam, rosserAdm_empty]
  · intro S hS hne
    have : rosserUpper D S = 0 := by
      by_contra h
      exact hne (rosserUpper_trivial hP hDP (mem_powerset.mp hS) h)
    unfold rosserUpper at this
    rw [this, zero_mul]
  · intro h; exact absurd (empty_mem_powerset P) h

end RosserWeights

end PsiQ2
