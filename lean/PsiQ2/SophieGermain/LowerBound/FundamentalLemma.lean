import PsiQ2.SophieGermain.LowerBound.MertensTwoSided

/-!
# The fundamental lemma of sieve theory, lower bound, dimension one (Brief 72)

GSM 203 Theorem 19.1 (pp. 195–199) and Theorem 18.11(b) (p. 190), formalised at
`κ = 1`, `J = 0`, for the lower-bound sieve only. Unconditional.

The weights are the book's truncated Möbius function: `λ⁻(d) = μ(d)` on the
`d = p₁ ⋯ p_m` (`p₁ > ⋯ > p_m`, all in the sifting set `P`) whose primes at even
positions satisfy `p_{2j} ⩽ T_j`, and `0` otherwise. Here the subsets `S ⊆ P` stand
for the squarefree `d = ∏ S`, and the position of `q ∈ S` is counted from the top.

* `W P thr h t k` is the weighted sum `Σ_{S ⊆ P ∩ [0, t), admissible at offset k}
  (−1)^{|S|} ∏_{q∈S} h(q)`, and `E P h t = ∏_{q ∈ P ∩ [0, t)} (1 − h(q))`.
* `W_succ` is the exact recursion (the book's (19.3)/(19.4)), and `sieve_sign` the
  parity inequality behind both halves of the book's (19.2): with `h = 1_{q ∣ n}`
  it is the sieve inequality `Σ λ⁻(d) 1_{d ∣ n} ⩽ 1_{(n, P) = 1}`.
* `chain_bound` writes the defect `E − W` as at most a sum over the first failure
  `j` of `V(T_j) e_{2j}(P ∩ (T_j, ∞))`, the book's (19.8)–(19.10).
* `support_log_le` is the support bound (the book's (19.6)–(19.7)).
-/

namespace PsiQ2.FundamentalLemma

open Finset

attribute [local instance] Classical.propDecidable

/-! ### The truncated Möbius weights -/

section Combinatorics

variable (P : Finset ℕ) (thr : ℕ → ℝ)

/-- The position of `q` in `S`, counted from the largest element (which has
position `1`). -/
def pos (S : Finset ℕ) (q : ℕ) : ℕ := (S.filter fun r => q ≤ r).card

/-- The truncation rule: a prime at an odd position is always allowed; at an even
position `2j` it must satisfy `q ⩽ T_j`. -/
def Allowed (m q : ℕ) : Prop := m % 2 = 1 ∨ (q : ℝ) ≤ thr (m / 2)

/-- `S` is admissible at offset `k`: every element obeys the truncation rule at
position `k + pos S q`. Offset `0` is the book's support of `λ⁻`. -/
def Adm (k : ℕ) (S : Finset ℕ) : Prop := ∀ q ∈ S, Allowed thr (k + pos S q) q

/-- The sifting primes below `t`. -/
def below (t : ℕ) : Finset ℕ := P.filter fun q => q < t

/-- The truncated weighted sum. -/
noncomputable def W (h : ℕ → ℝ) (t k : ℕ) : ℝ :=
  ∑ S ∈ (below P t).powerset.filter (Adm thr k), (-1 : ℝ) ^ S.card * ∏ q ∈ S, h q

/-- The untruncated product. -/
noncomputable def E (h : ℕ → ℝ) (t : ℕ) : ℝ := ∏ q ∈ below P t, (1 - h q)

variable {P thr}

theorem pos_insert_self {S : Finset ℕ} {p : ℕ} (hS : ∀ r ∈ S, r < p) :
    pos (insert p S) p = 1 := by
  unfold pos
  rw [filter_insert, ite_eq_left le_rfl]
  have : S.filter (fun r => p ≤ r) = ∅ :=
    filter_eq_empty_iff.mpr fun r hr => not_le.mpr (hS r hr)
  rw [this]; rfl

theorem pos_insert_of_mem {S : Finset ℕ} {p q : ℕ} (hS : ∀ r ∈ S, r < p) (hq : q ∈ S) :
    pos (insert p S) q = pos S q + 1 := by
  unfold pos
  rw [filter_insert, ite_eq_left (hS q hq).le, card_insert_of_notMem]
  intro h
  exact lt_irrefl p (hS p (mem_filter.mp h).1)

/-- Admissibility of `insert p S` with `p` above `S`: `p` sits at position one. -/
theorem adm_insert {S : Finset ℕ} {p k : ℕ} (hS : ∀ r ∈ S, r < p) :
    Adm thr k (insert p S) ↔ Allowed thr (k + 1) p ∧ Adm thr (k + 1) S := by
  constructor
  · intro h
    refine ⟨?_, fun q hq => ?_⟩
    · have := h p (mem_insert_self p S)
      rwa [pos_insert_self hS] at this
    · have := h q (mem_insert_of_mem hq)
      rwa [pos_insert_of_mem hS hq, show k + (pos S q + 1) = k + 1 + pos S q by ring] at this
  · rintro ⟨h1, h2⟩ q hq
    rcases mem_insert.mp hq with rfl | hq
    · rw [pos_insert_self hS]; exact h1
    · rw [pos_insert_of_mem hS hq, show k + (pos S q + 1) = k + 1 + pos S q by ring]
      exact h2 q hq

theorem lt_of_mem_below {t q : ℕ} (hq : q ∈ below P t) : q < t := (mem_filter.mp hq).2

theorem notMem_below (t : ℕ) : t ∉ below P t := fun h => lt_irrefl t (lt_of_mem_below h)

theorem below_succ_of_mem {t : ℕ} (ht : t ∈ P) : below P (t + 1) = insert t (below P t) := by
  ext q
  simp only [below, mem_filter, mem_insert]
  constructor
  · rintro ⟨hq, hlt⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
    · exact Or.inr ⟨hq, h⟩
    · exact Or.inl h
  · rintro (rfl | ⟨hq, h⟩)
    · exact ⟨ht, lt_add_one _⟩
    · exact ⟨hq, by omega⟩

theorem below_succ_of_notMem {t : ℕ} (ht : t ∉ P) : below P (t + 1) = below P t := by
  ext q
  simp only [below, mem_filter]
  constructor
  · rintro ⟨hq, hlt⟩
    refine ⟨hq, ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | rfl
    · exact h
    · exact absurd hq ht
  · rintro ⟨hq, h⟩; exact ⟨hq, by omega⟩

theorem below_zero : below P 0 = ∅ := by
  ext q; simp [below]

theorem W_zero (h : ℕ → ℝ) (k : ℕ) : W P thr h 0 k = 1 := by
  unfold W
  rw [below_zero, powerset_empty]
  have : ({∅} : Finset (Finset ℕ)).filter (Adm thr k) = {∅} := by
    rw [filter_singleton, ite_eq_left]
    intro q hq; exact absurd hq (notMem_empty q)
  rw [this, sum_singleton]; simp

theorem E_zero (h : ℕ → ℝ) : E P h 0 = 1 := by
  unfold E; rw [below_zero, prod_empty]

/-- **The recursion.** Adding the prime `t` peels off the sets with largest element
`t`: `W(t + 1, k) = W(t, k) − 1_{t ∈ P, allowed} h(t) W(t, k + 1)`. -/
theorem W_succ (h : ℕ → ℝ) (t k : ℕ) :
    W P thr h (t + 1) k = W P thr h t k -
      (if t ∈ P ∧ Allowed thr (k + 1) t then h t * W P thr h t (k + 1) else 0) := by
  by_cases ht : t ∈ P
  · unfold W
    rw [below_succ_of_mem ht, sum_filter, sum_powerset_insert (notMem_below t), ← sum_filter]
    have key : ∑ S ∈ (below P t).powerset,
        (if Adm thr k (insert t S) then (-1 : ℝ) ^ (insert t S).card * ∏ q ∈ insert t S, h q
          else 0) =
        -(if t ∈ P ∧ Allowed thr (k + 1) t then
          h t * ∑ S ∈ (below P t).powerset.filter (Adm thr (k + 1)),
            (-1 : ℝ) ^ S.card * ∏ q ∈ S, h q else 0) := by
      have hlt : ∀ S ∈ (below P t).powerset, ∀ r ∈ S, r < t := fun S hS r hr =>
        lt_of_mem_below (mem_powerset.mp hS hr)
      have hnot : ∀ S ∈ (below P t).powerset, t ∉ S := fun S hS htS =>
        notMem_below t (mem_powerset.mp hS htS)
      by_cases ha : Allowed thr (k + 1) t
      · rw [ite_eq_left ⟨ht, ha⟩, sum_filter, mul_sum, ← sum_neg_distrib]
        refine sum_congr rfl fun S hS => ?_
        rw [adm_insert (hlt S hS), card_insert_of_notMem (hnot S hS),
          prod_insert (hnot S hS)]
        by_cases hA : Adm thr (k + 1) S
        · rw [ite_eq_left ⟨ha, hA⟩, ite_eq_left hA]; ring
        · rw [ite_eq_right (fun h' => hA h'.2), ite_eq_right hA]; ring
      · rw [ite_eq_right (fun h' => ha h'.2), neg_zero]
        refine sum_eq_zero fun S hS => ?_
        rw [ite_eq_right]
        rw [adm_insert (hlt S hS)]
        exact fun h' => ha h'.1
    rw [key, sub_eq_add_neg]
  · unfold W
    rw [below_succ_of_notMem ht, ite_eq_right (fun h' => ht h'.1), sub_zero]

theorem E_succ (h : ℕ → ℝ) (t : ℕ) :
    E P h (t + 1) = E P h t * (if t ∈ P then 1 - h t else 1) := by
  unfold E
  by_cases ht : t ∈ P
  · rw [below_succ_of_mem ht, prod_insert (notMem_below t), ite_eq_left ht, mul_comm]
  · rw [below_succ_of_notMem ht, ite_eq_right ht, mul_one]

/-- **The sign pattern** (the book's (19.2) for both parities). For `0 ⩽ h ⩽ 1` on
`P`: `E ⩾ 0`, `W(t, k) ⩽ E(t)` at even offsets and `W(t, k) ⩾ E(t)` at odd ones.
Offset `0` with `h = 1_{q ∣ n}` is the lower-bound sieve inequality. -/
theorem sieve_sign (h : ℕ → ℝ) (hh : ∀ q ∈ P, 0 ≤ h q ∧ h q ≤ 1) :
    ∀ t k : ℕ, 0 ≤ E P h t ∧ (k % 2 = 0 → W P thr h t k ≤ E P h t) ∧
      (k % 2 = 1 → E P h t ≤ W P thr h t k) := by
  intro t
  induction t with
  | zero => intro k; simp [W_zero, E_zero]
  | succ t ih =>
    intro k
    have hE := (ih 0).1
    rw [W_succ, E_succ]
    refine ⟨?_, fun hk => ?_, fun hk => ?_⟩
    · split_ifs with ht
      · exact mul_nonneg hE (by linarith [(hh t ht).2])
      · linarith
    · have ha : Allowed thr (k + 1) t := Or.inl (by omega)
      have h1 := (ih k).2.1 hk
      have h2 := (ih (k + 1)).2.2 (by omega)
      by_cases ht : t ∈ P
      · rw [ite_eq_left ⟨ht, ha⟩, ite_eq_left ht]
        have := (hh t ht).1
        nlinarith
      · rw [ite_eq_right (fun h' => ht h'.1), ite_eq_right ht]; linarith
    · have h1 := (ih k).2.2 hk
      by_cases ht : t ∈ P
      · rw [ite_eq_left ht]
        have h0 := (hh t ht).1
        by_cases ha : Allowed thr (k + 1) t
        · rw [ite_eq_left ⟨ht, ha⟩]
          have h2 := (ih (k + 1)).2.1 (by omega)
          nlinarith
        · rw [ite_eq_right (fun h' => ha h'.2)]
          nlinarith
      · rw [ite_eq_right ht, ite_eq_right (fun h' : t ∈ P ∧ _ => ht h'.1)]; linarith

end Combinatorics

/-! ### Elementary symmetric functions -/

section Esym

/-- `e_m(Q) = Σ_{U ⊆ Q, |U| = m} ∏_{q∈U} h(q)`. -/
noncomputable def esym (h : ℕ → ℝ) (Q : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ U ∈ Q.powersetCard m, ∏ q ∈ U, h q

theorem esym_zero (h : ℕ → ℝ) (Q : Finset ℕ) : esym h Q 0 = 1 := by
  simp [esym]

theorem esym_nonneg (h : ℕ → ℝ) (Q : Finset ℕ) (hh : ∀ q ∈ Q, 0 ≤ h q) (m : ℕ) :
    0 ≤ esym h Q m :=
  sum_nonneg fun _ hU => prod_nonneg fun q hq =>
    hh q ((mem_powersetCard.mp hU).1 hq)

theorem esym_eq_zero_of_card_lt (h : ℕ → ℝ) {Q : Finset ℕ} {m : ℕ} (hm : Q.card < m) :
    esym h Q m = 0 := by
  unfold esym; rw [powersetCard_eq_empty.mpr hm, sum_empty]

theorem esym_empty_succ (h : ℕ → ℝ) (m : ℕ) : esym h ∅ (m + 1) = 0 :=
  esym_eq_zero_of_card_lt h (by rw [card_empty]; omega)

/-- Adding an element: `e_{m+1}(Q ∪ {a}) = e_{m+1}(Q) + h(a) e_m(Q)`. -/
theorem esym_insert_succ (h : ℕ → ℝ) {Q : Finset ℕ} {a : ℕ} (ha : a ∉ Q) (m : ℕ) :
    esym h (insert a Q) (m + 1) = esym h Q (m + 1) + h a * esym h Q m := by
  unfold esym
  rw [powersetCard_succ_insert ha, sum_union, sum_image, mul_sum]
  · congr 1
    refine sum_congr rfl fun U hU => ?_
    rw [prod_insert (fun haU => ha ((mem_powersetCard.mp hU).1 haU))]
  · intro U hU V hV hUV
    have hU' : a ∉ U := fun haU => ha ((mem_powersetCard.mp hU).1 haU)
    have hV' : a ∉ V := fun haV => ha ((mem_powersetCard.mp hV).1 haV)
    rw [← erase_insert hU', ← erase_insert hV', hUV]
  · rw [disjoint_left]
    intro U hU hU2
    obtain ⟨V, -, rfl⟩ := mem_image.mp hU2
    exact ha ((mem_powersetCard.mp hU).1 (mem_insert_self a V))

/-- `s^{m+1} + (m + 1) a s^m ⩽ (s + a)^{m+1}` for `s, a ⩾ 0`. -/
theorem pow_succ_add_le (s a : ℝ) (hs : 0 ≤ s) (ha : 0 ≤ a) :
    ∀ m : ℕ, s ^ (m + 1) + (m + 1) * a * s ^ m ≤ (s + a) ^ (m + 1)
  | 0 => by simp
  | m + 1 => by
    have ih := pow_succ_add_le s a hs ha m
    have h1 : 0 ≤ s ^ m := pow_nonneg hs m
    have h2 := mul_le_mul_of_nonneg_right ih (add_nonneg hs ha)
    have h3 : 0 ≤ (m + 1) * a * a * s ^ m := by positivity
    have e1 : s ^ (m + 1 + 1) = s ^ m * s * s := by ring
    have e2 : s ^ (m + 1) = s ^ m * s := by ring
    have e3 : (s + a) ^ (m + 1 + 1) = (s + a) ^ (m + 1) * (s + a) := by ring
    rw [e1, e2, e3]
    rw [e2] at h2
    push_cast
    nlinarith [h2, h3]

/-- **`m! e_m(Q) ⩽ (Σ_Q h)^m`** for `h ⩾ 0`. -/
theorem factorial_mul_esym_le (h : ℕ → ℝ) (Q : Finset ℕ) (hh : ∀ q ∈ Q, 0 ≤ h q) :
    ∀ m : ℕ, (m.factorial : ℝ) * esym h Q m ≤ (∑ q ∈ Q, h q) ^ m := by
  induction Q using Finset.induction_on with
  | empty =>
    intro m
    rcases m with _ | m
    · simp [esym_zero]
    · rw [esym_empty_succ]; simp
  | insert a Q ha ih =>
    intro m
    have hhQ : ∀ q ∈ Q, 0 ≤ h q := fun q hq => hh q (mem_insert_of_mem hq)
    have hha : 0 ≤ h a := hh a (mem_insert_self a Q)
    have ih' := ih hhQ
    rcases m with _ | m
    · simp [esym_zero]
    · rw [esym_insert_succ h ha, sum_insert ha]
      have hs : 0 ≤ ∑ q ∈ Q, h q := sum_nonneg hhQ
      have h1 := ih' (m + 1)
      have h2 := ih' m
      have hb := pow_succ_add_le (∑ q ∈ Q, h q) (h a) hs hha m
      have hfac : ((m + 1).factorial : ℝ) = (m + 1) * (m.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      rw [add_comm (h a)]
      calc ((m + 1).factorial : ℝ) * (esym h Q (m + 1) + h a * esym h Q m)
          = ((m + 1).factorial : ℝ) * esym h Q (m + 1) +
              (m + 1) * h a * ((m.factorial : ℝ) * esym h Q m) := by rw [hfac]; ring
        _ ≤ (∑ q ∈ Q, h q) ^ (m + 1) + (m + 1) * h a * (∑ q ∈ Q, h q) ^ m := by
            have : 0 ≤ ((m : ℝ) + 1) * h a := by positivity
            nlinarith [mul_le_mul_of_nonneg_left h2 this]
        _ ≤ (∑ q ∈ Q, h q + h a) ^ (m + 1) := hb

end Esym

/-! ### The chain bound -/

section Chain

variable {P : Finset ℕ} {thr : ℕ → ℝ}

/-- `V(T) = ∏_{q ∈ P, q ⩽ T} (1 − h(q))`. -/
noncomputable def Vthr (P : Finset ℕ) (h : ℕ → ℝ) (T : ℝ) : ℝ :=
  ∏ q ∈ P.filter (fun q : ℕ => (q : ℝ) ≤ T), (1 - h q)

/-- The primes of `P` below `t` and above `T`. -/
noncomputable def Qset (P : Finset ℕ) (t : ℕ) (T : ℝ) : Finset ℕ :=
  (below P t).filter fun q : ℕ => T < (q : ℝ)

theorem Vthr_nonneg (h : ℕ → ℝ) (hh : ∀ q ∈ P, 0 ≤ h q ∧ h q ≤ 1) (T : ℝ) :
    0 ≤ Vthr P h T :=
  prod_nonneg fun q hq => by linarith [(hh q (mem_filter.mp hq).1).2]

theorem E_le_Vthr (h : ℕ → ℝ) (hh : ∀ q ∈ P, 0 ≤ h q ∧ h q ≤ 1) {t : ℕ} {T : ℝ}
    (hT : T < t) : E P h t ≤ Vthr P h T := by
  unfold E Vthr
  rw [← prod_filter_mul_prod_filter_not (below P t) (fun q : ℕ => (q : ℝ) ≤ T)]
  have hset : (below P t).filter (fun q : ℕ => (q : ℝ) ≤ T) = P.filter (fun q : ℕ => (q : ℝ) ≤ T) := by
    ext q
    simp only [below, mem_filter]
    constructor
    · rintro ⟨⟨hq, -⟩, hle⟩; exact ⟨hq, hle⟩
    · rintro ⟨hq, hle⟩
      refine ⟨⟨hq, ?_⟩, hle⟩
      have : (q : ℝ) < t := lt_of_le_of_lt hle hT
      exact_mod_cast this
  rw [hset]
  have h0 : 0 ≤ ∏ q ∈ P.filter (fun q : ℕ => (q : ℝ) ≤ T), (1 - h q) :=
    prod_nonneg fun q hq => by linarith [(hh q (mem_filter.mp hq).1).2]
  have h1 : ∏ q ∈ (below P t).filter (fun q : ℕ => ¬ (q : ℝ) ≤ T), (1 - h q) ≤ 1 :=
    prod_le_one₀ (fun q hq => by
      linarith [(hh q (mem_filter.mp (mem_filter.mp hq).1).1).2])
      (fun q hq => by linarith [(hh q (mem_filter.mp (mem_filter.mp hq).1).1).1])
  nlinarith

theorem Qset_eq_empty {t : ℕ} {T : ℝ} (hT : (t : ℝ) ≤ T) : Qset P t T = ∅ := by
  unfold Qset
  rw [filter_eq_empty_iff]
  intro q hq hTq
  have : (q : ℝ) < t := by exact_mod_cast lt_of_mem_below hq
  linarith

theorem Qset_card_le (t : ℕ) (T : ℝ) : (Qset P t T).card ≤ P.card :=
  (card_filter_le _ _).trans (card_filter_le _ _)

theorem esym_Qset_succ (h : ℕ → ℝ) (t : ℕ) (T : ℝ) (m : ℕ) :
    esym h (Qset P (t + 1) T) (m + 1) = esym h (Qset P t T) (m + 1) +
      (if t ∈ P ∧ T < t then h t * esym h (Qset P t T) m else 0) := by
  by_cases ht : t ∈ P ∧ T < t
  · rw [ite_eq_left ht]
    have hQ : Qset P (t + 1) T = insert t (Qset P t T) := by
      unfold Qset
      rw [below_succ_of_mem ht.1, filter_insert, ite_eq_left ht.2]
    have hnot : t ∉ Qset P t T := by
      intro hm; unfold Qset at hm; exact notMem_below t (mem_filter.mp hm).1
    rw [hQ, esym_insert_succ h hnot]
  · rw [ite_eq_right ht, add_zero]
    have hQ : Qset P (t + 1) T = Qset P t T := by
      unfold Qset
      by_cases htP : t ∈ P
      · rw [below_succ_of_mem htP, filter_insert, ite_eq_right (fun h' => ht ⟨htP, h'⟩)]
      · rw [below_succ_of_notMem htP]
    rw [hQ]

theorem esym_Qset_eq_ite (h : ℕ → ℝ) (t : ℕ) (T : ℝ) (m : ℕ) (ht : t ∈ P) :
    h t * esym h (Qset P t T) (m + 1) =
      (if t ∈ P ∧ T < t then h t * esym h (Qset P t T) (m + 1) else 0) := by
  by_cases hT : T < t
  · rw [ite_eq_left ⟨ht, hT⟩]
  · rw [ite_eq_right (fun h' => hT h'.2), Qset_eq_empty (not_lt.mp hT), esym_empty_succ,
      mul_zero]

/-- **The chain bound** (the book's (19.8)–(19.10)). For `0 ⩽ h ⩽ 1` on `P`, with
`L₀ = |P| + 1`, at every `t` and level `i`:

* `E(t) − W(t, 2i) ⩽ Σ_{m < L₀} V(T_{i+1+m}) e_{2m+2}(P ∩ (T_{i+1+m}, t))`;
* `W(t, 2i + 1) − E(t) ⩽ Σ_{m ⩽ L₀} V(T_{i+1+m}) e_{2m+1}(P ∩ (T_{i+1+m}, t))`.

The defect is a sum over the position `2j` of the first truncation, where the
remaining factor `E` is at most `V(T_j)`. -/
theorem chain_bound (h : ℕ → ℝ) (hh : ∀ q ∈ P, 0 ≤ h q ∧ h q ≤ 1) :
    ∀ t i : ℕ,
      E P h t - W P thr h t (2 * i) ≤
        ∑ m ∈ range (P.card + 1),
          Vthr P h (thr (i + 1 + m)) * esym h (Qset P t (thr (i + 1 + m))) (2 * m + 2) ∧
      W P thr h t (2 * i + 1) - E P h t ≤
        ∑ m ∈ range (P.card + 1 + 1),
          Vthr P h (thr (i + 1 + m)) * esym h (Qset P t (thr (i + 1 + m))) (2 * m + 1) := by
  have hV := Vthr_nonneg h hh
  have hes : ∀ t T m, 0 ≤ esym h (Qset P t T) m := fun t T m =>
    esym_nonneg h _ (fun q hq => (hh q (mem_filter.mp (mem_filter.mp hq).1).1).1) m
  intro t
  induction t with
  | zero =>
    intro i
    simp only [W_zero, E_zero, sub_self]
    exact ⟨sum_nonneg fun m _ => mul_nonneg (hV _) (hes _ _ _),
      sum_nonneg fun m _ => mul_nonneg (hV _) (hes _ _ _)⟩
  | succ t ih =>
    intro i
    have hE := (sieve_sign (thr := thr) h hh t 0).1
    constructor
    · -- even offset
      have hall : Allowed thr (2 * i + 1) t := Or.inl (by omega)
      have hM := (ih i).2
      rw [W_succ, E_succ]
      simp only [esym_Qset_succ h t _ (2 * _ + 1)]
      simp only [mul_add, sum_add_distrib]
      have hN := (ih i).1
      by_cases ht : t ∈ P
      · rw [ite_eq_left (show t ∈ P ∧ Allowed thr (2 * i + 1) t from ⟨ht, hall⟩),
          ite_eq_left (show t ∈ P from ht)]
        have hht := (hh t ht).1
        -- the new terms dominate `h t · M`
        have hnew : h t * (W P thr h t (2 * i + 1) - E P h t) ≤
            ∑ m ∈ range (P.card + 1), Vthr P h (thr (i + 1 + m)) *
              (if t ∈ P ∧ thr (i + 1 + m) < t then
                h t * esym h (Qset P t (thr (i + 1 + m))) (2 * m + 1) else 0) := by
          have hlast : esym h (Qset P t (thr (i + 1 + (P.card + 1)))) (2 * (P.card + 1) + 1) = 0 :=
            esym_eq_zero_of_card_lt h (by have := Qset_card_le (P := P) t
                                            (thr (i + 1 + (P.card + 1))); omega)
          have hM' := mul_le_mul_of_nonneg_left hM hht
          rw [sum_range_succ, hlast, mul_zero, add_zero, mul_sum] at hM'
          refine hM'.trans (le_of_eq (sum_congr rfl fun m _ => ?_))
          rw [← esym_Qset_eq_ite h t _ (2 * m) ht]
          ring
        rw [show 2 * i + 1 = 2 * i + 1 from rfl] at hnew
        nlinarith
      · rw [ite_eq_right (show ¬ (t ∈ P ∧ Allowed thr (2 * i + 1) t) from fun h' => ht h'.1),
          ite_eq_right (show t ∉ P from ht)]
        have : ∀ m ∈ range (P.card + 1), 0 ≤ Vthr P h (thr (i + 1 + m)) *
            (if t ∈ P ∧ thr (i + 1 + m) < t then
              h t * esym h (Qset P t (thr (i + 1 + m))) (2 * m + 1) else 0) := by
          intro m _; rw [ite_eq_right (fun h' : t ∈ P ∧ _ => ht h'.1), mul_zero]
        have := sum_nonneg this
        linarith
    · -- odd offset
      have hM := (ih i).2
      rw [W_succ, E_succ]
      simp only [esym_Qset_succ h t _ (2 * _)]
      simp only [mul_add, sum_add_distrib]
      have hterm : ∀ m ∈ range (P.card + 1 + 1), 0 ≤ Vthr P h (thr (i + 1 + m)) *
          (if t ∈ P ∧ thr (i + 1 + m) < t then
            h t * esym h (Qset P t (thr (i + 1 + m))) (2 * m) else 0) := by
        intro m _
        split_ifs with hc
        · exact mul_nonneg (hV _) (mul_nonneg (hh t hc.1).1 (hes _ _ _))
        · rw [mul_zero]
      by_cases ht : t ∈ P
      · rw [ite_eq_left (show t ∈ P from ht)]
        have hht := (hh t ht).1
        have hsplit := sum_range_succ' (fun x => Vthr P h (thr (i + 1 + x)) *
          (if t ∈ P ∧ thr (i + 1 + x) < t then
            h t * esym h (Qset P t (thr (i + 1 + x))) (2 * x) else 0)) (P.card + 1)
        beta_reduce at hsplit
        by_cases ha : Allowed thr (2 * i + 1 + 1) t
        · rw [ite_eq_left (show t ∈ P ∧ Allowed thr (2 * i + 1 + 1) t from ⟨ht, ha⟩)]
          -- the even defect at level i + 1
          have hN := (ih (i + 1)).1
          have hidx : 2 * (i + 1) = 2 * i + 1 + 1 := by ring
          rw [hidx] at hN
          have hnew : h t * (E P h t - W P thr h t (2 * i + 1 + 1)) ≤
              ∑ m ∈ range (P.card + 1), Vthr P h (thr (i + 1 + (m + 1))) *
                (if t ∈ P ∧ thr (i + 1 + (m + 1)) < t then
                  h t * esym h (Qset P t (thr (i + 1 + (m + 1)))) (2 * (m + 1)) else 0) := by
            have hN' := mul_le_mul_of_nonneg_left hN hht
            rw [mul_sum] at hN'
            refine hN'.trans (le_of_eq (sum_congr rfl fun m _ => ?_))
            have hi : i + 1 + 1 + m = i + 1 + (m + 1) := by ring
            have hm : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
            rw [hi, hm, ← esym_Qset_eq_ite h t _ (2 * m + 1) ht]
            ring
          have h0 := hterm 0 (by simp)
          nlinarith [hsplit, hnew, h0, hM]
        · rw [ite_eq_right (show ¬ (t ∈ P ∧ Allowed thr (2 * i + 1 + 1) t) from fun h' => ha h'.2)]
          -- the first truncation happens at `t`: `T_{i+1} < t`
          have hlt : thr (i + 1) < t := by
            by_contra hc
            apply ha
            right
            have : (2 * i + 1 + 1) / 2 = i + 1 := by omega
            rw [this]; exact not_lt.mp hc
          have hEV := E_le_Vthr h hh hlt
          have h0 : Vthr P h (thr (i + 1 + 0)) *
              (if t ∈ P ∧ thr (i + 1 + 0) < t then
                h t * esym h (Qset P t (thr (i + 1 + 0))) (2 * 0) else 0) =
              Vthr P h (thr (i + 1)) * h t := by
            rw [add_zero, ite_eq_left ⟨ht, hlt⟩, mul_zero, esym_zero, mul_one]
          have hrest := sum_nonneg fun m (hm : m ∈ range (P.card + 1)) =>
            hterm (m + 1) (by simp only [mem_range] at hm ⊢; omega)
          have hEV' := mul_le_mul_of_nonneg_left hEV hht
          nlinarith [hsplit, h0, hrest, hM, hEV']
      · rw [ite_eq_right (show t ∉ P from ht),
          ite_eq_right (show ¬ (t ∈ P ∧ Allowed thr (2 * i + 1 + 1) t) from fun h' => ht h'.1)]
        have := sum_nonneg hterm
        linarith

end Chain

/-! ### The support bound -/

section Support

/-- The part of `log ∏ S` coming from primes above `w`. -/
noncomputable def Lbig (w : ℝ) (S : Finset ℕ) : ℝ :=
  ∑ q ∈ S.filter (fun q : ℕ => w < (q : ℝ)), Real.log q

/-- The support budget at offset `k`: `α^{k/2} log y` for the next (odd) position
when `k` is even, plus `2 α^{k/2+1}/(1 − α) log y` for everything after it. -/
noncomputable def Fbd (α ly : ℝ) (k : ℕ) : ℝ :=
  (if k % 2 = 0 then α ^ (k / 2) * ly else 0) + 2 * α ^ (k / 2 + 1) / (1 - α) * ly

theorem Fbd_nonneg {α ly : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hly : 0 ≤ ly) (k : ℕ) :
    0 ≤ Fbd α ly k := by
  unfold Fbd
  have h1 : 0 < 1 - α := by linarith
  have h2 : 0 ≤ 2 * α ^ (k / 2 + 1) / (1 - α) * ly := by positivity
  split_ifs
  · have : 0 ≤ α ^ (k / 2) * ly := by positivity
    linarith
  · linarith

/-- **The support invariant** (the book's (19.6)–(19.7)). Thresholds
`T_j = max(y^{α^j}, w)`: the primes above `w` in an admissible `S` at offset `k`
have total logarithm at most `Fbd α (log y) k`, provided at even offsets they are
at most `y^{α^{k/2}}`. -/
theorem Lbig_le (y w α : ℝ) (hy : 1 < y) (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ S : Finset ℕ, (∀ q ∈ S, 0 < q) → ∀ k : ℕ,
      Adm (fun j => max (y ^ (α ^ j)) w) k S →
      (k % 2 = 1 ∨ ∀ q ∈ S, w < (q : ℝ) → Real.log q ≤ α ^ (k / 2) * Real.log y) →
      Lbig w S ≤ Fbd α (Real.log y) k := by
  have hly : 0 < Real.log y := Real.log_pos hy
  have h1α : 0 < 1 - α := by linarith
  intro S
  induction S using Finset.induction_on_max with
  | empty =>
    intro _ k _ _
    unfold Lbig; rw [filter_empty, sum_empty]
    exact Fbd_nonneg hα0 hα1 hly.le k
  | insert a s hlt ih =>
    intro hpos k hadm hH
    rw [adm_insert hlt] at hadm
    obtain ⟨hA, hs⟩ := hadm
    have hpos' : ∀ q ∈ s, 0 < q := fun q hq => hpos q (mem_insert_of_mem hq)
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    have ha0 : (0 : ℝ) < a := by exact_mod_cast hpos a (mem_insert_self a s)
    by_cases haw : w < (a : ℝ)
    · have hsplit : Lbig w (insert a s) = Real.log a + Lbig w s := by
        unfold Lbig
        rw [filter_insert, ite_eq_left haw, sum_insert (fun h => has (mem_filter.mp h).1)]
      rw [hsplit]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · -- even offset: `a` is at an odd position, bounded by the hypothesis
        have hloga : Real.log a ≤ α ^ (k / 2) * Real.log y := by
          rcases hH with h | h
          · omega
          · exact h a (mem_insert_self a s) haw
        have hrest := ih hpos' (k + 1) hs (Or.inl (by omega))
        have hk1 : (k + 1) / 2 = k / 2 := by omega
        unfold Fbd at hrest ⊢
        rw [ite_eq_right (show ¬ (k + 1) % 2 = 0 by omega), hk1] at hrest
        rw [ite_eq_left hk]
        linarith
      · -- odd offset: `a` is at an even position, so `a ⩽ y^{α^{k/2+1}}`
        have hk1 : (k + 1) / 2 = k / 2 + 1 := by omega
        have hA' : (a : ℝ) ≤ y ^ (α ^ (k / 2 + 1)) := by
          rcases hA with h | h
          · omega
          · rw [hk1] at h
            rcases le_max_iff.mp h with h' | h'
            · exact h'
            · linarith
        have hloga : Real.log a ≤ α ^ (k / 2 + 1) * Real.log y := by
          have := Real.log_le_log ha0 hA'
          rwa [Real.log_rpow (by linarith)] at this
        have hrest := ih hpos' (k + 1) hs (Or.inr fun q hq hqw => by
          have hq0 : (0 : ℝ) < q := by exact_mod_cast hpos' q hq
          have hqa : (q : ℝ) ≤ a := by exact_mod_cast (hlt q hq).le
          rw [hk1]
          exact (Real.log_le_log hq0 hqa).trans hloga)
        unfold Fbd at hrest ⊢
        rw [ite_eq_left (show (k + 1) % 2 = 0 by omega), hk1] at hrest
        rw [ite_eq_right (show ¬ k % 2 = 0 by omega)]
        set u := α ^ (k / 2 + 1) with hu
        have hu2 : α ^ (k / 2 + 1 + 1) = u * α := by rw [hu, pow_succ]
        rw [hu2] at hrest
        have hid : u * Real.log y + (u * Real.log y + 2 * (u * α) / (1 - α) * Real.log y) =
            0 + 2 * u / (1 - α) * Real.log y := by
          field_simp; ring
        linarith
    · -- everything is at most `w`
      have h0 : Lbig w (insert a s) = 0 := by
        unfold Lbig
        rw [sum_eq_zero]
        intro q hq
        exfalso
        obtain ⟨hq, hqw⟩ := mem_filter.mp hq
        rcases mem_insert.mp hq with rfl | hq
        · exact haw hqw
        · have : (q : ℝ) < a := by exact_mod_cast hlt q hq
          exact haw (lt_trans hqw this)
      rw [h0]
      exact Fbd_nonneg hα0 hα1 hly.le k

/-- The thresholds of the formalisation: `α = 299/500` and `T_j = max(y^{α^j}, w)`. -/
noncomputable def thrFL (y w : ℝ) (j : ℕ) : ℝ := max (y ^ ((299 / 500 : ℝ) ^ j)) w

/-- The support of the lower-bound weights: the admissible subsets of `P`. -/
noncomputable def Dset (P : Finset ℕ) (y w : ℝ) : Finset (Finset ℕ) :=
  P.powerset.filter (Adm (thrFL y w) 0)

/-- **The support bound.** Every `d = ∏ S` in the support satisfies
`log d ⩽ (799/201) log y + (log 4) w`, where `799/201 = (1 + α)/(1 − α)` at
`α = 299/500`. Unconditional. -/
theorem Dset_log_le (P : Finset ℕ) (y w : ℝ) (hy : 1 < y) (hw : 0 ≤ w)
    (hP : ∀ q ∈ P, q.Prime ∧ (q : ℝ) ≤ y) (S : Finset ℕ) (hS : S ∈ Dset P y w) :
    S ⊆ P ∧ Real.log (∏ q ∈ S, (q : ℝ)) ≤ 799 / 201 * Real.log y + Real.log 4 * w := by
  obtain ⟨hSP, hadm⟩ := mem_filter.mp hS
  have hSP := mem_powerset.mp hSP
  refine ⟨hSP, ?_⟩
  have hprime : ∀ q ∈ S, q.Prime := fun q hq => (hP q (hSP hq)).1
  rw [Real.log_prod (fun q hq => by
    have := (hprime q hq).pos; positivity)]
  rw [← sum_filter_add_sum_filter_not S (fun q : ℕ => w < (q : ℝ))]
  have hbig := Lbig_le y w (299 / 500) hy (by norm_num) (by norm_num) S
    (fun q hq => (hprime q hq).pos) 0 hadm (Or.inr fun q hq _ => by
      have hq0 : (0 : ℝ) < q := by exact_mod_cast (hprime q hq).pos
      rw [show (0 : ℕ) / 2 = 0 from rfl, pow_zero, one_mul]
      exact Real.log_le_log hq0 (hP q (hSP hq)).2)
  have hF : Fbd (299 / 500) (Real.log y) 0 = 799 / 201 * Real.log y := by
    unfold Fbd; norm_num; ring
  rw [hF] at hbig
  have hsmall : ∑ q ∈ S.filter (fun q : ℕ => ¬ w < (q : ℝ)), Real.log q ≤ Real.log 4 * w := by
    refine le_trans ?_ (Chebyshev.theta_le_log4_mul_x hw)
    unfold Chebyshev.theta
    refine sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro q hq
      obtain ⟨hq, hqw⟩ := mem_filter.mp hq
      simp only [mem_filter, mem_Ioc]
      exact ⟨⟨(hprime q hq).pos, Nat.le_floor (not_lt.mp hqw)⟩, hprime q hq⟩
    · intro q hq _
      exact Real.log_nonneg (by exact_mod_cast (mem_filter.mp hq).2.one_lt.le)
  unfold Lbig at hbig
  linarith

end Support

/-! ### The numerics -/

section Numerics

/-- The `j`-th term of the series: `α^{−j} (b j)^{2j}/(2j)!` with `α = 299/500` and
`b = 1029/2000 ⩾ log(1/α) + 10^{−4}`. -/
noncomputable def tfun (j : ℕ) : ℝ :=
  (500 / 299 : ℝ) ^ j * ((1029 / 2000) * (j : ℝ)) ^ (2 * j) / ((2 * j).factorial : ℝ)

theorem tfun_nonneg (j : ℕ) : 0 ≤ tfun j := by unfold tfun; positivity

/-- `log(500/299) ⩽ 0.5144`, from a degree-six Taylor lower bound for `exp`. -/
theorem log_inv_alpha_le : Real.log (500 / 299) ≤ 5144 / 10000 := by
  have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 5144 / 10000 by norm_num) 7
  have hnum : (500 / 299 : ℝ) ≤ ∑ i ∈ range 7, (5144 / 10000 : ℝ) ^ i / (i.factorial : ℝ) := by
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]
    norm_num
  have := Real.log_le_log (by norm_num) (hnum.trans h)
  rwa [Real.log_exp] at this

/-- The finite part: `Σ_{j ⩽ 19} t_j ⩽ 0.6936` (exact rational arithmetic). -/
theorem tfun_partial : ∑ m ∈ range 19, tfun (m + 1) ≤ 6936 / 10000 := by
  simp only [tfun, sum_range_succ, sum_range_zero, Nat.factorial]
  norm_num

/-- The Stirling-type tail bound `t_j ⩽ (409/500)^j`, from `n^n/n! ⩽ e^n`. -/
theorem tfun_le_geom (j : ℕ) : tfun j ≤ (409 / 500 : ℝ) ^ j := by
  have hst := Real.pow_div_factorial_le_exp (((2 * j : ℕ) : ℝ)) (Nat.cast_nonneg _) (2 * j)
  have hexp : Real.exp (((2 * j : ℕ) : ℝ)) = (Real.exp 1 ^ 2) ^ j := by
    rw [← pow_mul, ← Real.exp_nat_mul, mul_one]
  rw [hexp] at hst
  have hf : (0 : ℝ) < ((2 * j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hrw : tfun j = ((500 / 299 : ℝ) * (1029 / 2000) ^ 2 / 4) ^ j *
      ((((2 * j : ℕ) : ℝ)) ^ (2 * j) / ((2 * j).factorial : ℝ)) := by
    unfold tfun
    have h4 : (4 : ℝ) ^ j = 2 ^ (2 * j) := by rw [pow_mul]; norm_num
    rw [div_pow (500 / 299 * (1029 / 2000) ^ 2 : ℝ), h4]
    push_cast
    rw [mul_pow (2 : ℝ), mul_pow (1029 / 2000 : ℝ), mul_pow (500 / 299 : ℝ), ← pow_mul]
    field_simp
  rw [hrw]
  have hb0 : (0 : ℝ) ≤ (500 / 299 : ℝ) * (1029 / 2000) ^ 2 / 4 := by norm_num
  calc ((500 / 299 : ℝ) * (1029 / 2000) ^ 2 / 4) ^ j *
        ((((2 * j : ℕ) : ℝ)) ^ (2 * j) / ((2 * j).factorial : ℝ))
      ≤ ((500 / 299 : ℝ) * (1029 / 2000) ^ 2 / 4) ^ j * (Real.exp 1 ^ 2) ^ j :=
        mul_le_mul_of_nonneg_left hst (pow_nonneg hb0 j)
    _ = ((500 / 299 : ℝ) * (1029 / 2000) ^ 2 / 4 * Real.exp 1 ^ 2) ^ j := by rw [mul_pow]
    _ ≤ (409 / 500 : ℝ) ^ j := by
        refine pow_le_pow_left₀ (by positivity) ?_ j
        have he := Real.exp_one_lt_d9
        have he0 := Real.exp_pos 1
        have : Real.exp 1 ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 := pow_le_pow_left₀ he0.le he.le 2
        nlinarith

/-- **The series bound**: `Σ_{1 ⩽ j ⩽ n} t_j ⩽ 0.7925` for every `n`. -/
theorem tfun_sum_le (n : ℕ) : ∑ m ∈ range n, tfun (m + 1) ≤ 7925 / 10000 := by
  rcases le_or_gt n 19 with hn | hn
  · calc ∑ m ∈ range n, tfun (m + 1) ≤ ∑ m ∈ range 19, tfun (m + 1) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hn)
            (fun m _ _ => tfun_nonneg _)
      _ ≤ 6936 / 10000 := tfun_partial
      _ ≤ 7925 / 10000 := by norm_num
  · rw [← sum_range_add_sum_Ico _ hn.le]
    have htail : ∑ m ∈ Ico 19 n, tfun (m + 1) ≤ 989 / 10000 := by
      calc ∑ m ∈ Ico 19 n, tfun (m + 1) ≤ ∑ m ∈ Ico 19 n, (409 / 500 : ℝ) ^ (m + 1) :=
            sum_le_sum fun m _ => tfun_le_geom (m + 1)
        _ = (409 / 500 : ℝ) * ∑ m ∈ Ico 19 n, (409 / 500 : ℝ) ^ m := by
            rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
        _ ≤ (409 / 500 : ℝ) * ((409 / 500 : ℝ) ^ 19 / (1 - 409 / 500)) :=
            mul_le_mul_of_nonneg_left
              (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)) (by norm_num)
        _ ≤ 989 / 10000 := by norm_num
    have := tfun_partial
    linarith

end Numerics

/-! ### The analytic estimate and the fundamental lemma -/

section Main

variable (P : Finset ℕ) (g : ℕ → ℝ) (y w C : ℝ)

/-- The hypotheses of the fundamental lemma, at `κ = 1`: a set of primes at most
`y`, a density `0 ⩽ g < 1` on it, and GSM 203's Axiom 2 (dimension condition,
p. 187) with constant `C`, at the top level `y₂ = y`. -/
structure SieveSetup : Prop where
  prime_le : ∀ q ∈ P, q.Prime ∧ (q : ℝ) ≤ y
  density : ∀ q ∈ P, 0 ≤ g q ∧ g q < 1
  dimension : ∀ y₁ : ℝ, 3 / 2 ≤ y₁ → y₁ ≤ y →
    ∏ q ∈ P.filter (fun q : ℕ => y₁ < (q : ℝ)), (1 - g q)⁻¹ ≤
      (1 + C / Real.log y₁) * (Real.log y / Real.log y₁)
  two_le_w : 2 ≤ w
  w_le_y : w ≤ y
  C_nonneg : 0 ≤ C
  C_small : C / Real.log w ≤ 1 / 10000

variable {P g y w C}

/-- One term of the chain bound, against `V = ∏_P (1 − g)`. -/
theorem term_bound (hS : SieveSetup P g y w C) (j : ℕ) (hj : 1 ≤ j) :
    Vthr P g (thrFL y w j) * esym g (P.filter fun q : ℕ => thrFL y w j < (q : ℝ)) (2 * j) ≤
      (∏ q ∈ P, (1 - g q)) * (10001 / 10000) * tfun j := by
  set T := thrFL y w j with hTdef
  set α : ℝ := 299 / 500 with hα
  have hw2 := hS.two_le_w
  have hy2 : 2 ≤ y := hw2.trans hS.w_le_y
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hαj0 : 0 < α ^ j := by positivity
  have hαj1 : α ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hTw : w ≤ T := le_max_right _ _
  have hTp : y ^ (α ^ j) ≤ T := le_max_left _ _
  have hTy : T ≤ y := by
    refine max_le ?_ hS.w_le_y
    calc y ^ (α ^ j) ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hαj1
      _ = y := Real.rpow_one y
  have hlw : 0 < Real.log w := Real.log_pos (by linarith)
  have hlwT : Real.log w ≤ Real.log T := Real.log_le_log (by linarith) hTw
  have hlT : 0 < Real.log T := lt_of_lt_of_le hlw hlwT
  have hlTge : α ^ j * Real.log y ≤ Real.log T := by
    have := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hTp
    rwa [Real.log_rpow (by linarith)] at this
  -- the dimension condition at `T`
  set Q := P.filter fun q : ℕ => T < (q : ℝ) with hQ
  have hgQ : ∀ q ∈ Q, 0 ≤ g q ∧ g q < 1 := fun q hq => hS.density q (mem_filter.mp hq).1
  have hfac : ∀ q ∈ Q, 0 < 1 - g q := fun q hq => by linarith [(hgQ q hq).2]
  have hPi := hS.dimension T (by linarith) hTy
  have hc1 : 1 + C / Real.log T ≤ 10001 / 10000 := by
    have : C / Real.log T ≤ C / Real.log w := div_le_div_of_nonneg_left hS.C_nonneg hlw hlwT
    linarith [hS.C_small]
  have hc2 : Real.log y / Real.log T ≤ (500 / 299 : ℝ) ^ j := by
    calc Real.log y / Real.log T ≤ Real.log y / (α ^ j * Real.log y) :=
          div_le_div_of_nonneg_left hly.le (by positivity) hlTge
      _ = (α ^ j)⁻¹ := by field_simp
      _ = (500 / 299 : ℝ) ^ j := by rw [hα, ← inv_pow]; norm_num
  set B : ℝ := 10001 / 10000 * (500 / 299 : ℝ) ^ j with hB
  have hPiB : ∏ q ∈ Q, (1 - g q)⁻¹ ≤ B := by
    refine hPi.trans ?_
    have h0 : 0 ≤ Real.log y / Real.log T := by positivity
    calc (1 + C / Real.log T) * (Real.log y / Real.log T)
        ≤ 10001 / 10000 * (Real.log y / Real.log T) := mul_le_mul_of_nonneg_right hc1 h0
      _ ≤ B := mul_le_mul_of_nonneg_left hc2 (by norm_num)
  -- `V(T) = V · Π`
  have hRpos : 0 < ∏ q ∈ Q, (1 - g q) := prod_pos hfac
  have hsplit : (∏ q ∈ P, (1 - g q)) = Vthr P g T * ∏ q ∈ Q, (1 - g q) := by
    unfold Vthr
    rw [← prod_filter_mul_prod_filter_not P (fun q : ℕ => (q : ℝ) ≤ T)]
    congr 1
    refine prod_congr ?_ (fun _ _ => rfl)
    ext q; simp only [mem_filter, hQ, not_le]
  have hVT : Vthr P g T = (∏ q ∈ P, (1 - g q)) * ∏ q ∈ Q, (1 - g q)⁻¹ := by
    rw [hsplit, prod_inv_distrib, mul_assoc, mul_inv_cancel₀ hRpos.ne', mul_one]
  have hV0 : 0 ≤ ∏ q ∈ P, (1 - g q) :=
    prod_nonneg fun q hq => by linarith [(hS.density q hq).2]
  have hVTle : Vthr P g T ≤ (∏ q ∈ P, (1 - g q)) * B := by
    rw [hVT]; exact mul_le_mul_of_nonneg_left hPiB hV0
  -- the sum of `g` over `Q`
  have hsum : ∑ q ∈ Q, g q ≤ (1029 / 2000) * (j : ℝ) := by
    have h1 : ∑ q ∈ Q, g q ≤ ∑ q ∈ Q, Real.log ((1 - g q)⁻¹) := by
      refine sum_le_sum fun q hq => ?_
      rw [Real.log_inv]
      have := Real.log_le_sub_one_of_pos (hfac q hq)
      linarith
    have h2 : ∑ q ∈ Q, Real.log ((1 - g q)⁻¹) = Real.log (∏ q ∈ Q, (1 - g q)⁻¹) :=
      (Real.log_prod (fun q hq => (inv_pos.mpr (hfac q hq)).ne')).symm
    have h3 : Real.log (∏ q ∈ Q, (1 - g q)⁻¹) ≤ Real.log B :=
      Real.log_le_log (prod_pos fun q hq => inv_pos.mpr (hfac q hq)) hPiB
    have h4 : Real.log B = Real.log (10001 / 10000) + j * Real.log (500 / 299) := by
      rw [hB, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    have h5 : Real.log (10001 / 10000 : ℝ) ≤ 1 / 10000 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10001 / 10000 by norm_num)
      linarith
    have h6 := log_inv_alpha_le
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    have h7 : (j : ℝ) * Real.log (500 / 299) ≤ j * (5144 / 10000) :=
      mul_le_mul_of_nonneg_left h6 (by linarith)
    linarith
  have hsum0 : 0 ≤ ∑ q ∈ Q, g q := sum_nonneg fun q hq => (hgQ q hq).1
  -- the elementary symmetric function
  have hfac2 : (0 : ℝ) < ((2 * j).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hes := factorial_mul_esym_le g Q (fun q hq => (hgQ q hq).1) (2 * j)
  have hes' : esym g Q (2 * j) ≤ ((1029 / 2000) * (j : ℝ)) ^ (2 * j) / ((2 * j).factorial : ℝ) := by
    rw [le_div_iff₀ hfac2, mul_comm]
    exact hes.trans (pow_le_pow_left₀ hsum0 hsum (2 * j))
  have hes0 : 0 ≤ esym g Q (2 * j) := esym_nonneg g Q (fun q hq => (hgQ q hq).1) _
  have hVT0 : 0 ≤ Vthr P g T :=
    prod_nonneg fun q hq => by linarith [(hS.density q (mem_filter.mp hq).1).2]
  calc Vthr P g T * esym g Q (2 * j)
      ≤ ((∏ q ∈ P, (1 - g q)) * B) *
          (((1029 / 2000) * (j : ℝ)) ^ (2 * j) / ((2 * j).factorial : ℝ)) :=
        mul_le_mul hVTle hes' hes0 (mul_nonneg hV0 (by positivity))
    _ = (∏ q ∈ P, (1 - g q)) * (10001 / 10000) * tfun j := by
        rw [hB]; unfold tfun; ring

/-- A level above every prime of `P`. -/
def topLevel (P : Finset ℕ) : ℕ := P.sup id + 1

theorem below_topLevel (P : Finset ℕ) : below P (topLevel P) = P := by
  unfold below topLevel
  refine filter_true_of_mem fun q hq => ?_
  have : q ≤ P.sup id := le_sup (f := id) hq
  omega

/-- **The analytic estimate** (the book's (19.11)–(19.18) at `κ = 1`): the defect
of the lower-bound weights is at most `(4/5) V`. -/
theorem defect_le (hS : SieveSetup P g y w C) :
    E P g (topLevel P) - W P (thrFL y w) g (topLevel P) 0 ≤
      4 / 5 * ∏ q ∈ P, (1 - g q) := by
  have hh : ∀ q ∈ P, 0 ≤ g q ∧ g q ≤ 1 := fun q hq =>
    ⟨(hS.density q hq).1, (hS.density q hq).2.le⟩
  have hc := (chain_bound (thr := thrFL y w) g hh (topLevel P) 0).1
  rw [mul_zero] at hc
  have hV0 : 0 ≤ ∏ q ∈ P, (1 - g q) :=
    prod_nonneg fun q hq => by linarith [(hS.density q hq).2]
  have hterm : ∀ m ∈ range (P.card + 1),
      Vthr P g (thrFL y w (0 + 1 + m)) *
          esym g (Qset P (topLevel P) (thrFL y w (0 + 1 + m))) (2 * m + 2) ≤
        (∏ q ∈ P, (1 - g q)) * (10001 / 10000) * tfun (m + 1) := by
    intro m _
    have hQ : Qset P (topLevel P) (thrFL y w (0 + 1 + m)) =
        P.filter fun q : ℕ => thrFL y w (m + 1) < (q : ℝ) := by
      unfold Qset; rw [below_topLevel, show 0 + 1 + m = m + 1 by ring]
    rw [hQ, show 0 + 1 + m = m + 1 by ring, show 2 * m + 2 = 2 * (m + 1) by ring]
    exact term_bound hS (m + 1) (by omega)
  have hsum := tfun_sum_le (P.card + 1)
  calc E P g (topLevel P) - W P (thrFL y w) g (topLevel P) 0
      ≤ ∑ m ∈ range (P.card + 1), (∏ q ∈ P, (1 - g q)) * (10001 / 10000) * tfun (m + 1) :=
        hc.trans (sum_le_sum hterm)
    _ = (∏ q ∈ P, (1 - g q)) * (10001 / 10000) * ∑ m ∈ range (P.card + 1), tfun (m + 1) := by
        rw [mul_sum]
    _ ≤ (∏ q ∈ P, (1 - g q)) * (10001 / 10000) * (7925 / 10000) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ 4 / 5 * ∏ q ∈ P, (1 - g q) := by nlinarith

/-- `W` at the top level is the sum over `Dset`. -/
theorem W_topLevel (h : ℕ → ℝ) :
    W P (thrFL y w) h (topLevel P) 0 =
      ∑ S ∈ Dset P y w, (-1 : ℝ) ^ S.card * ∏ q ∈ S, h q := by
  unfold W Dset; rw [below_topLevel]

/-- **The main term**: `Σ_{d ∈ supp λ⁻} λ⁻(d) g(d) ⩾ V/5`. -/
theorem main_term_ge (hS : SieveSetup P g y w C) :
    (∏ q ∈ P, (1 - g q)) / 5 ≤ ∑ S ∈ Dset P y w, (-1 : ℝ) ^ S.card * ∏ q ∈ S, g q := by
  have h := defect_le hS
  rw [← W_topLevel]
  have hE : E P g (topLevel P) = ∏ q ∈ P, (1 - g q) := by unfold E; rw [below_topLevel]
  rw [hE] at h
  linarith

/-- **The sieve inequality**: for every `n`,
`Σ_{S ∈ Dset} (−1)^{|S|} 1_{∏S ∣ n} ⩽ 1_{(n, ∏P) = 1}`, in divisibility form. -/
theorem sieve_le_indicator (n : ℕ) :
    ∑ S ∈ Dset P y w, (-1 : ℝ) ^ S.card * (if ∀ q ∈ S, q ∣ n then 1 else 0) ≤
      if ∀ q ∈ P, ¬ q ∣ n then 1 else 0 := by
  set h : ℕ → ℝ := fun q => if q ∣ n then 1 else 0 with hh
  have hh01 : ∀ q ∈ P, 0 ≤ h q ∧ h q ≤ 1 := fun q _ => by
    simp only [hh]; split_ifs <;> norm_num
  have hs := (sieve_sign (thr := thrFL y w) h hh01 (topLevel P) 0).2.1 rfl
  rw [W_topLevel] at hs
  have hE : E P h (topLevel P) = if ∀ q ∈ P, ¬ q ∣ n then 1 else 0 := by
    unfold E; rw [below_topLevel, ← prod_boole]
    refine prod_congr rfl fun q _ => ?_
    simp only [hh]; split_ifs <;> simp_all
  have hW : ∀ S ∈ Dset P y w, (-1 : ℝ) ^ S.card * ∏ q ∈ S, h q =
      (-1 : ℝ) ^ S.card * (if ∀ q ∈ S, q ∣ n then 1 else 0) := fun S _ => by
    rw [← prod_boole]
  rw [sum_congr rfl hW, hE] at hs
  exact hs

/-- **The fundamental lemma, lower bound, `κ = 1`** (GSM 203 Theorem 19.1 and
Theorem 18.11(b), p. 190, in the form used for Corollary 18.13). For a finite family
`(n_i)_{i ∈ I}` whose counts along the support satisfy
`#{i : ∏S ∣ n_i} = X ∏_{q∈S} g(q) + R(S)`,

`#{i : (n_i, ∏P) = 1} ⩾ X V/5 − Σ_{S ∈ Dset} |R(S)|`,

where `V = ∏_P (1 − g)` and every `S ∈ Dset` has `log ∏S ⩽ (799/201) log y + w log 4`
(`Dset_log_le`). Unconditional. Weaker than the book in two ways: only the lower
bound, and with the fixed constant `1/5` at the single parameter choice
`α = 299/500` instead of the book's `1 − O(e^{−s})` uniformly in `s`. -/
theorem fundamental_lemma_lower {ι : Type*} (hS : SieveSetup P g y w C) (I : Finset ι)
    (n : ι → ℕ) (X : ℝ) (hX : 0 ≤ X) (R : Finset ℕ → ℝ)
    (hA : ∀ S ∈ Dset P y w,
      (((I.filter fun i => ∀ q ∈ S, q ∣ n i).card : ℕ) : ℝ) = X * ∏ q ∈ S, g q + R S) :
    X * (∏ q ∈ P, (1 - g q)) / 5 - ∑ S ∈ Dset P y w, |R S| ≤
      (((I.filter fun i => ∀ q ∈ P, ¬ q ∣ n i).card : ℕ) : ℝ) := by
  have hpt := fun i => sieve_le_indicator (P := P) (y := y) (w := w) (n i)
  have hsum := sum_le_sum fun i (_ : i ∈ I) => hpt i
  rw [sum_comm] at hsum
  rw [← sum_boole]
  have hlhs : ∑ S ∈ Dset P y w, ∑ i ∈ I,
      (-1 : ℝ) ^ S.card * (if ∀ q ∈ S, q ∣ n i then 1 else 0) =
      ∑ S ∈ Dset P y w, ((-1 : ℝ) ^ S.card * (X * ∏ q ∈ S, g q) + (-1 : ℝ) ^ S.card * R S) := by
    refine sum_congr rfl fun S hS' => ?_
    rw [← mul_sum, sum_boole, hA S hS', mul_add]
  rw [hlhs, sum_add_distrib] at hsum
  have hmain := main_term_ge hS
  have hX1 : X * (∏ q ∈ P, (1 - g q)) / 5 ≤
      ∑ S ∈ Dset P y w, (-1 : ℝ) ^ S.card * (X * ∏ q ∈ S, g q) := by
    have : ∑ S ∈ Dset P y w, (-1 : ℝ) ^ S.card * (X * ∏ q ∈ S, g q) =
        X * ∑ S ∈ Dset P y w, (-1 : ℝ) ^ S.card * ∏ q ∈ S, g q := by
      rw [mul_sum]; exact sum_congr rfl fun S _ => by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left hmain hX
    linarith
  have hR : -∑ S ∈ Dset P y w, |R S| ≤ ∑ S ∈ Dset P y w, (-1 : ℝ) ^ S.card * R S := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun S _ => ?_
    have habs : |(-1 : ℝ) ^ S.card * R S| = |R S| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← habs]
    exact neg_abs_le _
  linarith

end Main

end PsiQ2.FundamentalLemma
