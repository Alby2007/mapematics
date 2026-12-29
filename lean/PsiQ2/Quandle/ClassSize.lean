import PsiQ2.Quandle.Theorem
import Mathlib.GroupTheory.Perm.Centralizer

/-! The class-size claim `ClassSizeClaim`, proved. -/

open Equiv Finset Nat

namespace PsiQ2.Quandle

lemma part_bound (m : Multiset ℕ) (h : ∀ a ∈ m, 2 ≤ a) :
    m.prod * (∏ n ∈ m.toFinset, (m.count n)!) * (m.sum - m.card)! ≤ (m.sum)! ∧ 2 * m.card ≤ m.sum := by
  induction m using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    have ha : 2 ≤ a := h a (Multiset.mem_cons_self _ _)
    obtain ⟨ih1, ih2⟩ := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    have hF : (∏ n ∈ (a ::ₘ t).toFinset, ((a ::ₘ t).count n)!)
        = (t.count a + 1) * ∏ n ∈ t.toFinset, (t.count n)! := by
      have e1 : ∏ n ∈ t.toFinset, (t.count n)! = ∏ n ∈ insert a t.toFinset, (t.count n)! := by
        refine prod_subset (subset_insert _ _) fun x _ hx => ?_
        rw [Multiset.count_eq_zero.2 (fun hm => hx (Multiset.mem_toFinset.2 hm)), factorial_zero]
      rw [e1, Multiset.toFinset_cons, ← mul_prod_erase _ _ (mem_insert_self a _),
        ← mul_prod_erase (insert a t.toFinset) _ (mem_insert_self a _), ← mul_assoc,
        Multiset.count_cons_self, factorial_succ]
      congr 1
      exact prod_congr rfl fun x hx => by rw [Multiset.count_cons_of_ne (mem_erase.1 hx).1]
    have hc : t.count a * a ≤ t.sum := by
      obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1
        (Multiset.le_count_iff_replicate_le.1 (le_refl (t.count a)))
      conv_rhs => rw [hu]
      rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul]
      exact Nat.le_add_right _ _
    rw [Multiset.prod_cons, Multiset.sum_cons, Multiset.card_cons, hF]
    refine ⟨?_, by omega⟩
    set S := t.sum with hS
    set q := t.card with hq
    set F := ∏ n ∈ t.toFinset, (t.count n)!
    have hqS : q ≤ S := by omega
    have h1 : t.prod * F ≤ S.descFactorial q := by
      refine Nat.le_of_mul_le_mul_right (c := (S - q)!) ?_ (factorial_pos _)
      rw [mul_comm (S.descFactorial q), factorial_mul_descFactorial hqS]
      exact ih1
    have h2 : (t.count a + 1) * a ≤ a + S := by rw [add_mul, one_mul]; omega
    have h3 : S.descFactorial q ≤ (a + S - 1).descFactorial q := descFactorial_le q (by omega)
    have e : a + S - (q + 1) = a + S - 1 - q := by omega
    have e2 : a + S = (a + S - 1) + 1 := by omega
    calc a * t.prod * ((t.count a + 1) * F) * (a + S - (q + 1))!
        = ((t.count a + 1) * a) * (t.prod * F) * (a + S - 1 - q)! := by rw [e]; ring
      _ ≤ (a + S) * (a + S - 1).descFactorial q * (a + S - 1 - q)! :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul h2 (h1.trans h3))
      _ = (a + S) * (a + S - 1)! := by
          rw [mul_assoc, mul_comm ((a + S - 1).descFactorial q),
            factorial_mul_descFactorial (by omega : q ≤ a + S - 1)]
      _ = (a + S)! := by
          conv_rhs => rw [e2, factorial_succ]
          rw [← e2]

/-- `j! (l-j)!` does not increase from `j = 4` to the middle -/
lemma down (l j : ℕ) (hj : 4 ≤ j) (hl : 2 * j ≤ l) : j ! * (l - j)! ≤ 4 ! * (l - 4)! := by
  induction j, hj using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    refine le_trans ?_ (ih (by omega))
    have e : l - j = (l - (j + 1)) + 1 := by omega
    rw [e, factorial_succ (l - (j+1)), factorial_succ j]
    calc (j + 1) * j ! * (l - (j + 1))! = (j + 1) * (j ! * (l - (j + 1))!) := by ring
      _ ≤ (l - (j + 1) + 1) * (j ! * (l - (j + 1))!) := Nat.mul_le_mul_right _ (by omega)
      _ = j ! * ((l - (j + 1) + 1) * (l - (j + 1))!) := by ring

lemma big_fact (h : ℕ) (hh : 12 ≤ h) : 2 * ((2*h+3) * (2*h+2) * (2*h+1)) ≤ 3 * h ! := by
  induction h, hh using Nat.le_induction with
  | base => decide
  | succ h hh ih =>
    rw [factorial_succ]
    have step : 2 * ((2*(h+1)+3) * (2*(h+1)+2) * (2*(h+1)+1))
        ≤ (h+1) * (2 * ((2*h+3) * (2*h+2) * (2*h+1))) := by
      have : (2*(h+1)+3) * (2*(h+1)+2) * (2*(h+1)+1) ≤ (h+1) * ((2*h+3) * (2*h+2) * (2*h+1)) := by
        have a1 : 2*(h+1)+3 ≤ 2 * (2*h+3) := by omega
        have a2 : 2*(h+1)+2 ≤ 2 * (2*h+2) := by omega
        have a3 : 2*(h+1)+1 ≤ 2 * (2*h+1) := by omega
        calc _ ≤ (2 * (2*h+3)) * (2 * (2*h+2)) * (2 * (2*h+1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
          _ = 8 * ((2*h+3) * (2*h+2) * (2*h+1)) := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
      calc _ ≤ 2 * ((h+1) * ((2*h+3) * (2*h+2) * (2*h+1))) := Nat.mul_le_mul_left _ this
        _ = _ := by ring
    calc _ ≤ (h+1) * (2 * ((2*h+3) * (2*h+2) * (2*h+1))) := step
      _ ≤ (h+1) * (3 * h !) := Nat.mul_le_mul_left _ ih
      _ = 3 * ((h+1) * h !) := by ring

lemma fact3 (l : ℕ) (hl : 3 ≤ l) : l ! = l * (l-1) * (l-2) * (l-3)! := by
  obtain ⟨d, rfl⟩ : ∃ d, l = d + 3 := ⟨l - 3, by omega⟩
  have e1 : d + 3 - 1 = d + 2 := by omega
  have e2 : d + 3 - 2 = d + 1 := by omega
  have e3 : d + 3 - 3 = d := by omega
  rw [e1, e2, e3, factorial_succ, factorial_succ, factorial_succ]
  ring

lemma arith (l k : ℕ) (hl : 26 ≤ l) (hk : 4 ≤ k) (hkl : k ≤ l) :
    2 * ((l - k)! * k !) ≤ 3 * (l - 3)! * ((k+1)/2)! := by
  by_cases hmid : k + 4 ≤ l
  · have h1 : (l - k)! * k ! ≤ 4 ! * (l - 4)! := by
      rcases Nat.lt_or_ge l (2*k) with h | h
      · have := down l (l - k) (by omega) (by omega)
        rwa [show l - (l - k) = k by omega] at this
      · rw [mul_comm]; exact down l k hk h
    have h2 : 2 ≤ ((k+1)/2)! :=
      le_trans (by decide : 2 ≤ 2 !) (factorial_le (by omega))
    have e : l - 3 = (l - 4) + 1 := by omega
    calc 2 * ((l - k)! * k !) ≤ 2 * (4 ! * (l - 4)!) := Nat.mul_le_mul_left _ h1
      _ = 48 * (l - 4)! := by rw [show (4 : ℕ)! = 24 from rfl]; ring
      _ ≤ (6 * (l - 3)) * (l - 4)! := Nat.mul_le_mul_right _ (by omega)
      _ = 3 * (l - 3)! * 2 := by rw [e, factorial_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ h2
  · have h1 : (l - k)! * k ! ≤ l ! := by
      have := Nat.le_of_dvd (factorial_pos l) (factorial_mul_factorial_dvd_factorial hkl)
      rwa [mul_comm] at this
    set h := (k+1)/2 with hh
    have h12 : 12 ≤ h := by omega
    have h3 : l * (l-1) * (l-2) ≤ (2*h+3) * (2*h+2) * (2*h+1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    calc 2 * ((l - k)! * k !) ≤ 2 * l ! := Nat.mul_le_mul_left _ h1
      _ = (2 * (l * (l-1) * (l-2))) * (l-3)! := by rw [fact3 l (by omega)]; ring
      _ ≤ (3 * h !) * (l-3)! :=
          Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left _ h3).trans (big_fact h h12))
      _ = _ := by ring

/-- centraliser bounds in `S_l` -/
lemma cent_bound {l : ℕ} (hl : 26 ≤ l) (g : Perm (Fin l)) (h1 : g ≠ 1) (h2 : ¬ g.IsSwap) :
    (g.support.card = 3 ∧ Nat.card (Subgroup.centralizer ({g} : Set (Perm (Fin l)))) ≤ 3 * (l-3)!) ∨
    2 * Nat.card (Subgroup.centralizer ({g} : Set (Perm (Fin l)))) ≤ 3 * (l-3)! := by
  have h2p : ∀ a ∈ g.cycleType, 2 ≤ a := fun a ha => Perm.two_le_of_mem_cycleType ha
  obtain ⟨pb, pc⟩ := part_bound g.cycleType h2p
  rw [Perm.sum_cycleType] at pb pc
  set k := g.support.card with hk
  set q := g.cycleType.card
  have hkl : k ≤ l := by simpa using card_le_univ g.support
  have hC : Nat.card (Subgroup.centralizer ({g} : Set (Perm (Fin l)))) * (k - q)! ≤ (l-k)! * k ! := by
    rw [Perm.nat_card_centralizer, Perm.sum_cycleType, Fintype.card_fin, ← hk]
    calc (l - k)! * g.cycleType.prod * (∏ n ∈ g.cycleType.toFinset, (g.cycleType.count n)!) * (k - q)!
        = (l - k)! * (g.cycleType.prod * (∏ n ∈ g.cycleType.toFinset, (g.cycleType.count n)!)
            * (k - q)!) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ pb
  have hk0 : k ≠ 0 := fun h => h1 (Perm.support_eq_empty_iff.1 (card_eq_zero.1 h))
  have hk1 : k ≠ 1 := Perm.card_support_ne_one g
  have hk2 : k ≠ 2 := fun h => h2 (Perm.card_support_eq_two.1 h)
  rcases eq_or_ne k 3 with h3 | h3
  · left
    refine ⟨h3, ?_⟩
    have hq : q = 1 := by
      have : q ≠ 0 := by
        intro h
        exact h1 (Perm.cycleType_eq_zero.1 (Multiset.card_eq_zero.1 h))
      omega
    rw [h3, hq] at hC
    change _ * 2 ≤ (l - 3)! * 6 at hC
    omega
  · right
    have hk4 : 4 ≤ k := by omega
    have hhalf : ((k+1)/2)! ≤ (k - q)! := factorial_le (by omega)
    refine Nat.le_of_mul_le_mul_right (c := ((k+1)/2)!) ?_ (factorial_pos _)
    calc 2 * Nat.card (Subgroup.centralizer ({g} : Set (Perm (Fin l)))) * ((k+1)/2)!
        = 2 * (Nat.card (Subgroup.centralizer ({g} : Set (Perm (Fin l)))) * ((k+1)/2)!) := by ring
      _ ≤ 2 * ((l-k)! * k !) :=
          Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ hhalf).trans hC)
      _ ≤ _ := arith l k hl hk4 hkl

lemma card_cent_congr {G K : Type} [Group G] [Group K] (e₀ : G ≃* K) (z : G) :
    Nat.card (Subgroup.centralizer ({z} : Set G))
      = Nat.card (Subgroup.centralizer ({e₀ z} : Set K)) := by
  refine Nat.card_congr (e₀.toEquiv.subtypeEquiv fun x => ?_)
  rw [Subgroup.mem_centralizer_singleton_iff, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    change e₀ x * e₀ z = e₀ z * e₀ x
    rw [← map_mul, ← map_mul, h]
  · intro h
    apply e₀.injective
    rw [map_mul, map_mul]; exact h

theorem h4c : ClassSizeClaim := by
  intro l hl G _ _ _ hG z hz hsw
  have hf := fact3 l (by omega)
  have hD := card_D_mul z
  have finish : ∀ c N : ℕ, 0 < c → (D z).card * c = N → l * (l-1) * (l-2) * c ≤ 3 * N →
      l * (l-1) * (l-2) ≤ 3 * (D z).card := by
    intro c N hc e h
    refine Nat.le_of_mul_le_mul_right (c := c) ?_ hc
    rw [← e] at h
    calc _ ≤ 3 * ((D z).card * c) := h
      _ = _ := by ring
  refine finish _ _ Nat.card_pos hD ?_
  rcases hG with ⟨⟨e₀⟩⟩ | ⟨⟨e₀⟩⟩
  · have hg : e₀ z ≠ 1 := fun h => hz (e₀.injective (by rw [h, map_one]))
    rw [card_cent_congr e₀ z, Nat.card_congr e₀.toEquiv, Nat.card_perm, Nat.card_eq_fintype_card (α := Fin l),
      Fintype.card_fin, hf]
    have : Nat.card (Subgroup.centralizer ({e₀ z} : Set (Perm (Fin l)))) ≤ 3 * (l-3)! := by
      rcases cent_bound hl (e₀ z) hg (hsw e₀) with ⟨_, h⟩ | h <;> omega
    calc _ ≤ l * (l-1) * (l-2) * (3 * (l-3)!) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  · set y := e₀ z with hy
    set g : Perm (Fin l) := y.1 with hg
    have hg1 : g ≠ 1 := fun h => hz (e₀.injective (by rw [map_one, ← hy]; exact Subtype.ext h))
    have hsign : Perm.sign g = 1 := Perm.mem_alternatingGroup.1 y.2
    have hns : ¬ g.IsSwap := fun h => by
      rw [h.sign_eq] at hsign; exact absurd hsign (by decide)
    have hmem : ∀ x : Subgroup.centralizer ({y} : Set (alternatingGroup (Fin l))),
        x.1.1 * g = g * x.1.1 := fun x =>
      congrArg Subtype.val (Subgroup.mem_centralizer_singleton_iff.1 x.2)
    have hinj : Function.Injective (fun x : Subgroup.centralizer ({y} : Set (alternatingGroup (Fin l))) =>
        (⟨x.1.1, Subgroup.mem_centralizer_singleton_iff.2 (hmem x)⟩ :
          Subgroup.centralizer ({g} : Set (Perm (Fin l))))) := fun a b h =>
      Subtype.ext (Subtype.ext (Subtype.mk.inj h))
    have key : 2 * Nat.card (Subgroup.centralizer ({y} : Set (alternatingGroup (Fin l))))
        ≤ 3 * (l-3)! := by
      rcases cent_bound hl g hg1 hns with ⟨h3, hb⟩ | hb
      swap
      · exact (Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ hinj)).trans hb
      -- a 3-cycle commutes with a transposition of two fixed points
      obtain ⟨a, ha, b, hb', hab⟩ : ∃ a ∈ g.supportᶜ, ∃ b ∈ g.supportᶜ, a ≠ b := by
        apply one_lt_card.1
        rw [card_compl, Fintype.card_fin, h3]; omega
      have fa : g a = a := by simpa using ha
      have fb : g b = b := by simpa using hb'
      have comm : swap a b * g = g * swap a b := by
        have : g * swap a b * g⁻¹ = swap a b := by rw [← swap_apply_apply, fa, fb]
        conv_lhs => rw [← this]
        group
      have hτ : swap a b ∈ Subgroup.centralizer ({g} : Set (Perm (Fin l))) :=
        Subgroup.mem_centralizer_singleton_iff.2 comm
      let f : Subgroup.centralizer ({y} : Set (alternatingGroup (Fin l))) ⊕
          Subgroup.centralizer ({y} : Set (alternatingGroup (Fin l))) →
          Subgroup.centralizer ({g} : Set (Perm (Fin l))) :=
        Sum.elim (fun x => ⟨x.1.1, Subgroup.mem_centralizer_singleton_iff.2 (hmem x)⟩)
          (fun x => ⟨x.1.1 * swap a b,
            mul_mem (Subgroup.mem_centralizer_singleton_iff.2 (hmem x)) hτ⟩)
      have sgn : ∀ x : Subgroup.centralizer ({y} : Set (alternatingGroup (Fin l))),
          Perm.sign x.1.1 = 1 := fun x => Perm.mem_alternatingGroup.1 x.1.2
      have sgn' : ∀ x : Subgroup.centralizer ({y} : Set (alternatingGroup (Fin l))),
          Perm.sign (x.1.1 * swap a b) = -1 := fun x => by
        rw [map_mul, sgn, Perm.sign_swap hab, one_mul]
      have hf' : Function.Injective f := by
        rintro (u | u) (v | v) h <;> have h' := Subtype.mk.inj h
        · exact congrArg Sum.inl (Subtype.ext (Subtype.ext h'))
        · have := congrArg Perm.sign h'
          rw [sgn, sgn'] at this; exact absurd this (by decide)
        · have := congrArg Perm.sign h'
          rw [sgn', sgn] at this; exact absurd this (by decide)
        · exact congrArg Sum.inr (Subtype.ext (Subtype.ext (mul_right_cancel h')))
      have := Nat.card_le_card_of_injective f hf'
      rw [Nat.card_sum] at this
      omega
    have hA : 2 * Nat.card (alternatingGroup (Fin l)) = l ! := by
      have : Nontrivial (Fin l) := Fin.nontrivial_iff_two_le.2 (by omega)
      rw [two_mul_nat_card_alternatingGroup, Nat.card_perm, Nat.card_eq_fintype_card (α := Fin l),
        Fintype.card_fin]
    rw [card_cent_congr e₀ z, ← hy, Nat.card_congr e₀.toEquiv]
    refine Nat.le_of_mul_le_mul_left (c := 2) ?_ (by omega)
    calc 2 * (l * (l-1) * (l-2) * Nat.card (Subgroup.centralizer ({y} : Set (alternatingGroup (Fin l)))))
        = l * (l-1) * (l-2) * (2 * Nat.card (Subgroup.centralizer ({y} : Set (alternatingGroup (Fin l))))) := by ring
      _ ≤ l * (l-1) * (l-2) * (3 * (l-3)!) := Nat.mul_le_mul_left _ key
      _ = 3 * l ! := by rw [hf]; ring
      _ = 2 * (3 * Nat.card (alternatingGroup (Fin l))) := by rw [← hA]; ring

/-- The bound with its equality cases, with the class-size claim discharged. **Conditional**
on `LiebeckSaxlHypothesis`, `WhistonHypothesis`, `PrimitiveCheckHypothesis` and
`SymAltCheckHypothesis`. -/
theorem connected_quandle_bound (h2 : LiebeckSaxlHypothesis) (h3 : WhistonHypothesis) (h4a : PrimitiveCheckHypothesis) (h4b : SymAltCheckHypothesis)
    (Q : Type) [Fintype Q] [DecidableEq Q] (X : Qdl Q) (hc : X.Connected)
    (hQ : 1 < Fintype.card Q) (a : Q) :
    8 * Fintype.card Q ≤ (X.s a + 2) * (X.s a + 4) ∧
    (8 * Fintype.card Q = (X.s a + 2) * (X.s a + 4) ↔
      (∃ m, 3 ≤ m ∧ Iso X (swapQdl (Fin m))) ∨ Iso X cyc4) :=
  quandle_theorem h2 h3 h4a h4b h4c Q X hc hQ a

end PsiQ2.Quandle

