import PsiQ2.Quandle.Structure

open Equiv Finset
open scoped commutatorElement

namespace PsiQ2.Quandle

/-! ## small quandles -/

lemma three {Q : Type} [Fintype Q] [DecidableEq Q] (X : Qdl Q) (hc : X.Connected)
    (h3 : Fintype.card Q = 3) (ψ : Q ≃ Fin 3) (a b : Q) : ψ (X.R a b) = -ψ a - ψ b := by
  have dec : ∀ i j k : Fin 3, (j = i → k = i) → (j ≠ i → k ≠ i ∧ k ≠ j) → k = -i - j := by
    decide
  apply dec
  · intro h
    rw [ψ.injective h, X.idem]
  · intro h
    have hab : b ≠ a := fun e => h (e ▸ rfl)
    have hsupp : (X.R a).support = univ.erase a := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        rw [mem_erase]
        refine ⟨fun e => ?_, mem_univ _⟩
        rw [Perm.mem_support, e] at hx
        exact hx (X.idem a)
      · rw [card_erase_of_mem (mem_univ _), card_univ, h3]
        exact two_le_s X hc (by omega) a
    have hb : X.R a b ≠ b := by
      rw [← Perm.mem_support, hsupp]
      exact mem_erase.2 ⟨hab, mem_univ _⟩
    refine ⟨fun e => hab ?_, fun e => hb (ψ.injective e)⟩
    have := ψ.injective e
    exact (X.R a).injective (this.trans (X.idem a).symm)

/-- an explicit list of transpositions indexed by `ι` gives an isomorphism onto the transposition quandle -/
lemma iso_swaps {Q ι : Type} [Fintype ι] {m : ℕ} (X : Qdl Q) (ψ : Q ≃ ι) (op : ι → ι → ι)
    (hop : ∀ a b, ψ (X.R a b) = op (ψ a) (ψ b)) (g : ι → Perm (Fin m))
    (hsw : ∀ i, (g i).IsSwap) (hg : ∀ i j, g (op i j) = g i * g j * (g i)⁻¹)
    (hinj : Function.Injective g) (hcard : Fintype.card ι = m.choose 2) :
    Iso X (swapQdl (Fin m)) := by
  classical
  let f : ι → {a : Perm (Fin m) // a.IsSwap} := fun i => ⟨g i, hsw i⟩
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => hinj (congrArg Subtype.val h), ?_⟩
    rw [hcard, Fintype.card_subtype, card_swaps, Fintype.card_fin]
  refine ⟨ψ.trans (Equiv.ofBijective f hf), fun a b => Subtype.ext ?_⟩
  change g (ψ (X.R a b)) = g (ψ a) * g (ψ b) * (g (ψ a))⁻¹
  rw [hop, hg]

lemma iso_three {Q : Type} [Fintype Q] [DecidableEq Q] (X : Qdl Q) (hc : X.Connected)
    (h3 : Fintype.card Q = 3) : Iso X (swapQdl (Fin 3)) := by
  let ψ : Q ≃ Fin 3 := Fintype.equivFinOfCardEq h3
  refine iso_swaps X ψ (fun i j => -i - j) (three X hc h3 ψ)
    (fun i => swap (i + 1) (i + 2)) (fun i => ⟨_, _, ?_, rfl⟩) (by decide) ?_ (by decide)
  · revert i; decide
  · intro i j
    have : ∀ i j : Fin 3, swap (i+1) (i+2) = swap (j+1) (j+2) → i = j := by decide
    exact this i j

/-! ## order six over the three element quandle -/

abbrev P6 := Fin 3 × Fin 2

/-- translations on `Fin 3 × Fin 2` given by the cocycle bits `c` -/
def tbl (c : P6 → Fin 2 × Fin 2) (p q : P6) : P6 :=
  if q.1 = p.1 then q else (-p.1 - q.1, q.2 + if q.1 = p.1 + 1 then (c p).1 else (c p).2)

def mk6 (a b c d e f : Fin 2 × Fin 2) (p : P6) : Fin 2 × Fin 2 :=
  ![![a, b], ![c, d], ![e, f]] p.1 p.2

def T1 := mk6 (0,0) (1,1) (0,0) (1,1) (0,0) (1,1)
def T2 := mk6 (1,1) (0,0) (1,1) (0,0) (1,1) (0,0)
def C1 := mk6 (0,1) (1,0) (0,1) (1,0) (0,1) (1,0)
def C2 := mk6 (1,0) (0,1) (1,0) (0,1) (1,0) (0,1)

/-- the cocycle is one of the four connected ones, or a function `g(i) + e` is invariant -/
def Good6 (c : P6 → Fin 2 × Fin 2) : Prop :=
  (∀ p q, tbl c p q = tbl T1 p q) ∨ (∀ p q, tbl c p q = tbl T2 p q) ∨
  (∀ p q, tbl c p q = tbl C1 p q) ∨ (∀ p q, tbl c p q = tbl C2 p q) ∨
  ∃ g ∈ [![(0 : Fin 2), 0, 0], ![0, 0, 1], ![0, 1, 0], ![0, 1, 1]],
    ∀ p q : P6, (tbl c p q).2 + g (tbl c p q).1 = q.2 + g q.1

instance (c : P6 → Fin 2 × Fin 2) : Decidable (Good6 c) := by unfold Good6; infer_instance

lemma six_table : ∀ a b c d e f : Fin 2 × Fin 2,
    (∀ p q r : P6, tbl (mk6 a b c d e f) p (tbl (mk6 a b c d e f) q r)
      = tbl (mk6 a b c d e f) (tbl (mk6 a b c d e f) p q) (tbl (mk6 a b c d e f) p r)) →
    Good6 (mk6 a b c d e f) := by
  decide +kernel

lemma mk6_self (c : P6 → Fin 2 × Fin 2) :
    mk6 (c (0,0)) (c (0,1)) (c (1,0)) (c (1,1)) (c (2,0)) (c (2,1)) = c := by
  funext p
  obtain ⟨i, e⟩ := p
  fin_cases i <;> fin_cases e <;> rfl

def cyc (a b c : Fin 4) : Perm (Fin 4) := swap 0 a * swap a b * swap b c

def swT (p : P6) : Perm (Fin 4) :=
  ![![swap 2 3, swap 0 1], ![swap 1 2, swap 0 3], ![swap 1 3, swap 0 2]] p.1 p.2
def swT' (p : P6) : Perm (Fin 4) :=
  ![![swap 2 3, swap 0 1], ![swap 1 2, swap 0 3], ![swap 0 2, swap 1 3]] p.1 p.2
def fcC (p : P6) : Perm (Fin 4) :=
  ![![cyc 1 2 3, cyc 3 2 1], ![cyc 1 3 2, cyc 2 3 1], ![cyc 3 1 2, cyc 2 1 3]] p.1 p.2
def fcC' (p : P6) : Perm (Fin 4) :=
  ![![cyc 1 2 3, cyc 3 2 1], ![cyc 1 3 2, cyc 2 3 1], ![cyc 2 1 3, cyc 3 1 2]] p.1 p.2

lemma iso_cyc {Q : Type} (X : Qdl Q) (ψ : Q ≃ P6) (op : P6 → P6 → P6)
    (hop : ∀ a b, ψ (X.R a b) = op (ψ a) (ψ b)) (g : P6 → Perm (Fin 4))
    (hm : ∀ i, (g i).support.card = 4 ∧ g i * g i ≠ 1)
    (hg : ∀ i j, g (op i j) = g i * g j * (g i)⁻¹) (hinj : Function.Injective g) :
    Iso X cyc4 := by
  let f : P6 → {p : Perm (Fin 4) // p.support.card = 4 ∧ p * p ≠ 1} := fun i => ⟨g i, hm i⟩
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun i j h => hinj (congrArg Subtype.val h), ?_⟩
    decide
  refine ⟨ψ.trans (Equiv.ofBijective f hf), fun a b => Subtype.ext ?_⟩
  change g (ψ (X.R a b)) = g (ψ a) * g (ψ b) * (g (ψ a))⁻¹
  rw [hop, hg]

lemma isSwap_of_card {p : Perm (Fin 4)} (h : p.support.card = 2) : p.IsSwap :=
  Perm.card_support_eq_two.1 h

lemma six {Q Q' : Type} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']
    (X : Qdl Q) (Y : Qdl Q') (f : Q → Q') (hf : IsHom X Y f) (hsur : Function.Surjective f)
    (hc : X.Connected) (h6 : Fintype.card Q = 6) (h3 : Fintype.card Q' = 3)
    (h4 : ∀ a, X.s a = 4) : Iso X (swapQdl (Fin 4)) ∨ Iso X cyc4 := by
  classical
  have hcY := hom_connected hf hsur hc
  let ψ : Q' ≃ Fin 3 := Fintype.equivFinOfCardEq h3
  -- the fibres all have two elements
  have hfib : ∀ i : Fin 3, Fintype.card {x : Q // ψ (f x) = i} = 2 := by
    have hall : ∀ a b : Q, (univ.filter fun x => f x = f a).card
        = (univ.filter fun x => f x = f b).card := fibre_card hf hc
    have heq : ∀ i : Fin 3, ∀ a, ψ (f a) = i →
        Fintype.card {x : Q // ψ (f x) = i} = (univ.filter fun x => f x = f a).card := by
      intro i a ha
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp only [mem_filter, mem_univ, true_and]
      rw [← ha, ψ.injective.eq_iff]
    intro i
    obtain ⟨y, hy⟩ := hsur (ψ.symm i)
    have hsum : ∑ j : Fin 3, Fintype.card {x : Q // ψ (f x) = j} = 6 := by
      rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv fun x => ψ (f x)), h6]
    have hc2 : ∀ j : Fin 3, Fintype.card {x : Q // ψ (f x) = j}
        = (univ.filter fun x => f x = f y).card := by
      intro j
      obtain ⟨w, hw⟩ := hsur (ψ.symm j)
      rw [heq j w (by rw [hw, ψ.apply_symm_apply]), hall w y]
    rw [Finset.sum_congr rfl (fun j _ => hc2 j)] at hsum
    simp at hsum
    rw [hc2 i]; omega
  let e : Q ≃ P6 := (Equiv.sigmaFiberEquiv fun x => ψ (f x)).symm.trans
    ((Equiv.sigmaCongrRight fun i => Fintype.equivFinOfCardEq (hfib i)).trans
      (Equiv.sigmaEquivProd _ _))
  have e1 : ∀ x, (e x).1 = ψ (f x) := fun _ => rfl
  have base : ∀ a b, (e (X.R a b)).1 = -(e a).1 - (e b).1 := by
    intro a b
    rw [e1, e1, e1, hf]
    exact three Y hcY h3 ψ _ _
  -- a translation fixes its whole fibre
  have fix : ∀ a b, (e b).1 = (e a).1 → X.R a b = b := by
    intro a b hab
    have hsub : (univ.filter fun x => (e x).1 ≠ (e a).1) ⊆ (X.R a).support := by
      intro x hx
      rw [mem_filter] at hx
      rw [Perm.mem_support]
      intro h
      have := base a x
      rw [h] at this
      have dec : ∀ i j : Fin 3, j = -i - j → j = i := by decide
      exact hx.2 (dec _ _ this)
    have hcount : (univ.filter fun x => (e x).1 ≠ (e a).1).card = 4 := by
      have : (univ.filter fun x => (e x).1 ≠ (e a).1).card
          = (univ.filter fun p : P6 => p.1 ≠ (e a).1).card := by
        apply card_bij (fun x _ => e x)
        · intro x hx; simpa using hx
        · intro x _ y _ h; exact e.injective h
        · intro p hp
          exact ⟨e.symm p, by simpa using hp, by simp⟩
      rw [this]
      have dec : ∀ i : Fin 3, (univ.filter fun p : P6 => p.1 ≠ i).card = 4 := by decide
      exact dec _
    have heq : (univ.filter fun x => (e x).1 ≠ (e a).1) = (X.R a).support :=
      Finset.eq_of_subset_of_card_le hsub (by
        have := h4 a
        unfold Qdl.s at this
        omega)
    by_contra h
    have : b ∈ (X.R a).support := Perm.mem_support.2 h
    rw [← heq, mem_filter] at this
    exact this.2 hab
  -- translations commute with the flip of each fibre in the second coordinate
  have twist : ∀ a b b', (e b).1 = (e b').1 → (e b).1 ≠ (e a).1 →
      (e (X.R a b')).2 - (e b').2 = (e (X.R a b)).2 - (e b).2 := by
    intro a b b' hbb hne
    by_cases h : b = b'
    · rw [h]
    have h2 : (e b).2 ≠ (e b').2 := fun h' => h (e.injective (Prod.ext hbb h'))
    have h3' : (e (X.R a b)).2 ≠ (e (X.R a b')).2 := by
      intro h'
      apply h
      apply (X.R a).injective
      apply e.injective
      refine Prod.ext ?_ h'
      rw [base, base, hbb]
    have dec : ∀ u v x y : Fin 2, u ≠ v → x ≠ y → y - v = x - u := by decide
    exact dec _ _ _ _ h2 h3'
  let c : P6 → Fin 2 × Fin 2 := fun p =>
    ((e (X.R (e.symm p) (e.symm (p.1 + 1, 0)))).2,
     (e (X.R (e.symm p) (e.symm (p.1 + 2, 0)))).2)
  have op : ∀ a b, e (X.R a b) = tbl c (e a) (e b) := by
    intro a b
    unfold tbl
    by_cases h : (e b).1 = (e a).1
    · rw [if_pos h, fix a b h]
    rw [if_neg h]
    refine Prod.ext (base a b) ?_
    change (e (X.R a b)).2 = (e b).2 + _
    have key : ∀ d : Fin 3, (e b).1 = d → d ≠ (e a).1 →
        (e (X.R a b)).2 = (e b).2 + (e (X.R a (e.symm (d, 0)))).2 := by
      intro d hd hne
      have := twist a (e.symm (d, 0)) b (by simp [hd]) (by simpa using hne)
      simp only [Equiv.apply_symm_apply, sub_zero] at this
      rw [← this]; abel
    have two : ∀ i j : Fin 3, j ≠ i → j ≠ i + 1 → j = i + 2 := by decide
    split_ifs with h1
    · have := key _ h1 (h1 ▸ h)
      simpa only [c, Equiv.symm_apply_apply] using this
    · have h2 := two _ _ h h1
      have := key _ h2 (h2 ▸ h)
      simpa only [c, Equiv.symm_apply_apply] using this
  have dist : ∀ p q r : P6, tbl c p (tbl c q r) = tbl c (tbl c p q) (tbl c p r) := by
    intro p q r
    obtain ⟨x, rfl⟩ := e.surjective p
    obtain ⟨y, rfl⟩ := e.surjective q
    obtain ⟨w, rfl⟩ := e.surjective r
    simp only [← op]
    rw [X.dist]
    simp [Perm.mul_apply]
  have hg6 : Good6 c := by
    have := six_table (c (0,0)) (c (0,1)) (c (1,0)) (c (1,1)) (c (2,0)) (c (2,1))
    rw [mk6_self] at this
    exact this dist
  have hsw : (∀ i, (swT i).IsSwap) ∧ (∀ i, (swT' i).IsSwap) :=
    ⟨fun i => isSwap_of_card (by revert i; decide), fun i => isSwap_of_card (by revert i; decide)⟩
  have via : ∀ d : P6 → Fin 2 × Fin 2, (∀ p q, tbl c p q = tbl d p q) →
      ∀ a b, e (X.R a b) = tbl d (e a) (e b) := fun d hd a b => (op a b).trans (hd _ _)
  rcases hg6 with h | h | h | h | ⟨g, _, hg⟩
  · left
    exact iso_swaps X e (tbl T1) (via _ h) swT hsw.1 (by decide +kernel)
      (by unfold Function.Injective; decide +kernel) (by decide)
  · left
    exact iso_swaps X e (tbl T2) (via _ h) swT' hsw.2 (by decide +kernel)
      (by unfold Function.Injective; decide +kernel) (by decide)
  · right
    exact iso_cyc X e (tbl C1) (via _ h) fcC (by decide +kernel) (by decide +kernel)
      (by unfold Function.Injective; decide +kernel)
  · right
    exact iso_cyc X e (tbl C2) (via _ h) fcC' (by decide +kernel) (by decide +kernel)
      (by unfold Function.Injective; decide +kernel)
  · exfalso
    let h : Q → Fin 2 := fun x => (e x).2 + g (e x).1
    have inv : ∀ γ ∈ X.Inn, ∀ x, h (γ x) = h x := by
      intro γ hγ
      unfold Qdl.Inn at hγ
      induction hγ using Subgroup.closure_induction with
      | mem γ hγ =>
        obtain ⟨a, rfl⟩ := hγ
        intro x
        simp only [h, op]
        exact hg _ _
      | one => simp
      | mul γ δ _ _ h1 h2 => intro x; rw [Perm.mul_apply, h1, h2]
      | inv γ _ h1 =>
        intro x
        have := h1 (γ⁻¹ x)
        rw [Perm.coe_inv γ, Equiv.apply_symm_apply] at this
        rw [Perm.coe_inv γ]; exact this.symm
    obtain ⟨γ, hγ, hγx⟩ := hc (e.symm (0, 0)) (e.symm (0, 1))
    have := inv γ hγ (e.symm (0, 0))
    rw [hγx] at this
    simp only [h, Equiv.apply_symm_apply] at this
    have dec : ∀ u : Fin 2, 1 + u ≠ 0 + u := by decide
    exact dec _ this

/-! ## the almost simple case with equality -/

/-- the class of `z` is, as a quandle, a transposition quandle -/
def SwapLike {G : Type} [Group G] [Fintype G] [DecidableEq G] (z : G) : Prop :=
  ∃ (m : ℕ) (e : {x // x ∈ D z} ≃ {a : Perm (Fin m) // a.IsSwap}),
    ∀ a b c : {x // x ∈ D z}, c.1 = a.1 * b.1 * a.1⁻¹ →
      (e c).1 = (e a).1 * (e b).1 * (e a).1⁻¹

def Res (n s : ℕ) (P : Prop) : Prop := Bnd n s ∧ (8 * n = (s + 2) * (s + 4) → P)

lemma res_strict {n s : ℕ} {P : Prop} (h : 8 * n < (s + 2) * (s + 4)) : Res n s P :=
  ⟨h.le, fun e => absurd e h.ne⟩

lemma swapLike_of_equiv {G : Type} [Group G] [Fintype G] [DecidableEq G] {l : ℕ}
    (φ : G ≃* Perm (Fin l)) (z : G) (hz : (φ z).IsSwap) : SwapLike z := by
  classical
  have h1 : ∀ x ∈ D z, (φ x).IsSwap := by
    intro x hx
    obtain ⟨c, rfl⟩ := isConj_iff.1 (mem_D.1 hx)
    rw [map_mul, map_mul, map_inv]
    exact isSwap_conj hz _
  have h2 : ∀ b : Perm (Fin l), b.IsSwap → φ.symm b ∈ D z := by
    intro b hb
    have hc : IsConj (φ z) b := by
      obtain ⟨x, y, hxy, h⟩ := hz
      obtain ⟨u, v, huv, rfl⟩ := hb
      rw [Perm.isConj_iff_cycleType_eq, h,
        (Perm.isCycle_swap hxy).cycleType, (Perm.isCycle_swap huv).cycleType,
        Perm.support_swap hxy, Perm.support_swap huv, card_pair hxy, card_pair huv]
    have := φ.symm.toMonoidHom.map_isConj hc
    rw [mem_D]
    simpa using this
  refine ⟨l, ⟨fun x => ⟨φ x.1, h1 _ x.2⟩, fun b => ⟨φ.symm b.1, h2 _ b.2⟩,
    fun x => by simp, fun b => by simp⟩, fun a b c h => ?_⟩
  change φ c.1 = φ a.1 * φ b.1 * (φ a.1)⁻¹
  rw [h, map_mul, map_mul, map_inv]

/-- Assumed, not proved in Lean: the GAP check `scripts/quandle/c1.g`, with its equality cases. -/
def PrimitiveCheckHypothesis : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (L : Subgroup G), AlmostSimple G L →
    ∀ M : Subgroup G, IsCoatom M → M.normalCore = ⊥ → M.index ≤ 51 →
    ∀ z : G, z ≠ 1 → Subgroup.closure (conjugatesOf z) = ⊤ → (D z).card ≤ 51 →
      Res (D z).card (mv z z).card (SwapLike z)

/-- Assumed, not proved in Lean: the GAP check `scripts/quandle/c2.g`, with its equality cases. -/
def SymAltCheckHypothesis : Prop :=
  ∀ l, 5 ≤ l → l ≤ 25 → ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G], SymOrAlt G l →
    ∀ z : G, z ≠ 1 → Subgroup.closure (conjugatesOf z) = ⊤ → (D z).card < 8 * (l - 1) ^ 2 →
      Res (D z).card (mv z z).card (SwapLike z)

lemma almost_simple_res (h2 : LiebeckSaxlHypothesis) (h3 : WhistonHypothesis) (h4a : PrimitiveCheckHypothesis) (h4b : SymAltCheckHypothesis) (h4c : ClassSizeClaim)
    {G : Type} [Group G] [Fintype G] [DecidableEq G] (L : Subgroup G) (hAS : AlmostSimple G L)
    (z : G) (hgen : Subgroup.closure (conjugatesOf z) = ⊤) (hn : 1 < (D z).card) :
    Res (D z).card (mv z z).card (SwapLike z) := by
  have hAS' := hAS
  obtain ⟨_, _, _, hcomm, hmin, hZ⟩ := hAS'
  have hz : z ≠ 1 := by
    intro h
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hn
    rw [mem_D, h, isConj_one_right] at hx hy
    exact hxy (hx.trans hy.symm)
  set C := Subgroup.centralizer ({z} : Set G) with hC
  have hCtop : C ≠ ⊤ := by
    intro h
    apply hz
    have : z ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]
      intro g
      have : g ∈ C := h ▸ Subgroup.mem_top g
      exact Subgroup.mem_centralizer_singleton_iff.1 this
    rwa [hZ, Subgroup.mem_bot] at this
  have : Finite (Subgroup G) := Finite.of_injective (fun H => (H : Set G)) SetLike.coe_injective
  obtain ⟨M, hM, hCM⟩ := (eq_top_or_exists_le_coatom C).resolve_left hCtop
  have hzM : z ∈ M := hCM (Subgroup.mem_centralizer_singleton_iff.2 rfl)
  have hcore : M.normalCore = ⊥ := by
    by_contra h
    have hLM : L ≤ M := (hmin _ inferInstance h).trans M.normalCore_le
    apply hM.1
    have hnormal : M.Normal := by
      constructor
      intro m hm g
      have hc : g * m * g⁻¹ * m⁻¹ ∈ commutator G := by
        rw [commutator_def]
        exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top m)
      have := mul_mem (hLM (hcomm hc)) hm
      rwa [inv_mul_cancel_right] at this
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    intro x hx
    obtain ⟨c, rfl⟩ := isConj_iff.1 hx
    exact hnormal.conj_mem z hzM c
  have hmM : M.index ≤ (D z).card := by
    have h5 := card_D_mul z
    have h6 : M.index * Nat.card M = Nat.card G := M.index_mul_card
    have h7 : Nat.card C ≤ Nat.card M := Subgroup.card_le_of_le hCM
    have h8 : M.index * Nat.card C ≤ (D z).card * Nat.card C := by
      rw [h5, ← h6]; exact Nat.mul_le_mul_left _ h7
    exact Nat.le_of_mul_le_mul_right h8 Nat.card_pos
  rcases h2 G L hAS M hM hcore with h | ⟨l, hl, hG⟩
  · have h3s := fibre_ineq z M hCM (h z hz)
    by_cases hs : 18 ≤ (mv z z).card
    · apply res_strict
      nlinarith
    · have hn51 : (D z).card ≤ 51 := by omega
      exact h4a G L hAS M hM hcore (hmM.trans hn51) z hz hgen hn51
  · by_cases hsw : ∃ φ : G ≃* Perm (Fin l), (φ z).IsSwap
    · obtain ⟨φ, hφ⟩ := hsw
      exact ⟨bnd_swap_class φ z hφ, fun _ => swapLike_of_equiv φ z hφ⟩
    · have hgb : GenBound G (l - 1) := by
        rcases hG with ⟨⟨φ⟩⟩ | ⟨⟨φ⟩⟩
        · exact (h3 l hl).1.congr φ
        · exact (h3 l hl).2.congr φ
      have hcov := covering z hz hgen hZ (l - 1) hgb
      by_cases hbig : 8 * (l - 1) ^ 2 ≤ (D z).card
      · apply res_strict
        have h8 : 8 * (D z).card ≤ (mv z z).card * (mv z z).card := by
          have h1 : (D z).card * (D z).card
              ≤ ((l-1) * (mv z z).card) * ((l-1) * (mv z z).card) := Nat.mul_le_mul hcov hcov
          have h2' : 8 * (l-1)^2 * (D z).card ≤ (D z).card * (D z).card :=
            Nat.mul_le_mul_right _ hbig
          have h3' : (l-1)^2 * (8 * (D z).card)
              ≤ (l-1)^2 * ((mv z z).card * (mv z z).card) := by
            calc (l-1)^2 * (8 * (D z).card) = 8 * (l-1)^2 * (D z).card := by ring
              _ ≤ _ := h2'.trans h1
              _ = _ := by ring
          exact Nat.le_of_mul_le_mul_left h3' (pow_pos (by omega) 2)
        nlinarith
      · by_cases h25 : l ≤ 25
        · exact h4b l hl h25 G hG z hz hgen (by omega)
        · exfalso
          apply hbig
          have h := h4c l (by omega) G hG z hz (fun φ hφ => hsw ⟨φ, hφ⟩)
          have key : 3 * (8 * (l - 1) ^ 2) ≤ l * (l - 1) * (l - 2) := by
            obtain ⟨d, rfl⟩ : ∃ d, l = d + 26 := ⟨l - 26, by omega⟩
            have e1 : d + 26 - 1 = d + 25 := by omega
            have e2 : d + 26 - 2 = d + 24 := by omega
            rw [e1, e2]
            nlinarith
          omega

/-! ## the theorem -/

lemma res_block {b m s s' : ℕ} (hb : 2 ≤ b) (hs' : 2 ≤ s') (hm : Bnd m s') (hs : b * s' ≤ s) :
    Res (m * b) s (b = 2 ∧ s' = 2 ∧ m = 3 ∧ s = 4) := by
  refine ⟨bnd_block hb hs' hm hs, fun heq => ?_⟩
  unfold Bnd at hm
  have h2 : (b * s' + 2) * (b * s' + 4) ≤ (s + 2) * (s + 4) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h3 := Nat.mul_le_mul_left b hm
  have h4 : (s + 2) * (s + 4) ≤ b * ((s' + 2) * (s' + 4)) := by
    calc (s + 2) * (s + 4) = b * (8 * m) := by rw [← heq]; ring
      _ ≤ _ := h3
  have h5 := h2.trans h4
  have hbs : b * (s' * s') ≤ 8 := by
    obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
    have hc : 1 ≤ c := by omega
    by_contra h
    have : c * 9 ≤ c * ((c+1) * (s' * s')) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have h4s : 4 ≤ s' * s' := Nat.mul_le_mul hs' hs'
  have hb2 : b = 2 := by
    have : b * 4 ≤ 8 := (Nat.mul_le_mul_left b h4s).trans hbs
    omega
  have hs2 : s' = 2 := by
    subst hb2
    have : s' * s' ≤ 4 := by omega
    nlinarith
  subst hb2 hs2
  have hm3 : m = 3 := by omega
  subst hm3
  refine ⟨rfl, rfl, rfl, ?_⟩
  have : (s + 2) * (s + 4) = 6 * 8 := by omega
  have : s ≤ 4 := by
    by_contra h
    have : 7 * 9 ≤ (s + 2) * (s + 4) := Nat.mul_le_mul (by omega) (by omega)
    omega
  omega

/-- The bound for a connected quandle. **Conditional** on the five named hypotheses in its
arguments; `ClassSizeClaim` is proved in `ClassSize.lean`. -/
theorem main (h2 : LiebeckSaxlHypothesis) (h3 : WhistonHypothesis) (h4a : PrimitiveCheckHypothesis) (h4b : SymAltCheckHypothesis) (h4c : ClassSizeClaim)
    (Q : Type) [Fintype Q] [DecidableEq Q] (X : Qdl Q) (hc : X.Connected)
    (hQ : 1 < Fintype.card Q) (a : Q) : Res (Fintype.card Q) (X.s a) (Good X) := by
  suffices H : ∀ (n : ℕ) (Q : Type) [Fintype Q] [DecidableEq Q] (X : Qdl Q), X.Connected →
      Fintype.card Q = n → 1 < n → ∀ a : Q, Res n (X.s a) (Good X) from
    H _ Q X hc rfl hQ a
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro Q _ _ X hc hn h1n a
    subst hn
    by_cases hsimp : IsSimpleQdl X
    · rcases simple_structure X hc h1n hsimp with haff | h | ⟨G, _, _, _, L, z, hAS, hgen, e, he⟩
      · have h2s := two_le_s X hc h1n a
        rw [haff a] at h2s ⊢
        refine ⟨bnd_affine (by omega), fun heq => ?_⟩
        have h3c : Fintype.card Q = 3 := by
          obtain ⟨k, hk⟩ : ∃ k, Fintype.card Q = k + 3 := ⟨Fintype.card Q - 3, by omega⟩
          rw [hk] at heq
          have e2 : k + 3 - 1 = k + 2 := by omega
          rw [e2] at heq
          have : k = 0 := by
            by_contra hk0
            have : 1 * (k + 3) ≤ k * (k + 3) := Nat.mul_le_mul_right _ (by omega)
            nlinarith
          omega
        exact Or.inl ⟨3, le_rfl, iso_three X hc h3c⟩
      · exact res_strict (power_case X hc h a)
      · have hzD : z ∈ D z := mem_D.2 (IsConj.refl z)
        have hcard : Fintype.card Q = (D z).card := by
          rw [Fintype.card_congr e, Fintype.card_coe]
        set a0 := e.symm ⟨z, hzD⟩ with ha0
        have ha0' : (e a0).1 = z := by rw [ha0, Equiv.apply_symm_apply]
        have hs : X.s a0 = (mv z z).card := by
          unfold Qdl.s
          apply card_bij (fun b _ => (e b).1)
          · intro b hb
            rw [Perm.mem_support] at hb
            rw [mv, mem_filter]
            refine ⟨(e b).2, fun h => hb (e.injective (Subtype.ext ?_))⟩
            rw [he, ha0', h]; group
          · intro b _ c _ h
            exact e.injective (Subtype.ext h)
          · intro y hy
            rw [mv, mem_filter] at hy
            refine ⟨e.symm ⟨y, hy.1⟩, ?_, by simp⟩
            rw [Perm.mem_support]
            intro h
            apply hy.2
            have h' := congrArg (fun q => (e q).1) h
            simp only [he, ha0', Equiv.apply_symm_apply] at h'
            calc z * y = (z * y * z⁻¹) * z := by group
              _ = y * z := by rw [h']
        rw [s_const X hc a a0, hs, hcard]
        have res := almost_simple_res h2 h3 h4a h4b h4c L hAS z hgen (hcard ▸ h1n)
        refine ⟨res.1, fun heq => ?_⟩
        obtain ⟨m, e', he'⟩ := res.2 heq
        have hm : 3 ≤ m := by
          have h1 : Fintype.card Q = m.choose 2 := by
            rw [Fintype.card_congr (e.trans e'), Fintype.card_subtype, card_swaps,
              Fintype.card_fin]
          by_contra hm
          have : m.choose 2 ≤ Nat.choose 2 2 := Nat.choose_le_choose 2 (by omega)
          simp at this
          omega
        exact Or.inl ⟨m, hm, e.trans e', fun a b => Subtype.ext (he' _ _ _ (he a b))⟩
    · unfold IsSimpleQdl at hsimp
      rw [not_not] at hsimp
      obtain ⟨Q', _, _, Y, f, hsur, hhom, hgt, hlt⟩ := hsimp
      have hc' := hom_connected hhom hsur hc
      obtain ⟨b, hb, hs⟩ := quotient_step hhom hsur hc a
      have hb2 : 2 ≤ b := by
        rcases Nat.lt_or_ge b 2 with h | h
        · interval_cases b <;> omega
        · exact h
      have hIH := ih _ hlt Q' Y hc' rfl hgt (f a)
      have res := res_block (s := X.s a) hb2 (two_le_s Y hc' hgt (f a)) hIH.1 hs
      rw [hb]
      refine ⟨res.1, fun heq => ?_⟩
      obtain ⟨rfl, _, h3c, h4⟩ := res.2 heq
      have h4all : ∀ x, X.s x = 4 := fun x => (s_const X hc x a).trans h4
      rcases six X Y f hhom hsur hc (by omega) h3c h4all with h | h
      · exact Or.inl ⟨4, by omega, h⟩
      · exact Or.inr h

/-! ## the converse: the listed quandles attain the bound -/

lemma iso_data {Q Q' : Type} [Fintype Q] [DecidableEq Q] [Fintype Q'] [DecidableEq Q']
    {X : Qdl Q} {Y : Qdl Q'} (h : Iso X Y) (a : Q) :
    ∃ b : Q', Fintype.card Q = Fintype.card Q' ∧ X.s a = Y.s b := by
  obtain ⟨e, he⟩ := h
  refine ⟨e a, Fintype.card_congr e, ?_⟩
  unfold Qdl.s
  apply card_bij (fun x _ => e x)
  · intro x hx
    rw [Perm.mem_support] at hx ⊢
    rw [← he]
    exact fun h => hx (e.injective h)
  · intro x _ y _ h; exact e.injective h
  · intro y hy
    refine ⟨e.symm y, ?_, by simp⟩
    rw [Perm.mem_support] at hy ⊢
    intro h
    apply hy
    have := congrArg e h
    rwa [he, e.apply_symm_apply] at this

lemma cyc4_sharp : Fintype.card {p : Perm (Fin 4) // p.support.card = 4 ∧ p * p ≠ 1} = 6 ∧
    ∀ a, cyc4.s a = 4 := by
  refine ⟨by decide +kernel, ?_⟩
  unfold Qdl.s cyc4
  decide +kernel

lemma good_sharp {Q : Type} [Fintype Q] [DecidableEq Q] (X : Qdl Q) (h : Good X) (a : Q) :
    8 * Fintype.card Q = (X.s a + 2) * (X.s a + 4) := by
  classical
  rcases h with ⟨m, hm, h⟩ | h
  · obtain ⟨b, hc, hs⟩ := iso_data h a
    have := (swap_sharp (α := Fin m) (by simp; omega) b).2.2.2
    rw [hc, hs]; convert this
  · obtain ⟨b, hc, hs⟩ := iso_data h a
    rw [hc, hs, cyc4_sharp.1, cyc4_sharp.2]

/-- The bound, with its equality cases. **Conditional** on `LiebeckSaxlHypothesis`,
`WhistonHypothesis`, `PrimitiveCheckHypothesis`, `SymAltCheckHypothesis` and
`ClassSizeClaim`. The last is proved in `ClassSize.lean`. -/
theorem quandle_theorem (h2 : LiebeckSaxlHypothesis) (h3 : WhistonHypothesis) (h4a : PrimitiveCheckHypothesis) (h4b : SymAltCheckHypothesis) (h4c : ClassSizeClaim)
    (Q : Type) [Fintype Q] [DecidableEq Q] (X : Qdl Q) (hc : X.Connected)
    (hQ : 1 < Fintype.card Q) (a : Q) :
    8 * Fintype.card Q ≤ (X.s a + 2) * (X.s a + 4) ∧
    (8 * Fintype.card Q = (X.s a + 2) * (X.s a + 4) ↔
      (∃ m, 3 ≤ m ∧ Iso X (swapQdl (Fin m))) ∨ Iso X cyc4) :=
  let r := main h2 h3 h4a h4b h4c Q X hc hQ a
  ⟨r.1, r.2, fun g => good_sharp X g a⟩

/-! ## group form -/

/-- Group form: a generating conjugacy class of a finite group. **Conditional** on the same
hypotheses as `quandle_theorem`. -/
theorem class_bound (h2 : LiebeckSaxlHypothesis) (h3 : WhistonHypothesis) (h4a : PrimitiveCheckHypothesis) (h4b : SymAltCheckHypothesis) (h4c : ClassSizeClaim)
    (G : Type) [Group G] [Fintype G] [DecidableEq G] (z : G)
    (hgen : Subgroup.closure (conjugatesOf z) = ⊤) (hn : 1 < (D z).card) :
    8 * (D z).card ≤ ((mv z z).card + 2) * ((mv z z).card + 4) ∧
    (8 * (D z).card = ((mv z z).card + 2) * ((mv z z).card + 4) →
      ∃ X : Qdl {x // x ∈ D z}, (∀ a b, (X.R a b).1 = a.1 * b.1 * a.1⁻¹) ∧ Good X) := by
  have mem : ∀ (a b : {x // x ∈ D z}), a.1 * b.1 * a.1⁻¹ ∈ D z := fun a b => conj_mem_D b.2 _
  have mem' : ∀ (a b : {x // x ∈ D z}), a.1⁻¹ * b.1 * a.1 ∈ D z := fun a b => by
    have := conj_mem_D b.2 a.1⁻¹
    rwa [inv_inv] at this
  let X : Qdl {x // x ∈ D z} :=
    { R := fun a =>
        { toFun := fun b => ⟨_, mem a b⟩
          invFun := fun b => ⟨_, mem' a b⟩
          left_inv := fun b => Subtype.ext (by simp only; group)
          right_inv := fun b => Subtype.ext (by simp only; group) }
      idem := fun a => Subtype.ext (by change a.1 * a.1 * a.1⁻¹ = a.1; group)
      dist := fun a b => by
        ext1 c
        apply Subtype.ext
        change (a.1 * b.1 * a.1⁻¹) * c.1 * (a.1 * b.1 * a.1⁻¹)⁻¹
          = a.1 * (b.1 * (a.1⁻¹ * c.1 * a.1) * b.1⁻¹) * a.1⁻¹
        group }
  have hR : ∀ a b, (X.R a b).1 = a.1 * b.1 * a.1⁻¹ := fun _ _ => rfl
  have hcon : X.Connected := by
    -- the orbit of a point under `Inn X` is stable under conjugation by the generators
    intro a b
    have key : ∀ g ∈ Subgroup.closure (conjugatesOf z), ∀ x : {x // x ∈ D z},
        ∃ h ∈ X.Inn, (h x).1 = g * x.1 * g⁻¹ := by
      intro g hg
      induction hg using Subgroup.closure_induction with
      | mem w hw =>
        intro x
        exact ⟨X.R ⟨w, mem_D.2 hw⟩, Subgroup.subset_closure ⟨_, rfl⟩, rfl⟩
      | one => exact fun x => ⟨1, one_mem _, by simp⟩
      | mul u v _ _ hu hv =>
        intro x
        obtain ⟨h1, m1, e1⟩ := hv x
        obtain ⟨h2, m2, e2⟩ := hu (h1 x)
        exact ⟨h2 * h1, mul_mem m2 m1, by rw [Perm.mul_apply, e2, e1]; group⟩
      | inv u _ hu =>
        intro x
        have hx : u⁻¹ * x.1 * u⁻¹⁻¹ ∈ D z := conj_mem_D x.2 _
        obtain ⟨h, m, e⟩ := hu ⟨_, hx⟩
        have : h ⟨_, hx⟩ = x := Subtype.ext (by rw [e]; group)
        refine ⟨h⁻¹, inv_mem m, ?_⟩
        have h2 : h⁻¹ x = ⟨_, hx⟩ := by
          rw [Perm.inv_eq_iff_eq, this]
        rw [h2]
    have hab : IsConj a.1 b.1 := (mem_D.1 a.2).symm.trans (mem_D.1 b.2)
    obtain ⟨c, hc⟩ := isConj_iff.1 hab
    obtain ⟨h, m, e⟩ := key c (hgen ▸ Subgroup.mem_top c) a
    exact ⟨h, m, Subtype.ext (by rw [e, hc])⟩
  have hzD : z ∈ D z := mem_D.2 (IsConj.refl z)
  have hcard : Fintype.card {x // x ∈ D z} = (D z).card := Fintype.card_coe _
  have hs : X.s ⟨z, hzD⟩ = (mv z z).card := by
    unfold Qdl.s
    apply card_bij (fun b _ => b.1)
    · intro b hb
      rw [Perm.mem_support] at hb
      rw [mv, mem_filter]
      refine ⟨b.2, fun h => hb (Subtype.ext ?_)⟩
      rw [hR, h]; group
    · intro b _ c _ h
      exact Subtype.ext h
    · intro y hy
      rw [mv, mem_filter] at hy
      refine ⟨⟨y, hy.1⟩, ?_, rfl⟩
      rw [Perm.mem_support]
      intro h
      apply hy.2
      have h' : z * y * z⁻¹ = y := congrArg Subtype.val h
      calc z * y = (z * y * z⁻¹) * z := by group
        _ = y * z := by rw [h']
  have := main h2 h3 h4a h4b h4c _ X hcon (hcard ▸ hn) ⟨z, hzD⟩
  rw [hs, hcard] at this
  exact ⟨this.1, fun h => ⟨X, hR, this.2 h⟩⟩

end PsiQ2.Quandle

