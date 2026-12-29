import PsiQ2.General.ChiefFactor
import PsiQ2.Fitting.CyclicIndex
import PsiQ2.Fitting.PermFour

/-!
# Irreducible groups of automorphisms with a large cyclic subgroup (GT Brief 20)

Let `V` be elementary abelian of order `p ^ k` and `R` an irreducible group of automorphisms of
`V` that is not nilpotent. `Fitting.card_four_of_irreducible` shows `|V| = 4` if `R` has a cyclic
subgroup of small index, in the form needed for `exists_surjective_perm_four`. Unconditional.
-/

namespace PsiQ2

namespace Fitting

open Subgroup

variable {V : Type*} [CommGroup V]

/-- The elements fixed by an automorphism. -/
def fixedBy (a : MulAut V) : Subgroup V where
  carrier := {w | a w = w}
  one_mem' := map_one a
  mul_mem' := fun {x y} hx hy => by
    change a (x * y) = x * y
    rw [map_mul, show a x = x from hx, show a y = y from hy]
  inv_mem' := fun {x} hx => by
    change a x⁻¹ = x⁻¹
    rw [map_inv, show a x = x from hx]

lemma mem_fixedBy {a : MulAut V} {v : V} : v ∈ fixedBy a ↔ a v = v := Iff.rfl

/-- A non-trivial normal subgroup of an irreducible group has no non-trivial fixed point. -/
lemma fixed_trivial {R : Subgroup (MulAut V)}
    (hirr : ∀ W : Subgroup V, (∀ a ∈ R, ∀ w ∈ W, a w ∈ W) → W = ⊥ ∨ W = ⊤)
    (T : Subgroup R) [hTn : T.Normal] (hT : T ≠ ⊥) {v : V}
    (hv : ∀ t ∈ T, (t : MulAut V) v = v) : v = 1 := by
  let W : Subgroup V := ⨅ t : T, fixedBy ((t : R) : MulAut V)
  have hmem : ∀ w, w ∈ W ↔ ∀ t ∈ T, (t : MulAut V) w = w := by
    intro w
    simp only [W, mem_iInf, mem_fixedBy, Subtype.forall]
  have hW : ∀ a ∈ R, ∀ w ∈ W, a w ∈ W := by
    intro a ha w hw
    rw [hmem] at hw ⊢
    intro t ht
    have h1 := hw _ (hTn.conj_mem t ht (⟨a, ha⟩ : R)⁻¹)
    simp only [inv_inv, Subgroup.coe_mul, Subgroup.coe_inv, MulAut.mul_apply] at h1
    have h2 := congrArg a h1
    rwa [MulAut.apply_inv_self] at h2
  rcases hirr W hW with h | h
  · have : v ∈ W := (hmem v).2 hv
    rwa [h, mem_bot] at this
  · refine absurd ((eq_bot_iff_forall _).2 fun t ht => Subtype.ext (MulEquiv.ext fun w => ?_)) hT
    exact (hmem w).1 (h ▸ mem_top w) t ht

lemma isNilpotent_of_card_prime_pow {R : Type*} [Group R] [Finite R] {p n : ℕ} (hp : p.Prime)
    (h : Nat.card R = p ^ n) : Group.IsNilpotent R := by
  have : Fact p.Prime := ⟨hp⟩
  exact (IsPGroup.of_card h).isNilpotent

lemma card_six_of_dvd {R : Type*} [Group R] [Finite R] (hn : ¬ Group.IsNilpotent R)
    (h : Nat.card R ∣ 6) : Nat.card R = 6 := by
  have h1 : Nat.card R ≤ 6 := Nat.le_of_dvd (by norm_num) h
  have h0 : 0 < Nat.card R := Nat.card_pos
  generalize hc : Nat.card R = c at *
  interval_cases c
  · exact absurd (isNilpotent_of_card_prime_pow (n := 0) Nat.prime_two (by rw [hc, pow_zero])) hn
  · exact absurd (isNilpotent_of_card_prime_pow (n := 1) Nat.prime_two (by rw [hc, pow_one])) hn
  · exact absurd (isNilpotent_of_card_prime_pow (n := 1) Nat.prime_three (by rw [hc, pow_one])) hn
  · omega
  · omega
  · rfl

/-- If `|R| = 6`, the normal subgroup of order 3 acts without fixed points. -/
lemma card_modEq_of_card_six [Finite V] {R : Subgroup (MulAut V)}
    (hirr : ∀ W : Subgroup V, (∀ a ∈ R, ∀ w ∈ W, a w ∈ W) → W = ⊥ ∨ W = ⊤)
    (h6 : Nat.card R = 6) : Nat.card V ≡ 1 [MOD 3] := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨r, hr⟩ := exists_prime_orderOf_dvd_card' (G := R) 3 (by rw [h6]; norm_num)
  have hidx : (zpowers r).index = 2 := by
    have := (zpowers r).card_mul_index
    rw [Nat.card_zpowers, hr, h6] at this
    omega
  have hn : (zpowers r).Normal := normal_of_index_eq_two hidx
  have hb : zpowers r ≠ ⊥ := by
    rw [Ne, zpowers_eq_bot]
    rintro rfl
    rw [orderOf_one] at hr; omega
  have hr' : orderOf (r : MulAut V) = 3 := by rw [Subgroup.orderOf_coe, hr]
  have h := card_modEq_card_fixed Nat.prime_three hr'
  have h1 : Nat.card {v : V // (r : MulAut V) v = v} = 1 := by
    have key : ∀ v : V, (r : MulAut V) v = v → v = 1 := fun v hv => by
      refine fixed_trivial hirr (zpowers r) hb fun t ht => ?_
      have hs : (r : MulAut V) ∈ MulAction.stabilizer (MulAut V) v := hv
      obtain ⟨i, rfl⟩ := mem_zpowers_iff.1 ht
      rw [Subgroup.coe_zpow]
      exact zpow_mem hs i
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun x y => Subtype.ext ((key x x.2).trans (key y y.2).symm)⟩, ⟨⟨1, map_one _⟩⟩⟩
  rwa [h1] at h

lemma perm_four_facts : ∃ a b t : Equiv.Perm (Fin 4),
    Equiv.Perm.sign a = 1 ∧ Equiv.Perm.sign b = 1 ∧ Equiv.Perm.sign t = 1 ∧ a ≠ 1 ∧
    a * a = 1 ∧ b * b = 1 ∧ a * b = b * a ∧ t * a * t⁻¹ = b ∧ t * b * t⁻¹ = a * b ∧
    ∀ s : Equiv.Perm (Fin 4), (s⁻¹ * a * s = a ∨ s⁻¹ * a * s = b ∨ s⁻¹ * a * s = a * b) ∧
      (s⁻¹ * b * s = a ∨ s⁻¹ * b * s = b ∨ s⁻¹ * b * s = a * b) :=
  ⟨Equiv.swap 0 1 * Equiv.swap 2 3, Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 1 2 * Equiv.swap 2 3, by decide +kernel⟩

/-- Three commuting involutions with product 1 that are conjugate and have no common fixed
point force the order of an exponent-3 group to be a cube. -/
lemma card_cube_of_four_group [Finite V] (h3 : ∀ v : V, v ^ 3 = 1) {x y t : MulAut V}
    (hx : x * x = 1) (hy : y * y = 1) (hxy : x * y = y * x) (ht1 : t * x * t⁻¹ = y)
    (ht2 : t * y * t⁻¹ = x * y) (hfix : ∀ v, x v = v → y v = v → v = 1) :
    ∃ n, Nat.card V = n ^ 3 := by
  have hx' : ∀ v, x (x v) = v := fun v => by rw [← MulAut.mul_apply, hx, MulAut.one_apply]
  have hy' : ∀ v, y (y v) = v := fun v => by rw [← MulAut.mul_apply, hy, MulAut.one_apply]
  have hc : ∀ v, x (y v) = y (x v) := fun v => by
    rw [← MulAut.mul_apply, hxy, MulAut.mul_apply]
  have hsq : ∀ v : V, v * v = 1 → v = 1 := fun v hv => by
    have := h3 v
    rwa [pow_succ, pow_two, hv, one_mul] at this
  have hconj : ∀ u w : MulAut V, t * u * t⁻¹ = w →
      Nat.card (fixedBy u) = Nat.card (fixedBy w) := by
    rintro u _ rfl
    refine Nat.card_congr ⟨fun v => ⟨t v, ?_⟩, fun v => ⟨t⁻¹ v, ?_⟩, fun v => ?_, fun v => ?_⟩
    · rw [mem_fixedBy]
      simp only [MulAut.mul_apply, MulAut.inv_apply_self]
      rw [mem_fixedBy.1 v.2]
    · have h := mem_fixedBy.1 v.2
      simp only [MulAut.mul_apply] at h
      rw [mem_fixedBy]
      have h2 := congrArg (t⁻¹ : MulAut V) h
      rwa [MulAut.inv_apply_self] at h2
    · exact Subtype.ext (MulAut.inv_apply_self _ _ _)
    · exact Subtype.ext (MulAut.apply_inv_self _ _ _)
  have h1 := hconj x y ht1
  have h2 := hconj y (x * y) ht2
  -- an involution inverts what the other one fixes
  have hinv : ∀ v, y v = v → x v = v⁻¹ := fun v hv => by
    refine eq_inv_of_mul_eq_one_left (hfix _ ?_ ?_)
    · rw [map_mul, hx', mul_comm]
    · rw [map_mul, ← hc, hv]
  have hinv' : ∀ v, x v = v → y v = v⁻¹ := fun v hv => by
    refine eq_inv_of_mul_eq_one_left (hfix _ ?_ ?_)
    · rw [map_mul, hc, hv]
    · rw [map_mul, hy', mul_comm]
  have hinv'' : ∀ v, x (y v) = v → x v = v⁻¹ ∧ y v = v⁻¹ := fun v hv => by
    have e1 : x v = y v := by
      have := congrArg x hv
      rw [hx'] at this; exact this.symm
    have e2 : x v = v⁻¹ := by
      refine eq_inv_of_mul_eq_one_left (hfix _ ?_ ?_)
      · rw [map_mul, hx', mul_comm]
      · rw [map_mul, ← hc, hv, e1, mul_comm]
    exact ⟨e2, e1 ▸ e2⟩
  let F : fixedBy x × fixedBy y × fixedBy (x * y) →* V :=
    { toFun := fun q => q.1 * (q.2.1 * q.2.2)
      map_one' := by simp
      map_mul' := fun q r => by
        simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
        ac_rfl }
  have hF : Function.Bijective F := by
    constructor
    · rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff_forall]
      rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc'⟩⟩ h
      have h : a * (b * c) = 1 := h
      have hcc := hinv'' c hc'
      have hxe := congrArg x h
      rw [map_mul, map_mul, mem_fixedBy.1 ha, hinv b hb, hcc.1, map_one, ← mul_inv] at hxe
      have ha1 : a = 1 := hsq a (by
        have : a = b * c := mul_inv_eq_one.1 hxe
        rw [← this] at h; exact h)
      subst ha1
      rw [one_mul] at h
      have hye := congrArg y h
      rw [map_mul, mem_fixedBy.1 hb, hcc.2, map_one] at hye
      have hb1 : b = 1 := hsq b (by
        have : b = c := mul_inv_eq_one.1 hye
        rw [← this] at h; exact h)
      subst hb1
      rw [one_mul] at h
      subst h
      rfl
    · intro v
      have hN : v * x v * (y v * x (y v)) = 1 := by
        refine hfix _ ?_ ?_
        · simp only [map_mul, hx']
          rw [mul_comm (x v), mul_comm (x (y v))]
        · simp only [map_mul, ← hc, hy']
          rw [mul_comm]
      have ha : v * x v ∈ fixedBy x := by rw [mem_fixedBy, map_mul, hx', mul_comm]
      have hb : v * y v ∈ fixedBy y := by rw [mem_fixedBy, map_mul, hy', mul_comm]
      have hc' : v * x (y v) ∈ fixedBy (x * y) := by
        rw [mem_fixedBy, MulAut.mul_apply, map_mul, map_mul, ← hc (y v), hy', hx', mul_comm]
      refine ⟨(⟨_, ha⟩, ⟨_, hb⟩, ⟨_, hc'⟩) ^ 2, ?_⟩
      rw [map_pow]
      change (v * x v * (v * y v * (v * x (y v)))) ^ 2 = v
      have e : v * x v * (v * y v * (v * x (y v))) = v ^ 2 := by
        calc _ = v ^ 2 * (v * x v * (y v * x (y v))) := by
              rw [pow_two]; simp only [mul_assoc, mul_left_comm]
          _ = _ := by rw [hN, mul_one]
      rw [e, ← pow_mul, show 2 * 2 = 3 + 1 from rfl, pow_succ, h3, one_mul]
  refine ⟨Nat.card (fixedBy x), ?_⟩
  rw [← Nat.card_congr (Equiv.ofBijective F hF), Nat.card_prod, Nat.card_prod, ← h2, ← h1]
  ring

/-- `|V| = 9` is impossible for a group of order 12 acting faithfully on 4 points. -/
lemma false_of_card_twelve [Finite V] {R : Subgroup (MulAut V)}
    (hirr : ∀ W : Subgroup V, (∀ a ∈ R, ∀ w ∈ W, a w ∈ W) → W = ⊥ ∨ W = ⊤)
    (h9 : Nat.card V = 9) (h3 : ∀ v : V, v ^ 3 = 1) (h12 : Nat.card R = 12)
    (f : R →* Equiv.Perm (Fin 4)) (hf : Function.Injective f) : False := by
  have hr : Nat.card f.range = 12 := by
    rw [← h12]; exact Nat.card_congr (MonoidHom.ofInjective hf).symm.toEquiv
  have hidx : f.range.index = 2 := by
    have := f.range.card_mul_index
    rw [hr, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin] at this
    simp only [Nat.factorial] at this
    omega
  have hA := Equiv.Perm.eq_alternatingGroup_of_index_eq_two hidx
  have hsurj : ∀ s : Equiv.Perm (Fin 4), Equiv.Perm.sign s = 1 → ∃ r, f r = s := fun s hs => by
    have : s ∈ f.range := hA ▸ Equiv.Perm.mem_alternatingGroup.2 hs
    exact this
  obtain ⟨a, b, t, ha, hb, ht, ha1, haa, hbb, hab, hta, htb, hcl⟩ := perm_four_facts
  obtain ⟨x, rfl⟩ := hsurj a ha
  obtain ⟨y, rfl⟩ := hsurj b hb
  obtain ⟨u, rfl⟩ := hsurj t ht
  simp only [← map_mul, ← map_inv] at haa hbb hab hta htb
  have hx : x * x = 1 := hf (by rw [haa, map_one])
  have hy : y * y = 1 := hf (by rw [hbb, map_one])
  have hxy := hf hab
  have hux := hf hta
  have huy := hf htb
  have hcl' : ∀ s : R, (s⁻¹ * x * s = x ∨ s⁻¹ * x * s = y ∨ s⁻¹ * x * s = x * y) ∧
      (s⁻¹ * y * s = x ∨ s⁻¹ * y * s = y ∨ s⁻¹ * y * s = x * y) := by
    intro s
    have := hcl (f s)
    simpa only [← map_mul, ← map_inv, hf.eq_iff] using this
  have hx1 : x ≠ 1 := by rintro rfl; exact ha1 (map_one f)
  have co : ∀ {r s : R}, r = s → (r : MulAut V) = s := fun h => congrArg _ h
  have hfix : ∀ v, (x : MulAut V) v = v → (y : MulAut V) v = v → v = 1 := by
    intro v hvx hvy
    let W : Subgroup V := fixedBy (x : MulAut V) ⊓ fixedBy (y : MulAut V)
    have hW : ∀ a ∈ R, ∀ w ∈ W, a w ∈ W := by
      rintro s hs w ⟨hw1, hw2⟩
      have hw1 : (x : MulAut V) w = w := hw1
      have hw2 : (y : MulAut V) w = w := hw2
      have hw3 : ((x * y : R) : MulAut V) w = w := by
        rw [Subgroup.coe_mul, MulAut.mul_apply, hw2, hw1]
      have key : ∀ z : R, (((⟨s, hs⟩ : R)⁻¹ * z * ⟨s, hs⟩ : R) : MulAut V) w = w →
          (z : MulAut V) (s w) = s w := fun z hz => by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, MulAut.mul_apply] at hz
        have h2 := congrArg s hz
        rwa [MulAut.apply_inv_self] at h2
      refine ⟨key x ?_, key y ?_⟩
      · rcases (hcl' ⟨s, hs⟩).1 with h | h | h <;> rw [h] <;> assumption
      · rcases (hcl' ⟨s, hs⟩).2 with h | h | h <;> rw [h] <;> assumption
    rcases hirr W hW with h | h
    · have : v ∈ W := ⟨hvx, hvy⟩
      rwa [h, mem_bot] at this
    · refine absurd (Subtype.ext (MulEquiv.ext fun w => ?_)) hx1
      exact (h ▸ mem_top w : w ∈ W).1
  obtain ⟨n, hn⟩ := card_cube_of_four_group h3 (co hx) (co hy) (co hxy) (co hux) (co huy) hfix
  rw [h9] at hn
  have : n < 3 := by
    by_contra h
    have := Nat.pow_le_pow_left (not_lt.1 h) 3
    omega
  interval_cases n <;> omega

/-- The core of Proposition B: the elementary abelian group has order 4. The number `c` is the
order of the intersection of the cyclic subgroup with `V`. -/
theorem card_four_of_irreducible [Finite V] {p k : ℕ} (hp : p.Prime) (hV : Nat.card V = p ^ k)
    (hexp : ∀ v : V, v ^ p = 1) {R : Subgroup (MulAut V)}
    (hirr : ∀ W : Subgroup V, (∀ a ∈ R, ∀ w ∈ W, a w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hnil : ¬ Group.IsNilpotent R) (B : Subgroup R) [IsCyclic B] {c : ℕ}
    (hB : B.index * p ^ k ≤ 14 * c)
    (hc : c = 1 ∨ c = p ∧ ∃ v : V, v ≠ 1 ∧ ∀ b ∈ B, (b : MulAut V) v = v) :
    Nat.card V = 4 := by
  have hk : 2 ≤ k := by
    by_contra h
    have hcy : IsCyclic V := by
      have : Fact p.Prime := ⟨hp⟩
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · have : Subsingleton V := (Nat.card_eq_one_iff_unique.1 (by rw [hV, pow_zero])).1
        infer_instance
      · exact isCyclic_of_prime_card (by rw [hV, pow_one])
    have e := IsCyclic.mulAutMulEquiv V
    have hcomm : ∀ a b : R, a * b = b * a := fun a b =>
      Subtype.ext (e.injective (by simp only [Subgroup.coe_mul, map_mul, mul_comm]))
    let _ : CommGroup R := { (inferInstance : Group R) with mul_comm := hcomm }
    exact hnil CommGroup.isNilpotent
  have hj0 : B.index ≠ 0 := index_ne_zero_of_finite
  have hj1 : B.index ≠ 1 := by
    intro h
    have hBt := index_eq_one.1 h
    have hRc : IsCyclic R := by
      have : IsCyclic (⊤ : Subgroup R) := hBt ▸ ‹IsCyclic B›
      exact isCyclic_of_surjective (⊤ : Subgroup R).subtype fun r => ⟨⟨r, mem_top r⟩, rfl⟩
    let _ : CommGroup R := IsCyclic.commGroup
    exact hnil CommGroup.isNilpotent
  have hpk : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk
  have hp2 := hp.two_le
  rcases hc with rfl | ⟨rfl, v, hv1, hv⟩
  · have h7 : p ^ k ≤ 7 := by
      have : 2 * p ^ k ≤ B.index * p ^ k := Nat.mul_le_mul_right _ (by omega)
      omega
    have hp3 : p < 3 := by nlinarith
    obtain rfl : p = 2 := by omega
    have hk3 : k < 3 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by omega)
    obtain rfl : k = 2 := by omega
    rw [hV]; norm_num
  -- now the cyclic subgroup fixes a point, so its core is trivial
  have hcore : B.normalCore = ⊥ := by
    by_contra h
    exact hv1 (fixed_trivial hirr B.normalCore h fun t ht => hv t (B.normalCore_le ht))
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hbd : B.index * c ^ m ≤ 14 := by
    refine Nat.le_of_mul_le_mul_right ?_ hp.pos
    calc B.index * c ^ m * c = B.index * c ^ (m + 1) := by ring
      _ ≤ _ := hB
  have hemb : ∀ n, B.index = n → ∃ f : R →* Equiv.Perm (Fin n), Function.Injective f := by
    intro n hn
    obtain ⟨f, hf⟩ := exists_perm_hom B hn
    exact ⟨f, (MonoidHom.ker_eq_bot_iff f).1 (hf.trans hcore)⟩
  have hdvd : ∀ n, B.index = n → Nat.card R ∣ n.factorial := by
    intro n hn
    obtain ⟨f, hf⟩ := hemb n hn
    have := card_dvd_of_injective f hf
    rwa [Nat.card_perm, Nat.card_eq_fintype_card (α := Fin n), Fintype.card_fin] at this
  have hj2 : B.index ≠ 2 := by
    intro h
    have h1 := hdvd 2 h
    rcases (Nat.dvd_prime Nat.prime_two).1 h1 with h2 | h2
    · exact hnil (isNilpotent_of_card_prime_pow (n := 0) Nat.prime_two (by rw [h2, pow_zero]))
    · exact hnil (isNilpotent_of_card_prime_pow (n := 1) Nat.prime_two (by rw [h2, pow_one]))
  have hm4 : c ^ m ≤ 4 := by
    by_contra h
    have : 3 * 5 ≤ B.index * c ^ m := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hcm : c ≤ c ^ m := Nat.le_self_pow (by omega) c
  have hthree : B.index = 3 → Nat.card V ≡ 1 [MOD 3] := fun h =>
    card_modEq_of_card_six hirr (card_six_of_dvd hnil (hdvd 3 h))
  obtain rfl | rfl : c = 2 ∨ c = 3 := by
    have : c ≠ 4 := by rintro rfl; exact absurd hp (by decide)
    omega
  · have hm3 : m < 3 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 (by omega)
    obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
    · rw [hV]; norm_num
    · have h := hthree (by omega)
      rw [hV] at h
      norm_num [Nat.ModEq] at h
  · have hm2 : m < 2 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).1 (by omega)
    obtain rfl : m = 1 := by omega
    exfalso
    obtain h | h : B.index = 3 ∨ B.index = 4 := by omega
    · have h := hthree h
      rw [hV] at h
      norm_num [Nat.ModEq] at h
    · obtain ⟨f, hf⟩ := hemb 4 h
      obtain ⟨b, hb⟩ := IsCyclic.exists_generator (α := B)
      have hbc : Nat.card B = orderOf (f b) := by
        rw [orderOf_injective f hf, Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hb]
      have hR := B.card_mul_index
      rw [h] at hR
      rw [orderOf_perm_four] at hbc
      split_ifs at hbc
      · exact hnil (isNilpotent_of_card_prime_pow (n := 2) Nat.prime_two (by omega))
      · exact hnil (isNilpotent_of_card_prime_pow (n := 3) Nat.prime_two (by omega))
      · exact false_of_card_twelve hirr (by rw [hV]; norm_num) hexp (by omega) f hf
      · exact hnil (isNilpotent_of_card_prime_pow (n := 4) Nat.prime_two (by omega))

end Fitting

end PsiQ2
