import PsiQ2.General.SmallRankModule
import PsiQ2.General.Supersolvable
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.Module.ZMod

/-!
# Non-cyclic chief factors (GT Brief 17, M2 and M4)

A finite solvable group `G` which is not supersolvable has a chief factor `V`
which is not cyclic.  To avoid quotients of quotients, a chief factor `N / M` is
presented as a surjection `φ : G → Q` (with kernel `M`) together with a minimal
normal subgroup `V` of `Q`.  The file also contains the bound on element orders
from such a factor (M4), and the form of M3 for a group of automorphisms of an
elementary abelian group.  Unconditional.
-/

namespace PsiQ2

universe u v

/-- `V`, a subgroup of the image `Q` of `φ`, is a chief factor of `G`, and it is
elementary abelian of order `p ^ k` with `2 ≤ k`. -/
structure IsNoncyclicChief {G : Type u} [Group G] {Q : Type v} [Group Q] (φ : G →* Q)
    (V : Subgroup Q) (p k : ℕ) : Prop where
  surj : Function.Surjective φ
  normal : V.Normal
  prime : p.Prime
  comm : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x
  pow_eq_one : ∀ x ∈ V, x ^ p = 1
  card_eq : Nat.card V = p ^ k
  two_le : 2 ≤ k
  minimal : ∀ W : Subgroup Q, W ≤ V → W.Normal → W = ⊥ ∨ W = V

/-- A non-cyclic minimal normal subgroup of a finite solvable group is
elementary abelian of rank at least two. -/
lemma isNoncyclicChief_id {G : Type u} [Group G] [Finite G] (hsol : Group.IsSolvable G)
    {V : Subgroup G} [hV : V.Normal] (hmin : ∀ W : Subgroup G, W ≤ V → W.Normal → W = ⊥ ∨ W = V)
    (hcyc : ¬ IsCyclic V) : ∃ p k, IsNoncyclicChief (MonoidHom.id G) V p k := by
  classical
  have hbot : V ≠ ⊥ := by
    rintro rfl
    exact hcyc inferInstance
  have hlt : ⁅V, V⁆ < V := Group.IsSolvable.commutator_lt_of_ne_bot hbot
  have hVV : ⁅V, V⁆ = ⊥ :=
    (hmin _ hlt.le (Subgroup.commutator_normal V V)).resolve_right hlt.ne
  have hcomm : ∀ x ∈ V, ∀ y ∈ V, x * y = y * x := by
    intro x hx y hy
    have h2 := Subgroup.commutator_mem_commutator hx hy
    rw [hVV, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at h2
    exact h2
  have hcard : Nat.card V ≠ 1 := fun h => hbot (Subgroup.card_eq_one.mp h)
  have hp := Nat.minFac_prime hcard
  set p := (Nat.card V).minFac with hpdef
  have : Fact p.Prime := ⟨hp⟩
  let N : Subgroup G :=
    { carrier := {x | x ∈ V ∧ x ^ p = 1}
      one_mem' := ⟨one_mem _, one_pow _⟩
      mul_mem' := by
        rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
        refine ⟨mul_mem hx hy, ?_⟩
        rw [(show Commute x y from hcomm x hx y hy).mul_pow, hx', hy', one_mul]
      inv_mem' := by
        rintro x ⟨hx, hx'⟩
        exact ⟨inv_mem hx, by rw [inv_pow, hx', inv_one]⟩ }
  have hNn : N.Normal := ⟨by
    rintro x ⟨hx, hx'⟩ g
    exact ⟨hV.conj_mem x hx g, by rw [conj_pow, hx', mul_one, mul_inv_cancel]⟩⟩
  have hN : N = V := by
    refine (hmin N (fun x hx => hx.1) hNn).resolve_left fun hN => ?_
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := V) p (Nat.minFac_dvd _)
    have hxN : (x : G) ∈ N :=
      ⟨x.2, by rw [← Subgroup.coe_pow, ← hx, pow_orderOf_eq_one, Subgroup.coe_one]⟩
    rw [hN, Subgroup.mem_bot, OneMemClass.coe_eq_one] at hxN
    rw [hxN, orderOf_one] at hx
    exact hp.one_lt.ne hx
  have hexp : ∀ x ∈ V, x ^ p = 1 := fun x hx => by
    rw [← hN] at hx
    exact hx.2
  obtain ⟨k, hk⟩ : ∃ k, Nat.card V = p ^ k := by
    rw [← IsPGroup.iff_card]
    exact fun x => ⟨1, by rw [pow_one]; exact Subtype.ext (hexp x x.2)⟩
  refine ⟨p, k, fun g => ⟨g, rfl⟩, hV, hp, hcomm, hexp, hk, ?_, hmin⟩
  rcases k with _ | _ | k
  · exact absurd (by rw [hk, pow_zero]) hcard
  · exact absurd (isCyclic_of_prime_card (by rw [hk, zero_add, pow_one])) hcyc
  · omega

/-- **M2.** A finite solvable group which is not supersolvable has a chief
factor which is elementary abelian of rank at least two. -/
theorem exists_isNoncyclicChief (G : Type u) [Group G] [Finite G] (hsol : Group.IsSolvable G)
    (hns : ¬ IsSupersolvable G) :
    ∃ (Q : Type u) (_ : Group Q) (_ : Finite Q) (φ : G →* Q) (V : Subgroup Q) (p k : ℕ),
      IsNoncyclicChief φ V p k := by
  classical
  induction hn : Nat.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  subst hn
  have hnt : Nontrivial G := by
    rw [← not_subsingleton_iff_nontrivial]
    intro hs
    exact hns (IsSupersolvable.of_isCyclic G)
  -- a minimal normal subgroup
  have hex : ∃ m, ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Nat.card N = m :=
    ⟨_, ⊤, inferInstance, top_ne_bot, rfl⟩
  obtain ⟨N, hN, hNbot, hNcard⟩ := Nat.find_spec hex
  have hmin : ∀ W : Subgroup G, W ≤ N → W.Normal → W = ⊥ ∨ W = N := by
    intro W hW hWn
    by_cases hb : W = ⊥
    · exact Or.inl hb
    · right
      refine Subgroup.eq_of_le_of_card_ge hW ?_
      rw [hNcard]
      exact Nat.find_min' hex ⟨W, hWn, hb, rfl⟩
  by_cases hcyc : IsCyclic N
  · have hlt : Nat.card (G ⧸ N) < Nat.card G := by
      rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N]
      exact lt_mul_of_one_lt_right Nat.card_pos (Subgroup.one_lt_card_iff_ne_bot N |>.mpr hNbot)
    obtain ⟨Q, i1, i2, φ, V, p, k, h⟩ := ih _ hlt (G ⧸ N) inferInstance
      (fun hs => hns (IsSupersolvable.of_quotient N hcyc hs)) rfl
    exact ⟨Q, i1, i2, φ.comp (QuotientGroup.mk' N), V, p, k,
      { h with surj := h.surj.comp (QuotientGroup.mk'_surjective N) }⟩
  · obtain ⟨p, k, h⟩ := isNoncyclicChief_id hsol hmin hcyc
    exact ⟨G, inferInstance, inferInstance, MonoidHom.id G, N, p, k, h⟩

section Orders

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {φ : G →* Q} {V : Subgroup Q} {p k : ℕ}

/-- The order of `G` in terms of a chief factor. -/
lemma IsNoncyclicChief.card_eq_mul (h : IsNoncyclicChief φ V p k) :
    Nat.card G = p ^ k * (V.index * Nat.card φ.ker) := by
  rw [← h.card_eq, ← mul_assoc, Subgroup.card_mul_index, ← φ.ker.card_mul_index,
    Subgroup.index_ker, MonoidHom.range_eq_top.mpr h.surj, Subgroup.card_top, mul_comm]

/-- **M4 (i).** Every element order divides `p * (|G| / p ^ k)`. -/
theorem IsNoncyclicChief.orderOf_dvd (h : IsNoncyclicChief φ V p k) (g : G) :
    orderOf g ∣ p * (V.index * Nat.card φ.ker) := by
  have := h.normal
  apply orderOf_dvd_of_pow_eq_one
  have h1 : φ g ^ V.index ∈ V := V.pow_index_mem (φ g)
  have h2 : g ^ (V.index * p) ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_pow, pow_mul]
    exact h.pow_eq_one _ h1
  have h3 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, h2⟩ : φ.ker)))
  rw [Subgroup.coe_pow, ← pow_mul, Subgroup.coe_one] at h3
  rw [← h3]
  congr 1
  ring

/-- **M4 (ii).** If `g` centralises no nontrivial element of `V`, its order
divides `|G| / p ^ k`. -/
theorem IsNoncyclicChief.orderOf_dvd_of_fixedPointFree (h : IsNoncyclicChief φ V p k) {g : G}
    (hg : ∀ v ∈ V, φ g * v = v * φ g → v = 1) :
    orderOf g ∣ V.index * Nat.card φ.ker := by
  have := h.normal
  apply orderOf_dvd_of_pow_eq_one
  have h1 : φ g ^ V.index ∈ V := V.pow_index_mem (φ g)
  have h2 : g ^ V.index ∈ φ.ker := by
    rw [MonoidHom.mem_ker, map_pow]
    exact hg _ h1 (pow_mul_comm' (φ g) _).symm
  have h3 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨_, h2⟩ : φ.ker)))
  rw [Subgroup.coe_pow, ← pow_mul, Subgroup.coe_one] at h3
  exact h3

end Orders

section Automorphisms

/-- `small_rank_mulAut` with the module structure as an instance. -/
lemma small_rank_mulAut_aux {V : Type u} [CommGroup V] [Finite V] {p k : ℕ} [Fact p.Prime]
    [Module (ZMod p) (Additive V)] (hcard : Nat.card V = p ^ k) (hk : 2 ≤ k)
    (H : Subgroup (MulAut V)) (hsol : Group.IsSolvable H)
    (hirr : ∀ W : Subgroup V, (∀ a ∈ H, ∀ w ∈ W, a w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hq : ∀ r : ℕ, r.Prime → r ∣ Nat.card H → k < r) :
    (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) ∧
      ∃ l : ℕ, l.Prime ∧ l ∣ Nat.card H ∧ ¬ l ∣ p - 1 := by
  have : Finite (Additive V) := ‹Finite V›
  have hrank : Module.finrank (ZMod p) (Additive V) = k := by
    have h1 := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive V)
    rw [Nat.card_zmod, Nat.card_congr Additive.toMul, hcard] at h1
    exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le h1).symm
  let ρ : Representation (ZMod p) H (Additive V) :=
    { toFun := fun a => AddMonoidHom.toZModLinearMap p (MonoidHom.toAdditive a.1.toMonoidHom)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hρ : ∀ (a : H) (v : V), ρ a (Additive.ofMul v) = Additive.ofMul (a.1 v) := fun _ _ => rfl
  have hinj : Function.Injective ρ := by
    intro a b hab
    apply Subtype.ext
    ext v
    have := LinearMap.congr_fun hab (Additive.ofMul v)
    rw [hρ, hρ] at this
    exact Additive.ofMul.injective this
  have hirr' : ∀ W : Submodule (ZMod p) (Additive V), (∀ h, ∀ w ∈ W, ρ h w ∈ W) →
      W = ⊥ ∨ W = ⊤ := by
    intro W hW
    let W' : Subgroup V := AddSubgroup.toSubgroup' W.toAddSubgroup
    have hW' : ∀ v : V, v ∈ W' ↔ Additive.ofMul v ∈ W := fun v => Iff.rfl
    rcases hirr W' (fun a ha w hw => hW ⟨a, ha⟩ _ hw) with h | h
    · left
      rw [eq_bot_iff]
      intro w hw
      have : w.toMul ∈ W' := hw
      rw [h, Subgroup.mem_bot] at this
      exact congrArg Additive.ofMul this
    · right
      rw [eq_top_iff]
      intro w _
      have : w.toMul ∈ W' := by rw [h]; trivial
      exact this
  have : Nontrivial (Additive V) :=
    Module.nontrivial_of_finrank_pos (R := ZMod p) (by omega)
  have hq' : ∀ r : ℕ, r.Prime → r ∣ Nat.card H → Module.finrank (ZMod p) (Additive V) < r := by
    rwa [hrank]
  have hc := mul_comm_of_faithful_irreducible ρ hinj hirr' hsol hq'
  refine ⟨fun a ha b hb => congrArg Subtype.val (hc ⟨a, ha⟩ ⟨b, hb⟩), ?_⟩
  have h3 := exists_prime_dvd_card_not_dvd_card_sub_one ρ hirr' (by omega) hq' hc
  rwa [Nat.card_zmod] at h3

variable {V : Type u} [Group V] [Finite V] {p k : ℕ}

/-- **M3 for a group of automorphisms** of an elementary abelian group. -/
theorem small_rank_mulAut (hp : p.Prime) (hcomm : ∀ x y : V, x * y = y * x)
    (hexp : ∀ x : V, x ^ p = 1) (hcard : Nat.card V = p ^ k) (hk : 2 ≤ k)
    (H : Subgroup (MulAut V)) (hsol : Group.IsSolvable H)
    (hirr : ∀ W : Subgroup V, (∀ a ∈ H, ∀ w ∈ W, a w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hq : ∀ r : ℕ, r.Prime → r ∣ Nat.card H → k < r) :
    (∀ a ∈ H, ∀ b ∈ H, a * b = b * a) ∧
      ∃ l : ℕ, l.Prime ∧ l ∣ Nat.card H ∧ ¬ l ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  let _ : CommGroup V := { ‹Group V› with mul_comm := hcomm }
  let _ : Module (ZMod p) (Additive V) :=
    AddCommGroup.zmodModule fun x => congrArg Additive.ofMul (hexp x.toMul)
  exact small_rank_mulAut_aux hcard hk H hsol hirr hq

omit [Finite V] in
/-- In an abelian irreducible group of automorphisms, a nontrivial element
fixes only the identity. -/
lemma eq_one_of_fixed_of_irreducible {H : Subgroup (MulAut V)}
    (hirr : ∀ W : Subgroup V, (∀ a ∈ H, ∀ w ∈ W, a w ∈ W) → W = ⊥ ∨ W = ⊤)
    (hc : ∀ a ∈ H, ∀ b ∈ H, a * b = b * a) {a : MulAut V} (ha : a ∈ H) (ha1 : a ≠ 1) {v : V}
    (hv : a v = v) : v = 1 := by
  let W : Subgroup V :=
    { carrier := {w | a w = w}
      one_mem' := map_one a
      mul_mem' := fun {x y} hx hy => by
        change a (x * y) = x * y
        rw [map_mul, show a x = x from hx, show a y = y from hy]
      inv_mem' := fun {x} hx => by
        change a x⁻¹ = x⁻¹
        rw [map_inv, show a x = x from hx] }
  have hW : ∀ b ∈ H, ∀ w ∈ W, b w ∈ W := by
    intro b hb w hw
    change a (b w) = b w
    rw [← MulAut.mul_apply, hc a ha b hb, MulAut.mul_apply, show a w = w from hw]
  rcases hirr W hW with h | h
  · have : v ∈ W := hv
    rwa [h, Subgroup.mem_bot] at this
  · exfalso
    apply ha1
    ext w
    have : w ∈ W := by rw [h]; trivial
    exact this

/-- The number of fixed points of an automorphism of prime order `l` is
congruent to `|V|` modulo `l`. -/
lemma card_modEq_card_fixed {l : ℕ} (hl : l.Prime) {a : MulAut V} (ha : orderOf a = l) :
    Nat.card V ≡ Nat.card {v : V // a v = v} [MOD l] := by
  have : Fact l.Prime := ⟨hl⟩
  have hP : IsPGroup l (Subgroup.zpowers a) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, ha, pow_one])
  have h := hP.card_modEq_card_fixedPoints V
  have he : MulAction.fixedPoints (Subgroup.zpowers a) V = {v : V | a v = v} := by
    ext v
    constructor
    · intro hv
      exact hv ⟨a, Subgroup.mem_zpowers a⟩
    · intro hv b
      have hs : a ∈ MulAction.stabilizer (MulAut V) v := hv
      exact (Subgroup.zpowers_le.mpr hs) b.2
  rw [he] at h
  exact h

omit [Finite V] in
/-- The set of fixed points of an automorphism, as a subgroup, has order a power
of `p` in a group of order `p ^ k`. -/
lemma exists_card_fixed_eq (hp : p.Prime) (hcard : Nat.card V = p ^ k) (a : MulAut V) :
    ∃ j ≤ k, Nat.card {v : V // a v = v} = p ^ j := by
  let W : Subgroup V :=
    { carrier := {w | a w = w}
      one_mem' := map_one a
      mul_mem' := fun {x y} hx hy => by
        change a (x * y) = x * y
        rw [map_mul, show a x = x from hx, show a y = y from hy]
      inv_mem' := fun {x} hx => by
        change a x⁻¹ = x⁻¹
        rw [map_inv, show a x = x from hx] }
  have h := W.card_subgroup_dvd_card
  rw [hcard] at h
  exact (Nat.dvd_prime_pow hp).mp h

/-- An automorphism group of an abelian group of order `p ^ k` acting without
nontrivial fixed points for nontrivial elements has order prime to `p`, and
every prime `l` dividing its order divides `p ^ k - 1`. -/
lemma prime_dvd_card_of_fixedPointFree (hp : p.Prime) (hcard : Nat.card V = p ^ k) (hk : k ≠ 0)
    {H : Subgroup (MulAut V)}
    (hfree : ∀ a ∈ H, a ≠ 1 → ∀ v : V, a v = v → v = 1) {l : ℕ} (hl : l.Prime)
    (hlH : l ∣ Nat.card H) : l ≠ p ∧ p ^ k ≡ 1 [MOD l] := by
  have : Fact l.Prime := ⟨hl⟩
  obtain ⟨a, ha⟩ := exists_prime_orderOf_dvd_card' (G := H) l hlH
  have ha' : orderOf (a : MulAut V) = l := by rw [Subgroup.orderOf_coe, ha]
  have ha1 : (a : MulAut V) ≠ 1 := by
    intro h
    rw [h, orderOf_one] at ha'
    exact hl.one_lt.ne ha'
  have h := card_modEq_card_fixed hl ha'
  have h1 : Nat.card {v : V // (a : MulAut V) v = v} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun x y => Subtype.ext ((hfree a a.2 ha1 x x.2).trans (hfree a a.2 ha1 y y.2).symm)⟩,
      ⟨⟨1, map_one _⟩⟩⟩
  rw [hcard, h1] at h
  refine ⟨?_, h⟩
  rintro rfl
  have h2 := (Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self l hk)).symm.trans h
  have := Nat.le_of_dvd one_pos ((Nat.modEq_zero_iff_dvd).mp h2.symm)
  exact absurd hl.one_lt (not_lt.mpr this)

end Automorphisms

section Action

variable {G : Type u} [Group G] {Q : Type v} [Group Q] {φ : G →* Q} {V : Subgroup Q} {p k : ℕ}

/-- The action of `G` on a normal subgroup `V` of its image by conjugation. -/
def chiefAction (φ : G →* Q) (V : Subgroup Q) [V.Normal] : G →* MulAut V :=
  MulAut.conjNormal.comp φ

lemma chiefAction_apply (φ : G →* Q) (V : Subgroup Q) [V.Normal] (g : G) (v : V) :
    ((chiefAction φ V g v : V) : Q) = φ g * v * (φ g)⁻¹ := rfl

lemma chiefAction_eq_self_iff (φ : G →* Q) (V : Subgroup Q) [V.Normal] (g : G) (v : V) :
    chiefAction φ V g v = v ↔ φ g * v = v * φ g := by
  rw [← Subtype.coe_inj, chiefAction_apply, mul_inv_eq_iff_eq_mul]

/-- The image of `G` in the automorphism group of a chief factor is irreducible. -/
lemma IsNoncyclicChief.irreducible (h : IsNoncyclicChief φ V p k) [V.Normal] (W : Subgroup V)
    (hW : ∀ a ∈ (chiefAction φ V).range, ∀ w ∈ W, a w ∈ W) : W = ⊥ ∨ W = ⊤ := by
  have hn : (W.map V.subtype).Normal := by
    constructor
    rintro _ ⟨w, hw, rfl⟩ x
    obtain ⟨g, rfl⟩ := h.surj x
    exact ⟨chiefAction φ V g w, hW _ ⟨g, rfl⟩ w hw, rfl⟩
  rcases h.minimal _ (Subgroup.map_subtype_le W) hn with h1 | h1
  · left
    exact (Subgroup.map_eq_bot_iff_of_injective W V.subtype_injective).mp h1
  · right
    rw [eq_top_iff]
    intro v _
    have : (v : Q) ∈ W.map V.subtype := by rw [h1]; exact v.2
    obtain ⟨w, hw, hwv⟩ := this
    rwa [← Subtype.ext hwv]

end Action

end PsiQ2
