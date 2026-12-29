import PsiQ2.General.HLMOddDescent

/-!
# Structural glue for HLM Theorem A at `q = 3`

The three Workstream-4 packages of gt-brief-03:

1. **The Burnside normal-complement wrapper** — at exact division by the
   smallest prime, the Sylow subgroup has prime order (`sylow_card_eq_minFac_of_exact`)
   and the smallest-prime normaliser-centraliser comparison is already in
   mathlib as `IsCyclic.isComplement'`, so the wrapper
   `burnside_smallest_prime_exact` is thin: the cyclic-smallest-prime
   Burnside normal complement exists.

2. **The complement-normalisation chain** —
   `sylow_minFac_nonnormal_forces_coprime_action`: in the semidirect
   decomposition with cyclic complement at exact division by 3, if the
   Sylow 3-subgroup is not normal then the centralizer-in-`F` of `P` has
   no 3-torsion.  The chain runs through `hlm_central_of_complement_centralize`
   (a centralizing complement element is central in the whole group) and
   the normal-`zpowers` Sylow uniqueness argument.

3. **The modular deduction** — `hlm_modular_deduction`: the order-3
   element of the complement acts nontrivially, producing an order-3
   automorphism of `P`, whence `3 ∣ |Aut P| = p^(a−1)(p−1)` and
   `3 ∣ p − 1`.  Deviation from the spec's previewed path, reported in
   the brief audit: the fixed-point-free refinement of Lemma 2.3(7) is
   mathematically inert here, since the automorphism's *existence* already
   forces the divisibility by Lagrange — no `ZMod (p^a)` units bridge is
   needed.
-/

namespace PsiQ2

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

/-- At exact division by the smallest prime, the Sylow subgroup has prime
order, hence is cyclic. -/
theorem sylow_card_eq_minFac_of_exact {G : Type*} [Group G] [Fintype G]
    {q : ℕ} (hqprime : q.Prime) (hqmin : (Nat.card G).minFac = q)
    (hexact : ¬ q ^ 2 ∣ Nat.card G) (C : Sylow q G) :
    Nat.card (C : Subgroup G) = q := by
  haveI : Fact q.Prime := ⟨hqprime⟩
  have hcardmult : Nat.card (C : Subgroup G) = q ^ (Nat.card G).factorization q :=
    C.card_eq_multiplicity
  have hn0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hfact1 : (Nat.card G).factorization q = 1 := by
    have hupper : (Nat.card G).factorization q < 2 := by
      by_contra h
      push_neg at h
      have hdvd : q ^ 2 ∣ Nat.card G :=
        (hqprime.pow_dvd_iff_le_factorization hn0).mpr h
      exact hexact hdvd
    have hlower : 1 ≤ (Nat.card G).factorization q := by
      have hdvdq : q ∣ Nat.card G := by
        rw [← hqmin]
        exact Nat.minFac_dvd _
      exact (hqprime.pow_dvd_iff_le_factorization hn0).mp (by simpa using hdvdq)
    omega
  rw [hfact1, pow_one] at hcardmult
  exact hcardmult

/-- **The opening Burnside decomposition of [5] §3.**  At exact division by
the smallest prime factor, the group decomposes as a semidirect product of a
normal Hall complement and a prime-order cyclic Sylow subgroup: mathlib's
packaged normal `p`-complement theorem for a cyclic Sylow subgroup at the
smallest prime, instantiated through the prime-order cyclicity of exact
division. -/
theorem burnside_smallest_prime_exact {G : Type u} [Group G] [Fintype G]
    {q : ℕ} (hqprime : q.Prime) (hqmin : (Nat.card G).minFac = q)
    (hexact : ¬ q ^ 2 ∣ Nat.card G) :
    ∃ (M : Subgroup G), M.Normal ∧ ∃ C : Sylow q G,
      Nat.card (C : Subgroup G) = q ∧
        Subgroup.IsComplement' M (C : Subgroup G) := by
  classical
  haveI : Fact q.Prime := ⟨hqprime⟩
  obtain ⟨C, -⟩ := (IsPGroup.of_bot (p := q) (G := G)).exists_le_sylow
  have hcardC : Nat.card (C : Subgroup G) = q :=
    sylow_card_eq_minFac_of_exact hqprime hqmin hexact C
  have hcycC : IsCyclic (C : Subgroup G) :=
    isCyclic_of_prime_card hcardC
  have hcomp := hcycC.isComplement' hqmin (P := C)
  exact ⟨(MonoidHom.transferSylow C (hcycC.normalizer_le_centralizer hqmin)).ker,
    (MonoidHom.transferSylow C (hcycC.normalizer_le_centralizer hqmin)).normal_ker,
    C, hcardC, hcomp⟩

/-- Two elements of a common cyclic subgroup commute in the ambient group. -/
theorem hlm_commute_of_mem_cyclic_subgroup {G : Type*} [Group G]
    {F : Subgroup G} [IsCyclic F] {x y : G} (hx : x ∈ F) (hy : y ∈ F) :
    x * y = y * x := by
  have key : (⟨x, hx⟩ : F) * ⟨y, hy⟩ = ⟨y, hy⟩ * ⟨x, hx⟩ := by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := F)
    obtain ⟨n, hn⟩ := hg ⟨x, hx⟩
    obtain ⟨m, hm⟩ := hg ⟨y, hy⟩
    rw [← hn, ← hm, ← zpow_add, ← zpow_add, add_comm]
  have hval := congrArg Subtype.val key
  simp only [Subgroup.coe_mul] at hval
  exact hval

/-- The centrality core of the complement-normalisation chain: an element of
the cyclic complement that centralizes `P` is central in the whole group,
because both factors of the complement decomposition centralize it. -/
theorem hlm_central_of_complement_centralize {G : Type u} [Group G] [Fintype G]
    {P F : Subgroup G} [IsCyclic F] (hcomp : Subgroup.IsComplement' P F)
    {x : G} (hxF : x ∈ F) (hxcent : ∀ y ∈ P, y * x = x * y) :
    x ∈ Subgroup.center G := by
  classical
  rw [Subgroup.mem_center_iff]
  intro g
  -- the centralizer of x is a subgroup containing both P and F
  have hPx : P ≤ Subgroup.centralizer {x} := by
    intro y hy
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact hxcent y hy
  have hFx : F ≤ Subgroup.centralizer {x} := by
    intro y hy
    rw [Subgroup.mem_centralizer_singleton_iff]
    exact hlm_commute_of_mem_cyclic_subgroup (F := F) hy hxF
  have hsup : P ⊔ F ≤ Subgroup.centralizer {x} := sup_le hPx hFx
  have htop : P ⊔ F = ⊤ := hcomp.sup_eq_top
  rw [htop] at hsup
  have hcen : Subgroup.centralizer {x} = ⊤ := eq_top_iff.mpr hsup
  have : g ∈ Subgroup.centralizer {x} := by
    rw [hcen]
    exact Subgroup.mem_top g
  rw [Subgroup.mem_centralizer_singleton_iff] at this
  exact this

/-- **The complement-normalisation chain of [5] pp. 9–10** (the paper's
compressed clause *"since `C` is not normal in `G`, `3` does not divide
`C_F(P)`"*, spelled out to formalisation grade).  In the semidirect
decomposition with cyclic complement at exact division by 3, if the Sylow
3-subgroup is not normal, then the centralizer-in-`F` of `P` has no
3-torsion: an order-3 element there would be central in all of `G`, its
`zpowers` a normal order-3 subgroup, hence a normal Sylow 3-subgroup,
forcing the uniqueness contradiction. -/
theorem sylow_minFac_nonnormal_forces_coprime_action {G : Type u} [Group G] [Fintype G]
    {P F : Subgroup G} [IsCyclic F] (hcomp : Subgroup.IsComplement' P F)
    (h3G : 3 ∣ Fintype.card G) (hexact : ¬ 9 ∣ Fintype.card G)
    (C : Sylow 3 G) (hCnn : ¬ (C : Subgroup G).Normal) :
    ¬ 3 ∣ Fintype.card (centralizerIn P F) := by
  classical
  have h3prime : Nat.Prime 3 := Nat.prime_three
  haveI : Fact (Nat.Prime 3) := ⟨h3prime⟩
  intro h3dvd
  -- Cauchy: an order-3 element of the centralizer
  obtain ⟨z, hzord⟩ := exists_prime_orderOf_dvd_card 3 h3dvd
  -- the doubly-coerced element of G
  set x : G := z.1.1 with hx
  -- order transport through the two coercions
  have hxord : orderOf x = 3 := by
    have h1 : orderOf (z.1 : G) = orderOf z.1 := Subgroup.orderOf_coe z.1
    have h2 : orderOf z.1 = orderOf z := Subgroup.orderOf_coe z
    rw [hx]
    exact h1.trans (h2.trans hzord)
  -- x lies in F as a subgroup of G
  have hxF : x ∈ F := z.1.2
  -- x centralizes P elementwise
  have hxcent : ∀ y ∈ P, y * x = x * y := by
    intro y hy
    have hzmem : z.1 ∈ centralizerIn P F := z.2
    have h := (mem_centralizerIn.mp hzmem) ⟨y, hy⟩
    exact h
  -- x is central in G
  have hxcenter : x ∈ Subgroup.center G :=
    hlm_central_of_complement_centralize hcomp hxF hxcent
  -- zpowers x is central, hence normal
  have hDle : Subgroup.zpowers x ≤ Subgroup.center G :=
    (Subgroup.zpowers_le).mpr hxcenter
  have hDnormal : (Subgroup.zpowers x).Normal :=
    Subgroup.normal_of_le_center hDle
  -- zpowers x has cardinality 3
  have hDcard : Nat.card (Subgroup.zpowers x) = 3 := by
    rw [Nat.card_zpowers x, hxord]
  -- it is a 3-subgroup of order 3, hence Sylow at exact division
  have hfact1 : (Nat.card G).factorization 3 = 1 := by
    have hn0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
    have hupper : (Nat.card G).factorization 3 < 2 := by
      by_contra h
      push_neg at h
      have hdvd9 : 3 ^ 2 ∣ Nat.card G :=
        (h3prime.pow_dvd_iff_le_factorization hn0).mpr h
      have hdvd9' : 9 ∣ Fintype.card G := by
        rwa [Nat.card_eq_fintype_card] at hdvd9
      exact hexact hdvd9'
    have hlower : 1 ≤ (Nat.card G).factorization 3 := by
      have hdvd3 : 3 ∣ Nat.card G := by
        rwa [Nat.card_eq_fintype_card]
      exact (h3prime.pow_dvd_iff_le_factorization hn0).mp (by simpa using hdvd3)
    omega
  -- D is a normal 3-subgroup of order 3, hence contained in the Sylow C
  have hDpgroup : IsPGroup 3 (Subgroup.zpowers x) :=
    IsPGroup.of_card ((hDcard).trans (pow_one 3).symm)
  have hDle_C : Subgroup.zpowers x ≤ (C : Subgroup G) :=
    hDpgroup.le_sylow_of_normal C
  have hcardC : Nat.card (C : Subgroup G) = 3 := by
    have h := C.card_eq_multiplicity
    rw [hfact1, pow_one] at h
    exact h
  have hDeqC : Subgroup.zpowers x = (C : Subgroup G) := by
    apply Subgroup.eq_of_le_of_card_ge hDle_C
    rw [hcardC, hDcard]
  -- the Sylow is the normal zpowers, contradicting non-normality
  have hCnormal : (C : Subgroup G).Normal := by
    rw [← hDeqC]
    exact hDnormal
  exact hCnn hCnormal

/-- The arithmetic core of the modular deduction: if `3 ∣ p^(a−1)·(p−1)`
for a prime `p ≠ 3`, then `3 ∣ p − 1`. -/
theorem hlm_three_dvd_pred_of_prime_pow {p a : ℕ} (hp : p.Prime) (hp3 : p ≠ 3)
    (ha : 0 < a) (h3dvd : 3 ∣ p ^ (a - 1) * (p - 1)) : 3 ∣ p - 1 := by
  have h3prime : Nat.Prime 3 := Nat.prime_three
  rcases (h3prime.dvd_mul.mp h3dvd) with h | h
  · exfalso
    have h3dvd_p : 3 ∣ p := h3prime.dvd_of_dvd_pow h
    have heq : p = 3 := (hp.dvd_iff_eq (Nat.Prime.ne_one h3prime)).mp h3dvd_p
    exact hp3 heq
  · exact h


/-- **The modular deduction of [5] p. 10** (deviation from the spec's
previewed path, reported in the brief audit: the fixed-point-free
refinement is mathematically inert here — an order-3 automorphism's
*existence* already forces the divisibility by Lagrange, and the
dichotomy of Lemma 2.3(7) makes fixed-point-freeness automatic once the
action is nontrivial).  In the semidirect context with cyclic `P` of
prime-power order and cyclic complement, if `3 ∣ |F|` but the
centralizer has no 3-torsion, then `3 ∣ p − 1`. -/
theorem hlm_modular_deduction {G : Type u} [Group G] [Fintype G]
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {p a : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ha : 0 < a)
    (hcardP : Nat.card P = p ^ a)
    (hF3 : 3 ∣ Fintype.card F)
    (hcent : ¬ 3 ∣ Fintype.card (centralizerIn P F)) :
    3 ∣ p - 1 := by
  classical
  have h3prime : Nat.Prime 3 := Nat.prime_three
  haveI : Fact (Nat.Prime 3) := ⟨h3prime⟩
  -- Cauchy: an order-3 element of the complement
  obtain ⟨y, hyord⟩ := exists_prime_orderOf_dvd_card 3 hF3
  -- it does not centralize P
  have hyNC : y ∉ centralizerIn P F := by
    intro hy
    have h3dvdC : 3 ∣ Fintype.card (centralizerIn P F) := by
      have hord : orderOf (⟨y, hy⟩ : centralizerIn P F) = 3 :=
        (Subgroup.orderOf_coe _).symm.trans hyord
      have hdvd := orderOf_dvd_card (G := centralizerIn P F) (x := ⟨y, hy⟩)
      rw [hord] at hdvd
      exact hdvd
    exact hcent h3dvdC
  -- the conjugation automorphism is nontrivial
  have hconjNT : MulAut.conjNormal (G := G) (H := P) (y : G) ≠ 1 := by
    intro htriv
    apply hyNC
    rw [mem_centralizerIn]
    intro x
    have happ : (y : G) * (x : G) * (y : G)⁻¹ = (x : G) := by
      have key := MulAut.conjNormal_apply (G := G) (H := P) (y : G) x
      rw [htriv] at key
      simp only [MulAut.one_apply] at key
      exact key.symm
    -- y x y⁻¹ = x rearranges to x y = y x
    have h2 : (y : G) * (x : G) = (x : G) * (y : G) := by
      have h3 := congrArg (fun z => z * (y : G)) happ
      simp only [mul_assoc, inv_mul_cancel, mul_one] at h3
      exact h3
    exact h2.symm
  -- its order divides 3 and exceeds 1, hence equals 3
  have hyordF3 : (y : F) ^ 3 = 1 := by
    rw [← hyord]
    exact pow_orderOf_eq_one y
  have hy3G : (y : G) ^ 3 = 1 := by
    have htr := congrArg (Subgroup.subtype F) hyordF3
    rw [map_pow, map_one] at htr
    exact htr
  set φ := MulAut.conjNormal (G := G) (H := P) (y : G) with hφdef
  have hφpow : φ ^ 3 = 1 := by
    rw [← map_pow, hy3G, map_one]
  have hordφdvd : orderOf φ ∣ 3 := orderOf_dvd_of_pow_eq_one hφpow
  have hordφ : orderOf φ = 3 := by
    rcases (Nat.Prime.eq_one_or_self_of_dvd h3prime _ hordφdvd) with h | h
    · exfalso
      rw [orderOf_eq_one_iff] at h
      exact hconjNT h
    · exact h
  -- Lagrange: 3 divides the automorphism count
  have h3dvdAut : 3 ∣ Nat.card (MulAut P) := by
    have hdvd := orderOf_dvd_card (G := MulAut P) (x := φ)
    rw [hordφ] at hdvd
    rw [Nat.card_eq_fintype_card]
    exact hdvd
  -- the cardinality is the totient of p^a
  have hcardAut : Nat.card (MulAut P) = Nat.totient (Nat.card P) :=
    IsCyclic.card_mulAut P
  have htot : Nat.totient (Nat.card P) = p ^ (a - 1) * (p - 1) := by
    rw [hcardP]
    exact Nat.totient_prime_pow hp ha
  rw [hcardAut, htot] at h3dvdAut
  exact hlm_three_dvd_pred_of_prime_pow hp hp3 ha h3dvdAut

end PsiQ2
