import PsiQ2.General.HLMPropositionD

/-!
# The structural glue at variable `q` (gt-brief-05, WS3)

The brief-03 glue re-proved at general smallest prime, exactly the
extraction's *mutatis mutandis* — new variable-`q` lemmas alongside the
frozen `q = 3` declarations, which are untouched:

1. `sylow_genPrime_nonnormal_forces_coprime_action` — the
   complement-normalisation chain: at exact division by `q`, non-normality
   of the Sylow `q`-subgroup forces the centralizer-in-`F` of `P` to have
   no `q`-torsion;
2. `hlm_dvd_pred_of_prime_pow`, `hlm_modular_deduction_q` — the modular
   deduction: a nontrivial order-`q` automorphism of the cyclic prime-power
   `P` forces `q ∣ p − 1`;
3. `hlm_quotient_shape_q` — exact division descends to the quotient: the
   quotient inherits oddness, smallest prime divisor `q`, exact division,
   and divisibility by `q` — one of the two load-bearing uses of exact
   division, keeping the induction inside the theorem's class.
-/

namespace PsiQ2

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

/-- **The complement-normalisation chain at variable smallest prime `q`** —
the `sylow_minFac_nonnormal_forces_coprime_action` chain of
`HLMStructuralGlue.lean` re-proved at general smallest prime, exactly the
extraction's *mutatis mutandis*.  In the semidirect decomposition with
cyclic complement at exact division by `q`, if the Sylow `q`-subgroup is
not normal, the centralizer-in-`F` of `P` has no `q`-torsion. -/
theorem sylow_genPrime_nonnormal_forces_coprime_action {G : Type u} [Group G] [Fintype G]
    {P F : Subgroup G} [IsCyclic F] (hcomp : Subgroup.IsComplement' P F)
    {q : ℕ} (hq : q.Prime)
    (hqG : q ∣ Fintype.card G) (hexact : ¬ q ^ 2 ∣ Fintype.card G)
    (C : Sylow q G) (hCnn : ¬ (C : Subgroup G).Normal) :
    ¬ q ∣ Fintype.card (centralizerIn P F) := by
  classical
  haveI : Fact q.Prime := ⟨hq⟩
  intro hqdvd
  -- Cauchy: an order-q element of the centralizer
  obtain ⟨z, hzord⟩ := exists_prime_orderOf_dvd_card q hqdvd
  -- the doubly-coerced element of G
  set x : G := z.1.1 with hx
  have hxord : orderOf x = q := by
    have h1 : orderOf (z.1 : G) = orderOf z.1 := Subgroup.orderOf_coe z.1
    have h2 : orderOf z.1 = orderOf z := Subgroup.orderOf_coe z
    rw [hx]
    exact h1.trans (h2.trans hzord)
  have hxF : x ∈ F := z.1.2
  have hxcent : ∀ y ∈ P, y * x = x * y := by
    intro y hy
    have hzmem : z.1 ∈ centralizerIn P F := z.2
    exact (mem_centralizerIn.mp hzmem) ⟨y, hy⟩
  -- x is central in G
  have hxcenter : x ∈ Subgroup.center G :=
    hlm_central_of_complement_centralize hcomp hxF hxcent
  have hDle : Subgroup.zpowers x ≤ Subgroup.center G :=
    (Subgroup.zpowers_le).mpr hxcenter
  have hDnormal : (Subgroup.zpowers x).Normal :=
    Subgroup.normal_of_le_center hDle
  have hDcard : Nat.card (Subgroup.zpowers x) = q := by
    rw [Nat.card_zpowers x, hxord]
  -- exact division: the factorization at q is exactly 1
  have hfact1 : (Nat.card G).factorization q = 1 := by
    have hn0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
    have hupper : (Nat.card G).factorization q < 2 := by
      by_contra h
      push_neg at h
      have hdvdq2 : q ^ 2 ∣ Nat.card G :=
        (hq.pow_dvd_iff_le_factorization hn0).mpr h
      have hdvdq2' : q ^ 2 ∣ Fintype.card G := by
        rwa [Nat.card_eq_fintype_card] at hdvdq2
      exact hexact hdvdq2'
    have hlower : 1 ≤ (Nat.card G).factorization q := by
      have hdvdq : q ∣ Nat.card G := by
        rwa [Nat.card_eq_fintype_card]
      exact (hq.pow_dvd_iff_le_factorization hn0).mp (by simpa using hdvdq)
    omega
  -- D is a normal q-subgroup of order q, hence contained in the Sylow C
  have hDpgroup : IsPGroup q (Subgroup.zpowers x) :=
    IsPGroup.of_card ((hDcard).trans (pow_one q).symm)
  have hDle_C : Subgroup.zpowers x ≤ (C : Subgroup G) :=
    hDpgroup.le_sylow_of_normal C
  have hcardC : Nat.card (C : Subgroup G) = q := by
    have h := C.card_eq_multiplicity
    rw [hfact1, pow_one] at h
    exact h
  have hDeqC : Subgroup.zpowers x = (C : Subgroup G) := by
    apply Subgroup.eq_of_le_of_card_ge hDle_C
    rw [hcardC, hDcard]
  have hCnormal : (C : Subgroup G).Normal := by
    rw [← hDeqC]
    exact hDnormal
  exact hCnn hCnormal

/-- The arithmetic core of the modular deduction at variable `q`: if
`q ∣ p^(a−1)·(p−1)` for primes `p ≠ q`, then `q ∣ p − 1`. -/
theorem hlm_dvd_pred_of_prime_pow {p q a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (ha : 0 < a) (hqdvd : q ∣ p ^ (a - 1) * (p - 1)) : q ∣ p - 1 := by
  rcases (hq.dvd_mul.mp hqdvd) with h | h
  · exfalso
    have hqdvd_p : q ∣ p := hq.dvd_of_dvd_pow h
    have heq : p = q := (hp.dvd_iff_eq (Nat.Prime.ne_one hq)).mp hqdvd_p
    exact hpq heq
  · exact h

/-- **The modular deduction at variable `q`** — the `ZMod (p₂^a)` units
machinery of `hlm_modular_deduction` generalized: in the semidirect context
with cyclic `P` of prime-power order and cyclic complement, if `q ∣ |F|` but
the centralizer has no `q`-torsion, then `q ∣ p − 1`. -/
theorem hlm_modular_deduction_q {G : Type u} [Group G] [Fintype G]
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (ha : 0 < a)
    (hcardP : Nat.card P = p ^ a)
    (hFq : q ∣ Fintype.card F)
    (hcent : ¬ q ∣ Fintype.card (centralizerIn P F)) :
    q ∣ p - 1 := by
  classical
  haveI : Fact q.Prime := ⟨hq⟩
  -- Cauchy: an order-q element of the complement
  obtain ⟨y, hyord⟩ := exists_prime_orderOf_dvd_card q hFq
  -- it does not centralize P
  have hyNC : y ∉ centralizerIn P F := by
    intro hy
    have hqdvdC : q ∣ Fintype.card (centralizerIn P F) := by
      have hord : orderOf (⟨y, hy⟩ : centralizerIn P F) = q :=
        (Subgroup.orderOf_coe _).symm.trans hyord
      have hdvd := orderOf_dvd_card (G := centralizerIn P F) (x := ⟨y, hy⟩)
      rw [hord] at hdvd
      exact hdvd
    exact hcent hqdvdC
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
    have h2 : (y : G) * (x : G) = (x : G) * (y : G) := by
      have h3 := congrArg (fun z => z * (y : G)) happ
      simp only [mul_assoc, inv_mul_cancel, mul_one] at h3
      exact h3
    exact h2.symm
  -- its order divides q and exceeds 1, hence equals q
  have hyordFq : (y : F) ^ q = 1 := by
    rw [← hyord]
    exact pow_orderOf_eq_one y
  have hyqG : (y : G) ^ q = 1 := by
    have htr := congrArg (Subgroup.subtype F) hyordFq
    rw [map_pow, map_one] at htr
    exact htr
  set φ := MulAut.conjNormal (G := G) (H := P) (y : G) with hφdef
  have hφpow : φ ^ q = 1 := by
    rw [← map_pow, hyqG, map_one]
  have hordφdvd : orderOf φ ∣ q := orderOf_dvd_of_pow_eq_one hφpow
  have hordφ : orderOf φ = q := by
    rcases (Nat.Prime.eq_one_or_self_of_dvd hq _ hordφdvd) with h | h
    · exfalso
      rw [orderOf_eq_one_iff] at h
      exact hconjNT h
    · exact h
  -- Lagrange: q divides the automorphism count
  have hqdvdAut : q ∣ Nat.card (MulAut P) := by
    have hdvd := orderOf_dvd_card (G := MulAut P) (x := φ)
    rw [hordφ] at hdvd
    rw [Nat.card_eq_fintype_card]
    exact hdvd
  have hcardAut : Nat.card (MulAut P) = Nat.totient (Nat.card P) :=
    IsCyclic.card_mulAut P
  have htot : Nat.totient (Nat.card P) = p ^ (a - 1) * (p - 1) := by
    rw [hcardP]
    exact Nat.totient_prime_pow hp ha
  rw [hcardAut, htot] at hqdvdAut
  exact hlm_dvd_pred_of_prime_pow hp hq hpq ha hqdvdAut

/-- Exact division by `q` descends to the quotient by a normal Sylow subgroup
of a larger prime: the quotient still has smallest prime divisor `q`, exactly
one factor of `q`, odd order, and `q` divides it — the variable-`q` form of
`hlm_q3_quotient_shape`, one of the two load-bearing uses of exact division. -/
theorem hlm_quotient_shape_q {G : Type*} [Group G] [Fintype G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (P : Sylow p G) [P.Normal]
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hqmin : (Fintype.card G).minFac = q) (hexact : ¬ q ^ 2 ∣ Fintype.card G) :
    ¬ 2 ∣ Fintype.card (G ⧸ (P : Subgroup G)) ∧
    (Fintype.card (G ⧸ (P : Subgroup G))).minFac = q ∧
    ¬ q ^ 2 ∣ Fintype.card (G ⧸ (P : Subgroup G)) ∧
    q ∣ Fintype.card (G ⧸ (P : Subgroup G)) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hcardQdvd : Fintype.card (G ⧸ (P : Subgroup G)) ∣ Fintype.card G := by
    have h := Subgroup.card_quotient_dvd_card (P : Subgroup G)
    repeat rw [Nat.card_eq_fintype_card] at h
    exact h
  have hoddQ : ¬ 2 ∣ Fintype.card (G ⧸ (P : Subgroup G)) := by
    intro h2
    exact hodd (h2.trans hcardQdvd)
  have hexactQ : ¬ q ^ 2 ∣ Fintype.card (G ⧸ (P : Subgroup G)) := by
    intro hq2
    exact hexact (hq2.trans hcardQdvd)
  have hqdvdG : q ∣ Fintype.card G := by
    have hmf := Nat.minFac_dvd (Fintype.card G)
    rw [hqmin] at hmf
    exact hmf
  -- q divides the quotient since it does not divide the prime-power kernel
  have hqdvdQ : q ∣ Fintype.card (G ⧸ (P : Subgroup G)) := by
    have hcardfact : Fintype.card G =
        Fintype.card (G ⧸ (P : Subgroup G)) * Fintype.card (P : Subgroup G) := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (P : Subgroup G)
      repeat rw [Nat.card_eq_fintype_card] at h
      exact h
    rcases hq.dvd_mul.mp (hcardfact ▸ hqdvdG) with h | h
    · exact h
    · exfalso
      have hcardP : Fintype.card (P : Subgroup G) = p ^ ((Nat.card G).factorization p) := by
        have h := P.card_eq_multiplicity
        rw [← h]
        exact Nat.card_eq_fintype_card.symm
      rw [hcardP] at h
      have hqdvdp : q ∣ p := hq.dvd_of_dvd_pow h
      have heq : p = q := (hp.dvd_iff_eq (Nat.Prime.ne_one hq)).mp hqdvdp
      exact hpq heq
  -- minFac of the quotient is q: q divides it, and nothing smaller can
  have hqminQ : (Fintype.card (G ⧸ (P : Subgroup G))).minFac = q := by
    set m := Fintype.card (G ⧸ (P : Subgroup G)) with hm
    have hmq : q ≤ m := Nat.le_of_dvd Fintype.card_pos hqdvdQ
    have hupper : m.minFac ≤ q :=
      Nat.minFac_le_of_dvd hq.two_le hqdvdQ
    have hlower : q ≤ m.minFac := by
      have hm1 : m ≠ 1 := by
        have hq2 : 2 ≤ q := hq.two_le
        omega
      have hmfp : m.minFac.Prime := Nat.minFac_prime hm1
      have hmfdvd : m.minFac ∣ m := Nat.minFac_dvd m
      have hmfG : m.minFac ∣ Fintype.card G := hmfdvd.trans hcardQdvd
      have hge : (Fintype.card G).minFac ≤ m.minFac :=
        Nat.minFac_le_of_dvd hmfp.two_le hmfG
      rw [hqmin] at hge
      exact hge
    exact le_antisymm hupper hlower
  exact ⟨hoddQ, hqminQ, hexactQ, hqdvdQ⟩

end PsiQ2
