import PsiQ2.AAI
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.IndexNormal
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.NumberTheory.Multiplicity

/-!
# HLM Theorem 3.1 infrastructure

This file contains the first part of the formal proof of Herzog, Longobardi
and Maj's Theorem 3.1: the stronger splitting conclusion with a cyclic
complement contained in the given cyclic subgroup of prime index, together
with the arithmetic and class-two power machinery used in the structural
analysis of the Sylow subgroup.

The splitting argument follows the source's use of cyclic Sylow subgroups,
transfer, and induction, repackaged as strong induction on the group order.
The congruence input is the lifting-the-exponent lemma already available in
mathlib.  The later central-factor power calculation is a direct formalization
of the standard class-two collection calculation.
-/

namespace PsiQ2

open Subgroup

lemma isPrimePow_of_minFac_eq_maxPrimeFac {n : ℕ} (hn : n ≠ 1)
    (h : n.minFac = n.maxPrimeFac) : IsPrimePow n := by
  have hn0 : n ≠ 0 := by
    intro hn0
    simp [hn0] at h hn
  let p := n.minFac
  have hpprime : p.Prime := Nat.minFac_prime hn
  have hpminmem : p ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    exact ⟨hpprime, Nat.minFac_dvd n, hn0⟩
  have huniq : ∀ q ∈ n.primeFactors, q = p := by
    intro q hq
    rw [Nat.mem_primeFactors] at hq
    have hqmin : p ≤ q := Nat.minFac_le_of_dvd hq.1.two_le hq.2.1
    have hqmax : q ≤ p := by
      have hqmax' : q ≤ n.maxPrimeFac := Nat.le_maxPrimeFac hn0 hq.1 hq.2.1
      simpa [p, h] using hqmax' 
    exact le_antisymm hqmax hqmin
  have hsingle : n.primeFactors = {p} := by
    exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hpminmem, huniq⟩
  have hcard : n.primeFactors.card = 1 := by simp [hsingle]
  exact isPrimePow_iff_card_primeFactors_eq_one.mpr hcard

lemma isPGroup_of_minFac_eq_maxPrimeFac (G : Type*) [Group G] [Finite G] {p : ℕ}
    (hp : p.Prime) (hmin : (Nat.card G).minFac = p)
    (hmax : (Nat.card G).maxPrimeFac = p) : IsPGroup p G := by
  have hn1 : Nat.card G ≠ 1 := by
    intro h1
    have : (Nat.card G).minFac = 1 := by simp [h1]
    rw [hmin] at this
    exact hp.ne_one this
  have hpp : IsPrimePow (Nat.card G) :=
    isPrimePow_of_minFac_eq_maxPrimeFac hn1 (by rw [hmin, hmax])
  obtain ⟨q, k, hq, hk, hcard⟩ := (isPrimePow_nat_iff _).mp hpp
  have hqmin : q = p := by
    have : (Nat.card G).minFac = q := by
      rw [← hcard]
      exact hq.pow_minFac hk.ne'
    rw [hmin] at this
    exact this.symm
  subst q
  exact IsPGroup.of_card hcard.symm


/-- The Hall `p'`-part of a cyclic subgroup of prime index `p` is a complement
of the Sylow `p`-subgroup.  This is the complement part of HLM Theorem 3.1,
packaged directly inside the given cyclic subgroup. -/
theorem sylow_complement_in_zpowers_of_prime_index
    (G : Type*) [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (P : Sylow p G) (x : G) (hindex : (Subgroup.zpowers x).index = p) :
    ∃ K : Subgroup G, K ≤ Subgroup.zpowers x ∧ IsCyclic K ∧
      Subgroup.IsComplement' (P : Subgroup G) K := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  let n : ℕ := Nat.card G
  let m : ℕ := n / p ^ n.factorization p
  let e : ℕ := orderOf x / m
  let K : Subgroup G := Subgroup.zpowers (x ^ e)
  refine ⟨K, ?_, ?_, ?_⟩
  · exact Subgroup.zpowers_le_of_mem (Subgroup.npow_mem_zpowers x e)
  · exact isCyclic_zpowers _
  · have hcardx_mul : Nat.card (Subgroup.zpowers x) * p = n := by
      rw [← hindex]
      exact Subgroup.card_mul_index _
    have horderx_mul : orderOf x * p = n := by
      rw [← Nat.card_zpowers x]
      exact hcardx_mul
    have horderx : orderOf x = n / p := by
      exact Nat.eq_div_of_mul_eq_right hp.ne_zero (by rw [mul_comm]; exact horderx_mul)
    have hp_dvd_n : p ∣ n := by
      rw [← horderx_mul]
      exact dvd_mul_left p (orderOf x)
    have hn0 : n ≠ 0 := Nat.card_pos.ne'
    have hm_ordx :
        orderOf x / p ^ (orderOf x).factorization p = m := by
      calc
        orderOf x / p ^ (orderOf x).factorization p
            = (n / p) / p ^ (n / p).factorization p := by rw [horderx]
        _ = m := Nat.ordCompl_div_of_dvd hp hp_dvd_n
    have hm_dvd_ordx : m ∣ orderOf x := by
      rw [← hm_ordx]
      exact Nat.ordCompl_dvd (orderOf x) p
    have hmpos : 0 < m := Nat.ordCompl_pos p hn0
    have hm_le_ordx : m ≤ orderOf x := Nat.le_of_dvd (orderOf_pos x) hm_dvd_ordx
    have he0 : e ≠ 0 := (Nat.div_pos hm_le_ordx hmpos).ne'
    have he_dvd : e ∣ orderOf x := by
      change orderOf x / m ∣ orderOf x
      exact Nat.div_dvd_of_dvd hm_dvd_ordx
    have horderc : orderOf (x ^ e) = m := by
      calc
        orderOf (x ^ e) = orderOf x / e := orderOf_pow_of_dvd he0 he_dvd
        _ = m := Nat.div_div_self hm_dvd_ordx (orderOf_pos x).ne'
    have hcardK : Nat.card K = m := by
      dsimp [K]
      rw [Nat.card_zpowers, horderc]
    have hcardP : Nat.card (P : Subgroup G) = p ^ n.factorization p := by
      rw [← P.card_eq_multiplicity]
    have hcardprod : Nat.card (P : Subgroup G) * Nat.card K = n := by
      rw [hcardP, hcardK]
      exact Nat.ordProj_mul_ordCompl_eq_self n p
    have hcop : (Nat.card (P : Subgroup G)).Coprime (Nat.card K) := by
      rw [hcardP, hcardK]
      exact (Nat.coprime_ordCompl hp hn0).pow_left _
    exact Subgroup.isComplement'_of_coprime hcardprod hcop


/-- If `N` is a complement of a Sylow `q`-subgroup and `p ≠ q` is the largest
prime divisor of the ambient group order, then `p` is still the largest prime
divisor of the order of `N`. -/
lemma maxPrimeFac_complement_sylow_eq
    (G : Type*) [Group G] [Finite G] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hmax : (Nat.card G).maxPrimeFac = p)
    {N Q : Subgroup G} (hcomp : N.IsComplement' Q)
    (hQcard : ∃ e : ℕ, Nat.card Q = q ^ e) :
    (Nat.card N).maxPrimeFac = p := by
  classical
  have hprod : Nat.card N * Nat.card Q = Nat.card G := hcomp.card_mul_card
  have hN_dvd_G : Nat.card N ∣ Nat.card G := ⟨Nat.card Q, hprod.symm⟩
  have hn0G : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hpdvdG : p ∣ Nat.card G := by
    rw [← hmax]
    exact Nat.maxPrimeFac_dvd
  have hpnotdvdQ : ¬ p ∣ Nat.card Q := by
    obtain ⟨e, hQe⟩ := hQcard
    intro hdiv
    rw [hQe] at hdiv
    have hpqdiv : p ∣ q := hp.dvd_of_dvd_pow hdiv
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpqdiv)
  have hpdvdN : p ∣ Nat.card N := by
    have hdivprod : p ∣ Nat.card N * Nat.card Q := hprod ▸ hpdvdG
    exact (hp.dvd_mul.mp hdivprod).resolve_right hpnotdvdQ
  have hN0 : Nat.card N ≠ 0 := Nat.card_pos.ne'
  have hN1 : 1 < Nat.card N := hp.one_lt.trans_le (Nat.le_of_dvd Nat.card_pos hpdvdN)
  have hupper : (Nat.card N).maxPrimeFac ≤ p := by
    rw [Nat.maxPrimeFac_le_iff hN1]
    intro r hr hrdvdN
    have hrdvdG : r ∣ Nat.card G := hrdvdN.trans hN_dvd_G
    have hrle : r ≤ (Nat.card G).maxPrimeFac := Nat.le_maxPrimeFac hn0G hr hrdvdG
    rw [hmax] at hrle
    exact hrle
  have hlower : p ≤ (Nat.card N).maxPrimeFac := Nat.le_maxPrimeFac hN0 hp hpdvdN
  exact le_antisymm hupper hlower


/-- A Sylow `r`-subgroup of a complement `N` of a Sylow `q`-subgroup remains a
Sylow `r`-subgroup of the ambient group after inclusion, provided `r ≠ q`. -/
lemma sylow_map_subtype_of_complement
    (G : Type*) [Group G] [Finite G] {q r : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hrq : r ≠ q)
    {N Q : Subgroup G} (hcomp : N.IsComplement' Q)
    (hQcard : ∃ e : ℕ, Nat.card Q = q ^ e)
    (R : Sylow r N) :
    ∃ R' : Sylow r G, (R' : Subgroup G) = (R : Subgroup N).map N.subtype := by
  classical
  haveI : Fact r.Prime := ⟨hr⟩
  have hNindex : N.index = Nat.card Q := hcomp.symm.index_eq_card
  have hrnotdvdNindex : ¬ r ∣ N.index := by
    rw [hNindex]
    obtain ⟨e, hQe⟩ := hQcard
    rw [hQe]
    intro hdiv
    have hrdvdq : r ∣ q := hr.dvd_of_dvd_pow hdiv
    exact hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp hrdvdq)
  have hrnotdvdmap : ¬ r ∣ ((R : Subgroup N).map N.subtype).index := by
    rw [Subgroup.index_map_subtype]
    exact hr.not_dvd_mul R.not_dvd_index hrnotdvdNindex
  exact ⟨(R.isPGroup.map N.subtype).toSylow hrnotdvdmap, rfl⟩


/-- Sylow-tower consequence of Burnside's transfer theorem: if `p` is the
largest prime divisor of `|G|` and every Sylow subgroup for every smaller prime
is cyclic, then the Sylow `p`-subgroup is normal.  This is the induction hidden
in the splitting part of HLM Theorem 3.1. -/
theorem exists_normal_sylow_of_cyclic_smaller_sylow
    (G : Type u) [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (hmax : (Nat.card G).maxPrimeFac = p)
    (hcyc : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q < p →
      ∀ Q : Sylow q G, IsCyclic Q) :
    ∃ P : Sylow p G, (P : Subgroup G).Normal := by
  classical
  have key : ∀ n : ℕ, ∀ {H : Type u} [Group H] [Fintype H], Nat.card H = n →
      (Nat.card H).maxPrimeFac = p →
      (∀ q : ℕ, q.Prime → q ∣ Nat.card H → q < p → ∀ Q : Sylow q H, IsCyclic Q) →
      ∃ P : Sylow p H, (P : Subgroup H).Normal := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H hgr hfin hcard hmaxH hcycH
      let q0 : ℕ := (Nat.card H).minFac
      have hq0def : (Nat.card H).minFac = q0 := rfl
      by_cases hq0p : q0 = p
      · let P : Sylow p H := default
        refine ⟨P, ?_⟩
        have hpG : IsPGroup p H := isPGroup_of_minFac_eq_maxPrimeFac H hp hq0p hmaxH
        have htoppg : IsPGroup p (⊤ : Subgroup H) := hpG.to_subgroup ⊤
        have heq : (P : Subgroup H) = ⊤ := (P.maximal_isPGroup.eq_of_ge htoppg le_top).symm
        rw [heq]
        infer_instance
      · have hn1 : Nat.card H ≠ 1 := by
          intro h1
          have hm : (Nat.card H).maxPrimeFac = 1 := by
            rw [h1]
            exact Nat.maxPrimeFac_one
          rw [hmaxH] at hm
          exact hp.ne_one hm
        have hqprime : q0.Prime := Nat.minFac_prime hn1
        have hqdvd : q0 ∣ Nat.card H := Nat.minFac_dvd _
        have hqle : q0 ≤ p := by
          have hqle' : q0 ≤ (Nat.card H).maxPrimeFac :=
            Nat.le_maxPrimeFac Nat.card_pos.ne' hqprime hqdvd
          rwa [hmaxH] at hqle'
        have hqlt : q0 < p := lt_of_le_of_ne hqle hq0p
        haveI : Fact q0.Prime := ⟨hqprime⟩
        let Q : Sylow q0 H := default
        have hQcyc : IsCyclic Q := hcycH q0 hqprime hqdvd hqlt Q
        have hcent := hQcyc.normalizer_le_centralizer hq0def
        let N : Subgroup H := (MonoidHom.transferSylow Q hcent).ker
        have hcompNQ : N.IsComplement' (Q : Subgroup H) := hQcyc.isComplement' hq0def
        have hQcard : ∃ e : ℕ, Nat.card Q = q0 ^ e := Q.isPGroup.exists_card_eq
        have hQgtF : 1 < Fintype.card Q := one_lt_card_sylow_of_dvd hqprime hqdvd Q
        have hQgt : 1 < Nat.card Q := by
          simpa [Nat.card_eq_fintype_card] using hQgtF
        have hNlt : Nat.card N < Nat.card H := by
          calc Nat.card N < Nat.card N * Nat.card Q :=
                lt_mul_of_one_lt_right Nat.card_pos hQgt
            _ = Nat.card H := hcompNQ.card_mul_card
        have hpq : p ≠ q0 := (ne_of_lt hqlt).symm
        have hmaxN : (Nat.card N).maxPrimeFac = p :=
          maxPrimeFac_complement_sylow_eq H hp hqprime hpq hmaxH hcompNQ hQcard
        have hN_dvd_H : Nat.card N ∣ Nat.card H :=
          ⟨Nat.card Q, hcompNQ.card_mul_card.symm⟩
        have hqnotdvdN : ¬ q0 ∣ Nat.card N := by
          rw [← hcompNQ.index_eq_card]
          exact Q.not_dvd_index
        have hcycN : ∀ r : ℕ, r.Prime → r ∣ Nat.card N → r < p →
            ∀ R : Sylow r N, IsCyclic R := by
          intro r hr hrdvdN hrlt R
          have hrq : r ≠ q0 := by
            intro hreq
            rw [hreq] at hrdvdN
            exact hqnotdvdN hrdvdN
          obtain ⟨R', hR'coe⟩ :=
            sylow_map_subtype_of_complement H hqprime hr hrq hcompNQ hQcard R
          have hrdvdH : r ∣ Nat.card H := hrdvdN.trans hN_dvd_H
          have hcycR' : IsCyclic R' := hcycH r hr hrdvdH hrlt R'
          have hcycmap : IsCyclic ((R : Subgroup N).map N.subtype) := by
            rw [← hR'coe]
            exact hcycR'
          exact (Subgroup.equivMapOfInjective (R : Subgroup N) N.subtype
            N.subtype_injective).isCyclic.mpr hcycmap
        have hNltn : Nat.card N < n := by
          rw [← hcard]
          exact hNlt
        obtain ⟨Pn, hPn⟩ := ih (Nat.card N) hNltn rfl hmaxN hcycN
        obtain ⟨P0, hP0coe⟩ :=
          sylow_map_subtype_of_complement H hqprime hp hpq hcompNQ hQcard Pn
        haveI hNnormal : N.Normal := by
          dsimp [N]
          infer_instance
        haveI : Fact p.Prime := ⟨hp⟩
        haveI hchar : (Pn : Subgroup N).Characteristic :=
          Sylow.characteristic_of_normal Pn hPn
        have hmapnormal : ((Pn : Subgroup N).map N.subtype).Normal :=
          ConjAct.normal_of_characteristic_of_normal
        refine ⟨P0, ?_⟩
        rw [hP0coe]
        exact hmapnormal
  exact key (Nat.card G) rfl hmax hcyc


/-- Uniqueness formulation of the preceding Sylow-tower theorem. -/
theorem sylow_normal_of_cyclic_smaller_sylow
    (G : Type u) [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (hmax : (Nat.card G).maxPrimeFac = p)
    (hcyc : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q < p →
      ∀ Q : Sylow q G, IsCyclic Q)
    (P : Sylow p G) : (P : Subgroup G).Normal := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P0, hP0⟩ := exists_normal_sylow_of_cyclic_smaller_sylow G hp hmax hcyc
  haveI := Sylow.unique_of_normal P0 hP0
  have heq : P = P0 := Subsingleton.elim P P0
  rw [heq]
  exact hP0


/-- If one Sylow subgroup is cyclic, all of them are, since Sylow subgroups are
conjugate. -/
lemma isCyclic_sylow_of_exists_cyclic
    (G : Type*) [Group G] [Finite G] {q : ℕ} (hq : q.Prime)
    {Q0 : Sylow q G} (h0 : IsCyclic Q0) :
    ∀ Q : Sylow q G, IsCyclic Q := by
  classical
  haveI : Fact q.Prime := ⟨hq⟩
  intro Q
  exact ((Q0.equiv Q).isCyclic.mp h0)

/-- **HLM Theorem 3.1, splitting part.**  The normal Sylow `p`-subgroup has a
cyclic complement contained in the originally given cyclic subgroup of prime
index. -/
theorem thm31_split
    (G : Type u) [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (hmax : (Nat.card G).maxPrimeFac = p)
    (x : G) (hindex : (Subgroup.zpowers x).index = p) :
    ∃ P : Sylow p G, ∃ K : Subgroup G,
      (P : Subgroup G).Normal ∧ Subgroup.IsComplement' (P : Subgroup G) K ∧
      IsCyclic K ∧ K ≤ Subgroup.zpowers x := by
  classical
  have hcyc : ∀ q : ℕ, q.Prime → q ∣ Nat.card G → q < p →
      ∀ Q : Sylow q G, IsCyclic Q := by
    intro q hq hqdvd hqlt Q
    have hnot : ¬ q ∣ (Subgroup.zpowers x).index := by
      rw [hindex]
      intro hdiv
      have hqeqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv
      exact (ne_of_lt hqlt) hqeqp
    obtain ⟨Q0, -, hQ0cyc⟩ := exists_cyclic_sylow_le_zpowers (G := G) hq x hnot
    exact isCyclic_sylow_of_exists_cyclic G hq hQ0cyc Q
  obtain ⟨P, hPnormal⟩ := exists_normal_sylow_of_cyclic_smaller_sylow G hp hmax hcyc
  obtain ⟨K, hKX, hKcyc, hcomp⟩ := sylow_complement_in_zpowers_of_prime_index G hp P x hindex
  exact ⟨P, K, hPnormal, hcomp, hKcyc, hKX⟩


/-- A congruence consequence of the lifting-the-exponent lemma: for odd `p`,
a `p`-th root of unity modulo `p^e` is already congruent to `1` modulo
`p^(e-1)`. -/
lemma modEq_one_prime_pow_pred_of_pow_prime_modEq_one
    {p e s : ℕ} (hp : p.Prime) (hpodd : Odd p) (he : 2 ≤ e)
    (h : s ^ p ≡ 1 [MOD p ^ e]) :
    s ≡ 1 [MOD p ^ (e - 1)] := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hep : p ∣ p ^ e := dvd_pow_self p (by omega)
  have hmodp : s ^ p ≡ 1 [MOD p] := h.of_dvd hep
  have hzpow : (s : ZMod p) ^ p = 1 := by
    have hc : ((s ^ p : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff (s ^ p) 1 p).mpr hmodp
    simpa using hc
  have hs1z : (s : ZMod p) = 1 := by
    calc (s : ZMod p) = (s : ZMod p) ^ p := (ZMod.pow_card _).symm
      _ = 1 := hzpow
  have hs1mod : s ≡ 1 [MOD p] :=
    (ZMod.natCast_eq_natCast_iff s 1 p).mp (by simpa using hs1z)
  have hsne0 : s ≠ 0 := by
    intro hs0
    rw [hs0] at hs1z
    exact (zero_ne_one : (0 : ZMod p) ≠ 1) (by simpa using hs1z)
  by_cases hsone : s = 1
  · rw [hsone]
  · have hsgt1 : 1 < s := by omega
    have h1les : 1 ≤ s := hsgt1.le
    have hpdivs : p ∣ s - 1 := (Nat.modEq_iff_dvd' h1les).mp hs1mod.symm
    have hpnots : ¬ p ∣ s := by
      intro hps
      have hp1 : p ∣ 1 := by
        have hd := Nat.dvd_sub hps hpdivs
        have hseq : s - (s - 1) = 1 := by omega
        rwa [hseq] at hd
      exact hp.ne_one (Nat.dvd_one.mp hp1)
    have hspgt1 : 1 < s ^ p := Nat.one_lt_pow hp.pos.ne' hsgt1
    have hpe_dvd : p ^ e ∣ s ^ p - 1 :=
      (Nat.modEq_iff_dvd' hspgt1.le).mp h.symm
    have hsp1ne : s ^ p - 1 ≠ 0 := by omega
    have hle_e : e ≤ multiplicity p (s ^ p - 1) :=
      (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hsp1ne).mp hpe_dvd
    have hlte : multiplicity p (s ^ p - 1) = multiplicity p (s - 1) + 1 := by
      have h := Nat.multiplicity_pow_sub_pow (x := s) (y := 1) hpodd hsgt1 hpdivs hpnots hp.pos.ne'
      simpa [Nat.Prime.multiplicity_self] using h
    have hsubne : s - 1 ≠ 0 := by omega
    have hle_pred : e - 1 ≤ multiplicity p (s - 1) := by omega
    have hpred_dvd : p ^ (e - 1) ∣ s - 1 :=
      (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hsubne).mpr hle_pred
    exact ((Nat.modEq_iff_dvd' h1les).mpr hpred_dvd).symm


/-- Iterating an automorphism whose value on `a` is a power of `a`. -/
lemma mulAut_pow_apply_eq_pow
    {A : Type*} [Group A] (φ : MulAut A) (a : A) (s n : ℕ)
    (h : φ a = a ^ s) :
    (φ ^ n) a = a ^ (s ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, MulAut.mul_apply, h, map_pow, ih, ← pow_mul, ← pow_succ]

/-- If an automorphism exponent has order a power of an odd prime and its
`p`-th power fixes a cyclic generator, the exponent is congruent to `1` one
power of `p` lower than the order. -/
lemma modEq_one_prime_pow_pred_of_mulAut
    {A : Type*} [Group A] {p e s : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (he : 2 ≤ e) (φ : MulAut A) (a : A)
    (hord : orderOf a = p ^ e)
    (hpow : (φ ^ p) a = a)
    (hφ : φ a = a ^ s) :
    s ≡ 1 [MOD p ^ (e - 1)] := by
  have hiter := mulAut_pow_apply_eq_pow φ a s p hφ
  have hpoweq : a ^ (s ^ p) = a ^ 1 := by
    rw [← hiter]
    simpa using hpow
  have hmodeq_order : s ^ p ≡ 1 [MOD orderOf a] := by
    exact (pow_eq_pow_iff_modEq (x := a) (m := 1) (n := s ^ p)).mp hpoweq
  rw [hord] at hmodeq_order
  exact modEq_one_prime_pow_pred_of_pow_prime_modEq_one hp hpodd he hmodeq_order


/-- The cyclotomic sum attached to an automorphism exponent cannot vanish to
the full `p^e` level when the exponent is congruent to `1` modulo `p^(e-1)`.
This is the numerical input ruling out the inverse-exponent modular case. -/
lemma not_prime_pow_dvd_cyclotomic_sum_of_modEq_one
    {p e s : ℕ} (hp : p.Prime) (hpodd : Odd p) (he : 2 ≤ e)
    (hsnotp : ¬ p ∣ s)
    (hcong : s ≡ 1 [MOD p ^ (e - 1)]) :
    ¬ p ^ e ∣ ∑ i ∈ Finset.range p, s ^ i := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hsne0 : s ≠ 0 := by
    intro hs0
    exact hsnotp (hs0 ▸ dvd_zero p)
  by_cases hsone : s = 1
  · intro hdvd
    have hsum : (∑ i ∈ Finset.range p, s ^ i) = p := by
      rw [hsone]
      simp
    rw [hsum] at hdvd
    have hp2le : p ^ 2 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    have hpelep : p ^ e ≤ p := Nat.le_of_dvd hp.pos hdvd
    have hp2lep : p ^ 2 ≤ p := hp2le.trans hpelep
    have hpple : p * p ≤ p * 1 := by
      simpa [pow_two] using hp2lep
    have hp_le_one : p ≤ 1 := Nat.le_of_mul_le_mul_left hpple hp.pos
    exact (not_le_of_gt hp.one_lt) hp_le_one
  · have hsgt1 : 1 < s := by omega
    have h1les : 1 ≤ s := hsgt1.le
    have he1pos : 0 < e - 1 := by omega
    have hpmod : p ∣ p ^ (e - 1) := dvd_pow_self p he1pos.ne'
    have hs1modp : s ≡ 1 [MOD p] := hcong.of_dvd hpmod
    have hpdivs : p ∣ s - 1 := (Nat.modEq_iff_dvd' h1les).mp hs1modp.symm
    intro hCdvd
    let C : ℕ := ∑ i ∈ Finset.range p, s ^ i
    have hCne : C ≠ 0 := by
      have h0mem : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
      have hle1 : s ^ 0 ≤ C := Finset.single_le_sum (fun _ _ => Nat.zero_le _) h0mem
      simp at hle1
      omega
    have hs1ne : s - 1 ≠ 0 := by omega
    have hgeom : C * (s - 1) = s ^ p - 1 := by
      dsimp [C]
      exact geom_sum_mul_of_one_le h1les p
    have hprodval : multiplicity p (s ^ p - 1) =
        multiplicity p (s - 1) + multiplicity p C := by
      have h := Nat.multiplicity_mul (p := p) hs1ne hCne
      rwa [mul_comm, hgeom] at h
    have hspgt1 : 1 < s ^ p := Nat.one_lt_pow hp.pos.ne' hsgt1
    have hsp1ne : s ^ p - 1 ≠ 0 := by omega
    have hlte : multiplicity p (s ^ p - 1) = multiplicity p (s - 1) + 1 := by
      have h := Nat.multiplicity_pow_sub_pow (x := s) (y := 1) hpodd hsgt1 hpdivs hsnotp hp.pos.ne'
      simpa [Nat.Prime.multiplicity_self] using h
    have hmCge : e ≤ multiplicity p C :=
      (Nat.pow_dvd_iff_le_multiplicity hp.ne_one hCne).mp hCdvd
    omega


/-- Auxiliary commutation relation in a class-two calculation. -/
lemma pow_mul_eq_central_factor_aux
    {M : Type*} [Group M] {c d v : M}
    (hv : ∀ z : M, Commute v z)
    (hdc : d * c = v * c * d) (n : ℕ) :
    d ^ n * c = v ^ n * c * d ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      calc d ^ (n + 1) * c = d ^ n * d * c := by rw [pow_succ]
        _ = d ^ n * (d * c) := by group
        _ = d ^ n * (v * c * d) := by rw [hdc]
        _ = (d ^ n * v) * (c * d) := by group
        _ = (v * d ^ n) * (c * d) := by rw [← (hv (d ^ n)).eq]
        _ = v * (d ^ n * c) * d := by group
        _ = v * (v ^ n * c * d ^ n) * d := by rw [ih]
        _ = v ^ (n + 1) * c * d ^ (n + 1) := by group


/-- A power of a product in the presence of a central commutator factor. -/
lemma pow_mul_eq_central_factor
    {M : Type*} [Group M] {c d v : M}
    (hv : ∀ z : M, Commute v z)
    (hdc : d * c = v * c * d) (n : ℕ) :
    (c * d) ^ n = v ^ (n.choose 2) * c ^ n * d ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have haux := pow_mul_eq_central_factor_aux (c := c) (d := d) (v := v) hv hdc n
      have hccomm : Commute (c ^ n) (v ^ n) :=
        ((hv c).symm.pow_right n).pow_left n
      have hchoose : (n + 1).choose 2 = n.choose 2 + n := by
        rw [Nat.choose_succ_succ]
        simp
        omega
      calc (c * d) ^ (n + 1) = (c * d) ^ n * (c * d) := by rw [pow_succ]
        _ = (v ^ (n.choose 2) * c ^ n * d ^ n) * (c * d) := by rw [ih]
        _ = v ^ (n.choose 2) * c ^ n * (d ^ n * c) * d := by group
        _ = v ^ (n.choose 2) * c ^ n * (v ^ n * c * d ^ n) * d := by rw [haux]
        _ = v ^ (n.choose 2) * (c ^ n * v ^ n) * c * d ^ n * d := by group
        _ = v ^ (n.choose 2) * (v ^ n * c ^ n) * c * d ^ n * d := by rw [hccomm.eq]
        _ = v ^ (n.choose 2 + n) * c ^ (n + 1) * d ^ (n + 1) := by group
        _ = v ^ ((n + 1).choose 2) * c ^ (n + 1) * d ^ (n + 1) := by rw [← hchoose]


/-- At an odd prime exponent, the central commutator correction vanishes. -/
lemma pow_mul_eq_mul_pow_of_central_factor_prime
    {M : Type*} [Group M] {c d v : M} {p : ℕ}
    (hp : p.Prime) (hpodd : Odd p)
    (hv : ∀ z : M, Commute v z)
    (hvp : v ^ p = 1)
    (hdc : d * c = v * c * d) :
    (c * d) ^ p = c ^ p * d ^ p := by
  have hp2 : 2 < p := by
    have hpne2 : p ≠ 2 := by
      intro h2
      rw [h2] at hpodd
      exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr (dvd_refl 2)) hpodd
    have hpge2 := hp.two_le
    omega
  have hpdvd : p ∣ p.choose 2 :=
    hp.dvd_choose_self (by omega) hp2
  obtain ⟨m, hm⟩ := hpdvd
  have hvchoose : v ^ (p.choose 2) = 1 := by
    rw [hm, pow_mul, hvp, one_pow]
  have h := pow_mul_eq_central_factor (c := c) (d := d) (v := v) hv hdc p
  rw [hvchoose, one_mul] at h
  exact h


/-- A prime-index subgroup of a `p`-group for the same prime is normal. -/
lemma normal_of_prime_index_in_pgroup
    {H : Type*} [Group H] [Fintype H] {p : ℕ} (hp : p.Prime)
    (hpH : IsPGroup p H) (A : Subgroup H) (hAindex : A.index = p) :
    A.Normal := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hcard⟩ := IsPGroup.iff_card.mp hpH
  have hn : n ≠ 0 := by
    intro hn0
    have hcm : Nat.card A * p = Nat.card H := by
      rw [← hAindex]
      exact Subgroup.card_mul_index A
    have hp_le : p ≤ Nat.card A * p := Nat.le_mul_of_pos_left p Nat.card_pos
    rw [hcard, hn0, pow_zero] at hcm
    have : p ≤ 1 := hp_le.trans_eq hcm
    exact (not_le_of_gt hp.one_lt) this
  have hmin : (Nat.card H).minFac = p := by
    rw [hcard]
    exact hp.pow_minFac hn
  exact Subgroup.normal_of_index_eq_minFac_card (by rw [hAindex, hmin])

/-- A subgroup of prime index is proper, so there is an element outside it. -/
lemma exists_not_mem_of_prime_index
    {H : Type*} [Group H] {p : ℕ} (hp : p.Prime)
    (A : Subgroup H) (hAindex : A.index = p) :
    ∃ g : H, g ∉ A := by
  classical
  have hne : A ≠ ⊤ := by
    intro htop
    have h1 : A.index = 1 := by simp [htop]
    exact hp.ne_one (hAindex.symm.trans h1)
  by_contra hno
  push_neg at hno
  exact hne ((A.eq_top_iff').mpr hno)

/-- A maximal cyclic subgroup and one outside element generate the ambient
group when the subgroup has prime index. -/
lemma sup_zpowers_eq_top_of_prime_index
    {H : Type*} [Group H] {p : ℕ} (hp : p.Prime)
    (A : Subgroup H) (hAindex : A.index = p) {c : H} (hc : c ∉ A) :
    A ⊔ Subgroup.zpowers c = ⊤ := by
  classical
  have hcoatom : IsCoatom A := Subgroup.isCoatom_of_index_prime (hAindex ▸ hp)
  have hmem : c ∈ A ⊔ Subgroup.zpowers c := mem_sup_right (Subgroup.mem_zpowers c)
  rcases hcoatom.le_iff.mp le_sup_left with htop | hsame
  · exact htop
  · exact False.elim (hc (hsame ▸ hmem))


/-- Cardinal exponent form for a prime-index subgroup of a noncommutative
`p`-group. -/
lemma exists_card_pow_of_prime_index_in_noncommutative_pgroup
    {H : Type*} [Group H] [Fintype H] {p : ℕ} (hp : p.Prime)
    (hpH : IsPGroup p H) (A : Subgroup H) (hAindex : A.index = p)
    (hnab : ¬ IsMulCommutative H) :
    ∃ e : ℕ, 2 ≤ e ∧ Nat.card A = p ^ e ∧ Nat.card H = p ^ (e + 1) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hcardH0⟩ := IsPGroup.iff_card.mp hpH
  have hcm : Nat.card A * p = Nat.card H := by
    rw [← hAindex]
    exact Subgroup.card_mul_index A
  have hdvd : Nat.card A ∣ p ^ n := by
    use p
    exact hcardH0.symm.trans hcm.symm
  obtain ⟨e, -, hcardA⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hcardH : Nat.card H = p ^ (e + 1) := by
    rw [← hcm, hcardA, pow_succ]
  have he : 2 ≤ e := by
    by_contra hnot
    have hele : e ≤ 1 := by omega
    interval_cases e
    · have hcardprime : Nat.card H = p := by
        rw [hcardH]
        simp
      have hcyc : IsCyclic H := isCyclic_of_prime_card hcardprime
      letI : CommGroup H := IsCyclic.commGroup (α := H)
      exact hnab inferInstance
    · exact hnab (IsPGroup.isMulCommutative_of_card_eq_prime_sq hcardH)
  exact ⟨e, he, hcardA, hcardH⟩


/-- Conjugation on a cyclic maximal subgroup of a noncommutative odd `p`-group
is represented by an exponent congruent to `1` one prime-power level below the
order of the generator. -/
lemma cyclic_prime_index_conj_exponent
    {H : Type*} [Group H] [Fintype H] {p : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (hpH : IsPGroup p H) (A : Subgroup H) [IsCyclic A] [A.Normal]
    (hAindex : A.index = p)
    (hnab : ¬ IsMulCommutative H) (c : H) (hc : c ∉ A) :
    ∃ a : A, ∃ e s : ℕ,
      Subgroup.zpowers a = ⊤ ∧ orderOf a = p ^ e ∧ 2 ≤ e ∧
      (MulAut.conjNormal c) a = a ^ s ∧
      s ≡ 1 [MOD p ^ (e - 1)] ∧ ¬ p ∣ s := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, he, hcardA, -⟩ :=
    exists_card_pow_of_prime_index_in_noncommutative_pgroup hp hpH A hAindex hnab
  obtain ⟨a, hag⟩ := IsCyclic.exists_generator (α := A)
  letI : CommGroup A := IsCyclic.commGroup (α := A)
  have hztop : Subgroup.zpowers a = ⊤ := (Subgroup.zpowers a).eq_top_iff'.mpr hag
  have horder : orderOf a = p ^ e := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hag, hcardA]
  let φ : MulAut A := MulAut.conjNormal c
  have hcp : c ^ p ∈ A := by
    have h := Subgroup.pow_index_mem A c
    rwa [hAindex] at h
  let cpA : A := ⟨c ^ p, hcp⟩
  have hinner : MulAut.conj cpA = 1 := by
    ext1 z
    change (cpA : A) * z * (cpA : A)⁻¹ = z
    calc (cpA : A) * z * (cpA : A)⁻¹ = z * cpA * (cpA : A)⁻¹ := by
          rw [mul_comm cpA z]
      _ = z := by group
  have hφp : φ ^ p = 1 := by
    calc φ ^ p = MulAut.conjNormal (c ^ p) := by simp [φ]
      _ = MulAut.conj cpA := by
        simpa [cpA] using (MulAut.conjNormal_val (G := H) (H := A) (h := cpA))
      _ = 1 := hinner
  have hpowval : (φ ^ p) a = a := by
    rw [hφp]
    rfl
  have hmemz : φ a ∈ Subgroup.zpowers a := hag (φ a)
  have hmemP : φ a ∈ Submonoid.powers a := mem_powers_iff_mem_zpowers.mpr hmemz
  obtain ⟨s, hs⟩ := hmemP
  have hsym : φ a = a ^ s := hs.symm
  have hcong : s ≡ 1 [MOD p ^ (e - 1)] :=
    modEq_one_prime_pow_pred_of_mulAut hp hpodd he φ a horder hpowval hsym
  have hordpow : orderOf (a ^ s) = orderOf a := by
    have hordφ : orderOf (φ a) = orderOf a := φ.orderOf_eq a
    rwa [hsym] at hordφ
  have hgcd : Nat.gcd (orderOf a) s = 1 := by
    rw [orderOf_pow] at hordpow
    rcases Nat.div_eq_self.mp hordpow with hzero | hone
    · exact False.elim ((orderOf_pos a).ne' hzero)
    · exact hone
  have hsnotp : ¬ p ∣ s := by
    intro hps
    have hpord : p ∣ orderOf a := by
      rw [horder]
      exact dvd_pow_self p (by omega)
    have hpgcd : p ∣ Nat.gcd (orderOf a) s := Nat.dvd_gcd hpord hps
    rw [hgcd] at hpgcd
    exact hp.ne_one (Nat.dvd_one.mp hpgcd)
  exact ⟨a, e, s, hztop, horder, he, hsym, hcong, hsnotp⟩

end PsiQ2
