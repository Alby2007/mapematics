import PsiQ2.AAI
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.IndexNormal
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Algebra.Group.Subgroup.Pointwise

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
open scoped Pointwise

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


/-- The commutator factor attached to a cyclic-maximal conjugation exponent is
central and has exponent dividing `p`. -/
lemma exists_central_factor_of_conj_exponent
    {H : Type*} [Group H] [Fintype H] {p e s : ℕ} (hp : p.Prime)
    (he : 2 ≤ e) {a c : H}
    (horder : orderOf a = p ^ e)
    (hcong : s ≡ 1 [MOD p ^ (e - 1)])
    (hsne0 : s ≠ 0)
    (hconj : c * a * c⁻¹ = a ^ s)
    (hgen : Subgroup.zpowers a ⊔ Subgroup.zpowers c = ⊤) :
    ∃ u : H, u = a ^ (s - 1) ∧ u ^ p = 1 ∧
      (∀ z : H, Commute u z) ∧ c * a * c⁻¹ = u * a := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hsge1 : 1 ≤ s := Nat.pos_of_ne_zero hsne0
  let u : H := a ^ (s - 1)
  have hdvdsub : p ^ (e - 1) ∣ s - 1 :=
    (Nat.modEq_iff_dvd' hsge1).mp hcong.symm
  have hdvdmul : p ^ e ∣ (s - 1) * p := by
    have h := Nat.mul_dvd_mul_right hdvdsub p
    have hpow : p ^ (e - 1) * p = p ^ e := by
      rw [← pow_succ]
      congr 1
      omega
    rwa [hpow] at h
  have hup : u ^ p = 1 := by
    dsimp [u]
    rw [← pow_mul]
    rw [← horder] at hdvdmul
    exact orderOf_dvd_iff_pow_eq_one.mp hdvdmul
  have hca : c * a * c⁻¹ = u * a := by
    calc c * a * c⁻¹ = a ^ s := hconj
      _ = u * a := by
        dsimp [u]
        symm
        calc a ^ (s - 1) * a = a ^ (s - 1 + 1) := by rw [pow_succ]
          _ = a ^ s := by congr 1; omega
  have he1pos : 0 < e - 1 := by omega
  have hpmod : p ∣ p ^ (e - 1) := dvd_pow_self p he1pos.ne'
  have hs1modp : s ≡ 1 [MOD p] := hcong.of_dvd hpmod
  have hpdvdsub : p ∣ s - 1 := (Nat.modEq_iff_dvd' hsge1).mp hs1modp.symm
  obtain ⟨t, ht⟩ := hpdvdsub
  have hseq : s = 1 + p * t := by omega
  have hu_pow_s : u ^ s = u := by
    calc u ^ s = u ^ (1 + p * t) := by rw [hseq]
      _ = u * (u ^ p) ^ t := by rw [pow_add, pow_mul, pow_one]
      _ = u := by rw [hup, one_pow, mul_one]
  have hcuconj : c * u * c⁻¹ = u := by
    dsimp [u]
    calc c * a ^ (s - 1) * c⁻¹ = (MulAut.conj c) (a ^ (s - 1)) := rfl
      _ = ((MulAut.conj c) a) ^ (s - 1) := map_pow (MulAut.conj c) a (s - 1)
      _ = (c * a * c⁻¹) ^ (s - 1) := rfl
      _ = (a ^ s) ^ (s - 1) := by rw [hconj]
      _ = u ^ s := by
        dsimp [u]
        rw [← pow_mul, mul_comm s (s - 1), pow_mul]
      _ = u := hu_pow_s
  have hccomm : Commute c u := by
    change c * u = u * c
    calc c * u = (c * u * c⁻¹) * c := by group
      _ = u * c := by rw [hcuconj]
  have hzpowers_a : Subgroup.zpowers a ≤ Subgroup.centralizer {u} := by
    intro x hx
    rw [mem_centralizer_singleton_iff]
    have hxP : x ∈ Submonoid.powers a := mem_powers_iff_mem_zpowers.mpr hx
    obtain ⟨m, rfl⟩ := hxP
    exact ((Commute.refl a).pow_left m).pow_right (s - 1)
  have hzpowers_c : Subgroup.zpowers c ≤ Subgroup.centralizer {u} := by
    intro x hx
    rw [mem_centralizer_singleton_iff]
    have hxP : x ∈ Submonoid.powers c := mem_powers_iff_mem_zpowers.mpr hx
    obtain ⟨m, rfl⟩ := hxP
    exact hccomm.pow_left m
  have hcentop : Subgroup.centralizer {u} = ⊤ := by
    apply (eq_top_iff).mpr
    rw [← hgen]
    exact sup_le hzpowers_a hzpowers_c
  have hcentral : ∀ z : H, Commute u z := by
    intro z
    have hz : z ∈ Subgroup.centralizer {u} := by rw [hcentop]; exact mem_top z
    exact (mem_centralizer_singleton_iff.mp hz).symm
  exact ⟨u, rfl, hup, hcentral, hca⟩



/-- The correction relation for a positive power of the cyclic generator. -/
lemma correction_factor_of_central_factor
    {H : Type*} [Group H] {a c u : H} (i : ℕ)
    (hcentral : ∀ z : H, Commute u z)
    (hca : c * a * c⁻¹ = u * a) :
    (a ^ i) * c = (u ^ i)⁻¹ * c * (a ^ i) := by
  have hconjpow : c * (a ^ i) * c⁻¹ = u ^ i * a ^ i := by
    calc c * (a ^ i) * c⁻¹ = (MulAut.conj c) (a ^ i) := rfl
      _ = ((MulAut.conj c) a) ^ i := map_pow (MulAut.conj c) a i
      _ = (c * a * c⁻¹) ^ i := rfl
      _ = (u * a) ^ i := by rw [hca]
      _ = u ^ i * a ^ i := (hcentral a).mul_pow i
  have hright : c * (a ^ i) = u ^ i * (a ^ i) * c := by
    calc c * (a ^ i) = (c * (a ^ i) * c⁻¹) * c := by group
      _ = (u ^ i * a ^ i) * c := by rw [hconjpow]
      _ = u ^ i * (a ^ i) * c := by group
  have hleft : (u ^ i)⁻¹ * c * (a ^ i) = a ^ i * c := by
    calc (u ^ i)⁻¹ * c * (a ^ i) = (u ^ i)⁻¹ * (c * (a ^ i)) := by group
      _ = (u ^ i)⁻¹ * (u ^ i * (a ^ i) * c) := by rw [hright]
      _ = a ^ i * c := by group
  exact hleft.symm



/-- In a cyclic `p`-power group, elements of sufficiently small order lie in
the subgroup of `p`-th powers. -/
lemma mem_zpowers_pow_of_order_le_prime_pow
    {H : Type*} [Group H] [Fintype H] {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    {a x : H} (horder : orderOf a = p ^ e)
    (hxmem : x ∈ Subgroup.zpowers a)
    (hxord : orderOf x ≤ p ^ (e - 1)) :
    x ∈ Subgroup.zpowers (a ^ p) := by
  classical
  have hxP : x ∈ Submonoid.powers a := mem_powers_iff_mem_zpowers.mpr hxmem
  obtain ⟨j, rfl⟩ := hxP
  have hpj : p ∣ j := by
    by_contra hpj
    have hcop : (p ^ e).Coprime j := by
      exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpj).pow_left e
    have hordpow : orderOf (a ^ j) = p ^ e := by
      rw [orderOf_pow, horder]
      rw [hcop.gcd_eq_one, Nat.div_one]
    have hle : p ^ e ≤ p ^ (e - 1) := by rwa [← hordpow]
    have hlt : p ^ (e - 1) < p ^ e := by
      exact pow_lt_pow_right₀ hp.one_lt (by omega)
    exact (not_lt_of_ge hle) hlt
  obtain ⟨k, hk⟩ := hpj
  have hpow : a ^ j = (a ^ p) ^ k := by
    rw [hk, ← pow_mul]
  change a ^ j ∈ Subgroup.zpowers (a ^ p)
  rw [hpow]
  exact mem_powers_iff_mem_zpowers.mp ⟨k, rfl⟩



/-- If no element outside `A` has order exactly `p`, then the `p`-th power of
an outside element has order at most `p^(e-1)`. -/
lemma orderOf_pow_le_of_no_order_prime_outside
    {H : Type*} [Group H] [Fintype H] {p e : ℕ} (hp : p.Prime)
    {A : Subgroup H} {c : H}
    (hcard : Fintype.card H = p ^ (e + 1))
    (hcnot : c ∉ A)
    (hno : ∀ x : H, x ∉ A → orderOf x ≠ p)
    (hnoncyc : ¬ IsCyclic H) :
    orderOf (c ^ p) ≤ p ^ (e - 1) := by
  classical
  have hdvd : orderOf c ∣ p ^ (e + 1) := by
    rw [← hcard]
    exact orderOf_dvd_card
  obtain ⟨l, hlle, hlo⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hcne : c ≠ 1 := by
    intro h
    exact hcnot (h.symm ▸ A.one_mem)
  have hlne0 : l ≠ 0 := by
    intro hl0
    have hor1 : orderOf c = 1 := by simpa [hl0] using hlo
    exact hcne (orderOf_eq_one_iff.mp hor1)
  have hlne1 : l ≠ 1 := by
    intro hl1
    have horp : orderOf c = p := by simpa [hl1] using hlo
    exact hno c hcnot horp
  have hlneTop : l ≠ e + 1 := by
    intro hltop
    have horcard : orderOf c = Fintype.card H := by rw [hlo, hltop, hcard]
    have horcardNat : orderOf c = Nat.card H := by
      rwa [Nat.card_eq_fintype_card]
    exact hnoncyc (isCyclic_of_orderOf_eq_card c horcardNat)
  have hlge1 : 1 ≤ l := Nat.pos_of_ne_zero hlne0
  have hleg : l ≤ e := by omega
  have hgcd : (p ^ l).gcd p = p := Nat.gcd_eq_right (dvd_pow_self p hlne0)
  have hord : orderOf (c ^ p) = p ^ (l - 1) := by
    rw [orderOf_pow, hlo, hgcd]
    simpa using Nat.pow_div hlge1 hp.pos
  rw [hord]
  exact pow_le_pow_right₀ hp.pos (by omega)



/-- Once the `p`-th power of an outside generator lies in the `p`-th powers of
the cyclic maximal subgroup, the central-factor correction produces an outside
element of order exactly `p`. -/
lemma exists_order_prime_outside_of_correction
    {H : Type*} [Group H] [Fintype H] {p : ℕ} (hp : p.Prime) (hpodd : Odd p)
    {A : Subgroup H} {a c u : H}
    (haA : Subgroup.zpowers a = A)
    (hcnot : c ∉ A)
    (hcentral : ∀ z : H, Commute u z)
    (hca : c * a * c⁻¹ = u * a)
    (hup : u ^ p = 1)
    (hcp : c ^ p ∈ Subgroup.zpowers (a ^ p)) :
    ∃ b : H, b ∉ A ∧ orderOf b = p := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hpP : c ^ p ∈ Submonoid.powers (a ^ p) := mem_powers_iff_mem_zpowers.mpr hcp
  obtain ⟨k, hk⟩ := hpP
  have hzinv : (a ^ k)⁻¹ ∈ Subgroup.zpowers a :=
    (Subgroup.zpowers a).inv_mem (Subgroup.npow_mem_zpowers a k)
  have hpinv : (a ^ k)⁻¹ ∈ Submonoid.powers a := mem_powers_iff_mem_zpowers.mpr hzinv
  obtain ⟨i, hi⟩ := hpinv
  let d : H := a ^ i
  let v : H := (u ^ i)⁻¹
  have hdc : d * c = v * c * d := by
    dsimp [d, v]
    exact correction_factor_of_central_factor (H := H) i hcentral hca
  have hvc : ∀ z : H, Commute v z := by
    intro z
    dsimp [v]
    exact ((hcentral z).pow_left i).inv_left
  have huip : (u ^ i) ^ p = 1 := by
    calc (u ^ i) ^ p = u ^ (i * p) := (pow_mul u i p).symm
      _ = u ^ (p * i) := by rw [mul_comm]
      _ = (u ^ p) ^ i := pow_mul u p i
      _ = 1 := by rw [hup, one_pow]
  have hvp : v ^ p = 1 := by
    dsimp [v]
    rw [inv_pow, huip, inv_one]
  have hbpower : (c * d) ^ p = c ^ p * d ^ p :=
    pow_mul_eq_mul_pow_of_central_factor_prime hp hpodd hvc hvp hdc
  have hdA : d ∈ A := by
    dsimp [d]
    rw [← haA]
    exact Subgroup.npow_mem_zpowers a i
  have hcpowinv : d ^ p = (c ^ p)⁻¹ := by
    have hi' : a ^ i = (a ^ k)⁻¹ := by
      change a ^ i = (a ^ k)⁻¹
      exact hi
    have hcycle : (a ^ k) ^ p = (a ^ p) ^ k := by
      calc (a ^ k) ^ p = a ^ (k * p) := (pow_mul a k p).symm
        _ = a ^ (p * k) := by rw [mul_comm]
        _ = (a ^ p) ^ k := pow_mul a p k
    calc d ^ p = (a ^ i) ^ p := rfl
      _ = ((a ^ k)⁻¹) ^ p := by rw [hi']
      _ = ((a ^ k) ^ p)⁻¹ := inv_pow (a ^ k) p
      _ = ((a ^ p) ^ k)⁻¹ := by rw [hcycle]
      _ = (c ^ p)⁻¹ := by rw [← hk]
  have hbP : (c * d) ^ p = 1 := by
    rw [hbpower, hcpowinv, mul_inv_cancel]
  have hbnot : c * d ∉ A := by
    intro hb
    have hcA : c ∈ A := by
      have hmul := A.mul_mem hb (A.inv_mem hdA)
      convert hmul using 1
      group
    exact hcnot hcA
  have hbne : c * d ≠ 1 := by
    intro hb1
    exact hbnot (hb1.symm ▸ A.one_mem)
  exact ⟨c * d, hbnot, orderOf_eq_prime hbP hbne⟩



/-- Prime-power cardinalities for a prime-index subgroup of a finite
`p`-group. -/
lemma exists_card_pow_of_prime_index_pgroup
    {H : Type*} [Group H] [Fintype H] {p : ℕ} (hp : p.Prime)
    (hpH : IsPGroup p H) (A : Subgroup H) (hAindex : A.index = p) :
    ∃ e : ℕ, Nat.card A = p ^ e ∧ Nat.card H = p ^ (e + 1) := by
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
  exact ⟨e, hcardA, hcardH⟩

/-- Ambient form of the subgroup generator of a cyclic subgroup. -/
lemma zpowers_coe_eq_of_zpowers_eq_top
    {H : Type*} [Group H] {A : Subgroup H} {a : A}
    (hz : Subgroup.zpowers a = ⊤) :
    Subgroup.zpowers (a : H) = A := by
  have hm := MonoidHom.map_zpowers A.subtype a
  rw [hz] at hm
  calc Subgroup.zpowers (a : H) = Subgroup.map A.subtype ⊤ := hm.symm
    _ = A.subtype.range := Subgroup.map_top A.subtype
    _ = A := Subgroup.range_subtype A

/-- Ambient-generator form of the conjugation exponent congruence for a
noncommutative odd `p`-group with a cyclic subgroup of prime index. -/
lemma cyclic_prime_index_conj_exponent_ambient
    {H : Type*} [Group H] [Fintype H] {p : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (hpH : IsPGroup p H) (A : Subgroup H) [IsCyclic A] [A.Normal]
    (hAindex : A.index = p)
    (hnab : ¬ IsMulCommutative H) (c : H) (hc : c ∉ A) :
    ∃ a : H, ∃ e s : ℕ,
      Subgroup.zpowers a = A ∧ orderOf a = p ^ e ∧ 2 ≤ e ∧
      c * a * c⁻¹ = a ^ s ∧
      s ≡ 1 [MOD p ^ (e - 1)] ∧ ¬ p ∣ s := by
  classical
  obtain ⟨a0, e, s, hztop, horder0, he, hsym0, hcong, hsnotp⟩ :=
    cyclic_prime_index_conj_exponent hp hpodd hpH A hAindex hnab c hc
  let a : H := a0
  have haA : Subgroup.zpowers a = A := zpowers_coe_eq_of_zpowers_eq_top (A := A) hztop
  have horder : orderOf a = p ^ e := by
    dsimp [a]
    rw [Subgroup.orderOf_coe]
    exact horder0
  have hconj : c * a * c⁻¹ = a ^ s := by
    have hco := congrArg (fun x : A => (x : H)) hsym0
    change (c * (a0 : H) * c⁻¹) = ((a0 ^ s : A) : H) at hco
    simpa [a] using hco
  exact ⟨a, e, s, haA, horder, he, hconj, hcong, hsnotp⟩



/-- The power-correction argument, packaged in terms of a conjugation exponent
for a cyclic subgroup of prime index. -/
lemma exists_order_prime_not_mem_of_exponent_data
    {H : Type*} [Group H] [Fintype H] {p e s : ℕ} (hp : p.Prime) (hpodd : Odd p)
    {A : Subgroup H} [A.Normal] {a c : H}
    (haA : Subgroup.zpowers a = A)
    (horder : orderOf a = p ^ e)
    (he : 2 ≤ e)
    (hAindex : A.index = p)
    (hconj : c * a * c⁻¹ = a ^ s)
    (hcong : s ≡ 1 [MOD p ^ (e - 1)])
    (hsnotp : ¬ p ∣ s)
    (hgen : Subgroup.zpowers a ⊔ Subgroup.zpowers c = ⊤)
    (hcnot : c ∉ A)
    (hnoncyc : ¬ IsCyclic H) :
    ∃ b : H, b ∉ A ∧ orderOf b = p := by
  classical
  have hsne0 : s ≠ 0 := by
    intro hs0
    exact hsnotp (hs0.symm ▸ dvd_zero p)
  obtain ⟨u, -, hup, hcentral, hca⟩ :=
    exists_central_factor_of_conj_exponent hp he horder hcong hsne0 hconj hgen
  by_contra hnoexists
  have hno : ∀ x : H, x ∉ A → orderOf x ≠ p := by
    intro x hx hor
    exact hnoexists ⟨x, hx, hor⟩
  have hcardA : Nat.card A = p ^ e := by
    rw [← haA, Nat.card_zpowers, horder]
  have hcm : Nat.card A * p = Nat.card H := by
    rw [← hAindex]
    exact Subgroup.card_mul_index A
  have hcardHnat : Nat.card H = p ^ (e + 1) := by
    rw [← hcm, hcardA, pow_succ]
  have hcardH : Fintype.card H = p ^ (e + 1) := by
    rw [← Nat.card_eq_fintype_card]
    exact hcardHnat
  have hcpA : c ^ p ∈ A := by
    have h := Subgroup.pow_index_mem A c
    rwa [hAindex] at h
  have hcpz : c ^ p ∈ Subgroup.zpowers a := by
    rw [haA]
    exact hcpA
  have hordc : orderOf (c ^ p) ≤ p ^ (e - 1) :=
    orderOf_pow_le_of_no_order_prime_outside hp hcardH hcnot hno hnoncyc
  have hcpP : c ^ p ∈ Subgroup.zpowers (a ^ p) :=
    mem_zpowers_pow_of_order_le_prime_pow hp (by omega) horder hcpz hordc
  exact hnoexists (exists_order_prime_outside_of_correction hp hpodd haA hcnot
    hcentral hca hup hcpP)



/-- In a noncyclic group of order `p^2`, every element outside a subgroup of
index `p` has order `p`. -/
lemma exists_order_prime_not_mem_of_prime_index_card_prime_sq
    {H : Type*} [Group H] [Fintype H] {p : ℕ} (hp : p.Prime)
    (A : Subgroup H) (hAindex : A.index = p)
    (hcard : Nat.card H = p ^ 2)
    (hnoncyc : ¬ IsCyclic H) :
    ∃ c : H, c ∉ A ∧ orderOf c = p := by
  classical
  have hAnetop : A ≠ ⊤ := by
    intro htop
    have hidx1 : A.index = 1 := Subgroup.index_eq_one.mpr htop
    have : p = 1 := by rw [← hAindex, hidx1]
    exact hp.ne_one this
  have hnforall : ¬ ∀ x : H, x ∈ A := by
    intro hforall
    exact hAnetop ((Subgroup.eq_top_iff' A).mpr hforall)
  obtain ⟨c, hc⟩ := not_forall.mp hnforall
  refine ⟨c, hc, ?_⟩
  have hdvd : orderOf c ∣ p ^ 2 := by
    have hf : Fintype.card H = p ^ 2 := by
      rwa [Nat.card_eq_fintype_card] at hcard
    rw [← hf]
    exact orderOf_dvd_card
  obtain ⟨l, hlle, hlo⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  have hcne : c ≠ 1 := by
    intro h
    exact hc (h.symm ▸ A.one_mem)
  have hlne0 : l ≠ 0 := by
    intro hl0
    have hor1 : orderOf c = 1 := by simpa [hl0] using hlo
    exact hcne (orderOf_eq_one_iff.mp hor1)
  have hlne2 : l ≠ 2 := by
    intro hl2
    have horcardNat : orderOf c = Nat.card H := by rw [hlo, hl2, hcard]
    exact hnoncyc (isCyclic_of_orderOf_eq_card c horcardNat)
  have hl1 : l = 1 := by omega
  simpa [hl1] using hlo



/-- In the commutative case, conjugation on the cyclic maximal subgroup has
exponent `1`. -/
lemma cyclic_prime_index_conj_exponent_commutative
    {H : Type*} [Group H] [Fintype H] {p e : ℕ} (hp : p.Prime)
    (A : Subgroup H) [IsCyclic A]
    (hcardA : Nat.card A = p ^ e) (he : 2 ≤ e)
    (hcomm : IsMulCommutative H) (c : H) :
    ∃ a : H, ∃ s : ℕ,
      Subgroup.zpowers a = A ∧ orderOf a = p ^ e ∧
      c * a * c⁻¹ = a ^ s ∧
      s ≡ 1 [MOD p ^ (e - 1)] ∧ ¬ p ∣ s := by
  classical
  letI : IsMulCommutative H := hcomm
  obtain ⟨a0, hag⟩ := IsCyclic.exists_generator (α := A)
  have hztop : Subgroup.zpowers a0 = ⊤ := (Subgroup.zpowers a0).eq_top_iff'.mpr hag
  let a : H := a0
  have haA : Subgroup.zpowers a = A := zpowers_coe_eq_of_zpowers_eq_top (A := A) hztop
  have horder : orderOf a = p ^ e := by
    dsimp [a]
    rw [Subgroup.orderOf_coe]
    rw [orderOf_eq_card_of_forall_mem_zpowers hag, hcardA]
  refine ⟨a, 1, haA, horder, ?_, ?_, ?_⟩
  · calc c * a * c⁻¹ = a * c * c⁻¹ := by rw [(isMulCommutative_iff.mp hcomm) c a]
      _ = a := by group
      _ = a ^ 1 := (pow_one a).symm
  · rfl
  · intro hpdiv
    exact hp.ne_one (Nat.dvd_one.mp hpdiv)



/-- Every noncyclic odd `p`-group with a cyclic normal subgroup of prime index
has an element of order `p` outside that subgroup.  This is the power-form of
the elementary cyclic-maximal-subgroup argument used in the proof of HLM
Theorem 3.1. -/
lemma exists_order_prime_not_mem_of_prime_index_pgroup
    {H : Type*} [Group H] [Fintype H] {p : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (hpH : IsPGroup p H) (A : Subgroup H) [IsCyclic A] [A.Normal]
    (hAindex : A.index = p) (hnoncyc : ¬ IsCyclic H) :
    ∃ b : H, b ∉ A ∧ orderOf b = p := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨e0, hcardA0, hcardH0⟩ :=
    exists_card_pow_of_prime_index_pgroup hp hpH A hAindex
  have he0ne0 : e0 ≠ 0 := by
    intro he0
    have hcardprime : Nat.card H = p := by
      rw [hcardH0, he0]
      simp
    exact hnoncyc (isCyclic_of_prime_card hcardprime)
  by_cases he1 : e0 = 1
  · have hcardsq : Nat.card H = p ^ 2 := by
      rw [hcardH0, he1]
    exact exists_order_prime_not_mem_of_prime_index_card_prime_sq hp A hAindex
      hcardsq hnoncyc
  · have he0ge2 : 2 ≤ e0 := by omega
    obtain ⟨c, hc⟩ := exists_not_mem_of_prime_index hp A hAindex
    by_cases hcomm : IsMulCommutative H
    · obtain ⟨a, s, haA, horder, hconj, hcong, hsnotp⟩ :=
        cyclic_prime_index_conj_exponent_commutative hp A hcardA0 he0ge2 hcomm c
      have hgen : Subgroup.zpowers a ⊔ Subgroup.zpowers c = ⊤ := by
        rw [haA]
        exact sup_zpowers_eq_top_of_prime_index hp A hAindex hc
      exact exists_order_prime_not_mem_of_exponent_data hp hpodd haA horder he0ge2
        hAindex hconj hcong hsnotp hgen hc hnoncyc
    · obtain ⟨a, e, s, haA, horder, he, hconj, hcong, hsnotp⟩ :=
        cyclic_prime_index_conj_exponent_ambient hp hpodd hpH A hAindex hcomm c hc
      have hgen : Subgroup.zpowers a ⊔ Subgroup.zpowers c = ⊤ := by
        rw [haA]
        exact sup_zpowers_eq_top_of_prime_index hp A hAindex hc
      exact exists_order_prime_not_mem_of_exponent_data hp hpodd haA horder he
        hAindex hconj hcong hsnotp hgen hc hnoncyc



/-- Iterated conjugation by a power in the presence of a central commutator
factor. -/
lemma conj_pow_pow_eq_central_factor_mul
    {H : Type*} [Group H] {a c u : H}
    (hcentral : ∀ z : H, Commute u z)
    (hca : c * a * c⁻¹ = u * a) (i j : ℕ) :
    c ^ j * a ^ i * (c ^ j)⁻¹ = u ^ (j * i) * a ^ i := by
  have hcu : c * u * c⁻¹ = u := by
    have hcomm : u * c = c * u := (hcentral c).eq
    calc c * u * c⁻¹ = u * c * c⁻¹ := by rw [← hcomm]
      _ = u := by group
  have hbase : ∀ j : ℕ, c ^ j * a * (c ^ j)⁻¹ = u ^ j * a := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        calc c ^ (j + 1) * a * (c ^ (j + 1))⁻¹
            = c * (c ^ j * a * (c ^ j)⁻¹) * c⁻¹ := by group
          _ = c * (u ^ j * a) * c⁻¹ := by rw [ih]
          _ = (c * u * c⁻¹) ^ j * (c * a * c⁻¹) := by
            rw [conj_pow, ← conj_mul]
          _ = u ^ j * (u * a) := by rw [hcu, hca]
          _ = u ^ (j + 1) * a := by group
  calc c ^ j * a ^ i * (c ^ j)⁻¹ = (c ^ j * a * (c ^ j)⁻¹) ^ i := by
        rw [conj_pow]
    _ = (u ^ j * a) ^ i := by rw [hbase j]
    _ = (u ^ j) ^ i * a ^ i := ((hcentral a).pow_left j).mul_pow i
    _ = u ^ (j * i) * a ^ i := by rw [← pow_mul]


/-- At an odd prime exponent, powers split across the generators in the
class-two cyclic-maximal setting. -/
lemma pow_pair_eq_mul_pow_of_central_factor_prime
    {H : Type*} [Group H] {p : ℕ} (hp : p.Prime) (hpodd : Odd p)
    {a c u : H}
    (hcentral : ∀ z : H, Commute u z)
    (hup : u ^ p = 1)
    (hca : c * a * c⁻¹ = u * a) (i j : ℕ) :
    (c ^ j * a ^ i) ^ p = (c ^ j) ^ p * (a ^ i) ^ p := by
  let v : H := (u ^ (j * i))⁻¹
  have hdc : (a ^ i) * (c ^ j) = v * (c ^ j) * (a ^ i) := by
    have hconjpow := conj_pow_pow_eq_central_factor_mul hcentral hca i j
    have hright : (c ^ j) * (a ^ i) = u ^ (j * i) * (a ^ i) * (c ^ j) := by
      calc (c ^ j) * (a ^ i) = ((c ^ j) * (a ^ i) * (c ^ j)⁻¹) * (c ^ j) := by group
        _ = (u ^ (j * i) * a ^ i) * (c ^ j) := by rw [hconjpow]
        _ = u ^ (j * i) * (a ^ i) * (c ^ j) := by group
    have hleft : v * (c ^ j) * (a ^ i) = a ^ i * c ^ j := by
      calc v * (c ^ j) * (a ^ i) = v * ((c ^ j) * (a ^ i)) := by group
        _ = v * (u ^ (j * i) * (a ^ i) * (c ^ j)) := by rw [hright]
        _ = a ^ i * c ^ j := by
          dsimp [v]
          group
    exact hleft.symm
  have hvc : ∀ z : H, Commute v z := by
    intro z
    dsimp [v]
    exact ((hcentral z).pow_left (j * i)).inv_left
  have huip : (u ^ (j * i)) ^ p = 1 := by
    calc (u ^ (j * i)) ^ p = u ^ ((j * i) * p) := (pow_mul u (j * i) p).symm
      _ = u ^ (p * (j * i)) := by rw [mul_comm]
      _ = (u ^ p) ^ (j * i) := pow_mul u p (j * i)
      _ = 1 := by rw [hup, one_pow]
  have hvp : v ^ p = 1 := by
    dsimp [v]
    rw [inv_pow, huip, inv_one]
  exact pow_mul_eq_mul_pow_of_central_factor_prime hp hpodd hvc hvp hdc



/-- Normal form in a group generated by a normal cyclic subgroup and another
cyclic subgroup. -/
lemma exists_pow_mul_pow_eq_of_sup_eq_top
    {H : Type*} [Group H] [Fintype H] {A : Subgroup H} [A.Normal] {a b : H}
    (haA : Subgroup.zpowers a = A)
    (hgen : A ⊔ Subgroup.zpowers b = ⊤) (x : H) :
    ∃ i j : ℕ, x = b ^ j * a ^ i := by
  classical
  have hxmem : x ∈ Subgroup.zpowers b ⊔ A := by
    rw [sup_comm, hgen]
    exact Subgroup.mem_top x
  have hset : x ∈ (((Subgroup.zpowers b : Subgroup H) : Set H) *
      ((A : Subgroup H) : Set H) : Set H) := by
    have hcarrier := Subgroup.mul_normal (Subgroup.zpowers b) A
    rw [← hcarrier]
    exact hxmem
  rcases hset with ⟨yb, hyb, xa, hxa, hxeq⟩
  have hyP : yb ∈ Submonoid.powers b := mem_powers_iff_mem_zpowers.mpr hyb
  have hxP : xa ∈ Submonoid.powers a := by
    apply mem_powers_iff_mem_zpowers.mpr
    rw [haA]
    exact hxa
  obtain ⟨j, hj⟩ := hyP
  obtain ⟨i, hi⟩ := hxP
  refine ⟨i, j, ?_⟩
  calc x = yb * xa := hxeq.symm
    _ = b ^ j * a ^ i := by
      rw [← hj, ← hi]


/-- The cyclic subgroup generated by an element of prime order outside `A`
meets `A` trivially. -/
lemma zpowers_inf_eq_bot_of_order_prime_not_mem
    {H : Type*} [Group H] [Fintype H] {p : ℕ} (hp : p.Prime)
    {A : Subgroup H} {b : H}
    (hborder : orderOf b = p) (hbnot : b ∉ A) :
    Subgroup.zpowers b ⊓ A = ⊥ := by
  classical
  apply le_antisymm
  · intro x hx
    have hxb : x ∈ Subgroup.zpowers b := hx.1
    have hxA : x ∈ A := hx.2
    by_contra hxne1
    have hxP : x ∈ Submonoid.powers b := mem_powers_iff_mem_zpowers.mpr hxb
    obtain ⟨k, hk⟩ := hxP
    have hxeq : x = b ^ k := by
      change x = b ^ k
      exact hk.symm
    have hpndk : ¬ p ∣ k := by
      intro hpk
      obtain ⟨t, ht⟩ := hpk
      have hxone : x = 1 := by
        calc x = b ^ k := hxeq
          _ = b ^ (p * t) := by rw [ht]
          _ = (b ^ p) ^ t := pow_mul b p t
          _ = 1 := by
            have hbP : b ^ p = 1 := by
              rw [← hborder]
              exact pow_orderOf_eq_one b
            rw [hbP, one_pow]
      exact hxne1 (Subgroup.mem_bot.mpr hxone)
    have hgcd : k.gcd (orderOf b) = 1 := by
      rw [hborder]
      exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpndk).symm.gcd_eq_one
    have hbgen : b ∈ Subgroup.zpowers (b ^ k) := by
      exact mem_zpowers_pow_iff.mpr hgcd
    have hxsubA : Subgroup.zpowers x ≤ A := Subgroup.zpowers_le_of_mem hxA
    have hbA : b ∈ A := by
      rw [← hxeq] at hbgen
      exact hxsubA hbgen
    exact hbnot hbA
  · exact bot_le

/-- Conjugation exponent data attached to any element outside the cyclic
prime-index subgroup, in the nonsimple exponent range. -/
lemma exists_conj_exponent_data_of_prime_index_pgroup
    {H : Type*} [Group H] [Fintype H] {p : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (hpH : IsPGroup p H) (A : Subgroup H) [IsCyclic A] [A.Normal]
    (hAindex : A.index = p) (hcardbig : p ^ 2 ≤ Nat.card A)
    (c : H) (hc : c ∉ A) :
    ∃ a : H, ∃ e s : ℕ,
      Subgroup.zpowers a = A ∧ orderOf a = p ^ e ∧ 2 ≤ e ∧
      c * a * c⁻¹ = a ^ s ∧
      s ≡ 1 [MOD p ^ (e - 1)] ∧ ¬ p ∣ s := by
  classical
  obtain ⟨e0, hcardA0, -⟩ :=
    exists_card_pow_of_prime_index_pgroup hp hpH A hAindex
  have he0ge2 : 2 ≤ e0 := by
    by_contra hnot
    have he0le : e0 ≤ 1 := by omega
    have hsmall : Nat.card A ≤ p ^ 1 := by
      rw [hcardA0]
      exact pow_le_pow_right₀ hp.pos he0le
    have : p ^ 2 ≤ p ^ 1 := hcardbig.trans hsmall
    exact (not_lt_of_ge this) (pow_lt_pow_right₀ hp.one_lt (by norm_num))
  by_cases hcomm : IsMulCommutative H
  · obtain ⟨a, s, haA, horder, hconj, hcong, hsnotp⟩ :=
      cyclic_prime_index_conj_exponent_commutative hp A hcardA0 he0ge2 hcomm c
    exact ⟨a, e0, s, haA, horder, he0ge2, hconj, hcong, hsnotp⟩
  · exact cyclic_prime_index_conj_exponent_ambient hp hpodd hpH A hAindex hcomm c hc

lemma dvd_prime_power_pred_of_prime_power_dvd_mul
    {p e i : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (h : p ^ e ∣ p * i) :
    p ^ (e - 1) ∣ i := by
  have hpe : p ^ e = p * p ^ (e - 1) := by
    calc p ^ e = p ^ (e - 1 + 1) := by congr 1; omega
      _ = p ^ (e - 1) * p := pow_succ p (e - 1)
      _ = p * p ^ (e - 1) := mul_comm _ _
  rw [hpe] at h
  exact Nat.dvd_of_mul_dvd_mul_left hp.pos h

/-- Elements of exponent dividing `p` lie in the subgroup generated by the
order-`p` layer of the cyclic maximal subgroup and the outside order-`p`
element. -/
lemma mem_closure_prime_layer_of_pow_eq_one
    {H : Type*} [Group H] [Fintype H] {p e s : ℕ} (hp : p.Prime) (hpodd : Odd p)
    {A : Subgroup H} [A.Normal] {a b x : H}
    (haA : Subgroup.zpowers a = A)
    (horder : orderOf a = p ^ e)
    (he : 2 ≤ e)
    (hborder : orderOf b = p)
    (hconj : b * a * b⁻¹ = a ^ s)
    (hcong : s ≡ 1 [MOD p ^ (e - 1)])
    (hsnotp : ¬ p ∣ s)
    (hgen : A ⊔ Subgroup.zpowers b = ⊤)
    (hxp : x ^ p = 1) :
    x ∈ Subgroup.closure {a ^ (p ^ (e - 1)), b} := by
  classical
  have hgenz : Subgroup.zpowers a ⊔ Subgroup.zpowers b = ⊤ := by
    rw [haA]
    exact hgen
  have hsne0 : s ≠ 0 := by
    intro hs0
    exact hsnotp (hs0.symm ▸ dvd_zero p)
  obtain ⟨u, -, hup, hcentral, hca⟩ :=
    exists_central_factor_of_conj_exponent hp he horder hcong hsne0 hconj hgenz
  obtain ⟨i, j, hx⟩ := exists_pow_mul_pow_eq_of_sup_eq_top haA hgen x
  have hsplit := pow_pair_eq_mul_pow_of_central_factor_prime hp hpodd hcentral hup hca i j
  have hbjp : (b ^ j) ^ p = 1 := by
    calc (b ^ j) ^ p = b ^ (j * p) := (pow_mul b j p).symm
      _ = b ^ (p * j) := by rw [mul_comm]
      _ = (b ^ p) ^ j := pow_mul b p j
      _ = 1 := by
        have hbP : b ^ p = 1 := by
          rw [← hborder]
          exact pow_orderOf_eq_one b
        rw [hbP, one_pow]
  have hapower : (a ^ i) ^ p = a ^ (p * i) := by
    calc (a ^ i) ^ p = a ^ (i * p) := (pow_mul a i p).symm
      _ = a ^ (p * i) := by rw [mul_comm]
  have hai : a ^ (p * i) = 1 := by
    have hxpow : (b ^ j * a ^ i) ^ p = 1 := by rwa [← hx]
    rw [hsplit, hbjp, hapower, one_mul] at hxpow
    exact hxpow
  have hdvdpi : p ^ e ∣ p * i := by
    rw [← horder]
    exact orderOf_dvd_iff_pow_eq_one.mpr hai
  have hdvd : p ^ (e - 1) ∣ i :=
    dvd_prime_power_pred_of_prime_power_dvd_mul hp (by omega) hdvdpi
  obtain ⟨t, ht⟩ := hdvd
  have hai0 : a ^ i = (a ^ (p ^ (e - 1))) ^ t := by
    rw [ht, ← pow_mul]
  have hxnorm : x = b ^ j * (a ^ (p ^ (e - 1))) ^ t := by
    calc x = b ^ j * a ^ i := hx
      _ = b ^ j * (a ^ (p ^ (e - 1))) ^ t := by rw [hai0]
  rw [hxnorm]
  exact (Subgroup.closure {a ^ (p ^ (e - 1)), b}).mul_mem
    ((Subgroup.closure {a ^ (p ^ (e - 1)), b}).pow_mem
      (Subgroup.subset_closure (by simp)) j)
    ((Subgroup.closure {a ^ (p ^ (e - 1)), b}).pow_mem
      (Subgroup.subset_closure (by simp)) t)

/-- The order-`p` layer of the cyclic maximal subgroup is central. -/
lemma central_prime_layer_of_conj_exponent
    {H : Type*} [Group H] [Fintype H] {p e s : ℕ} (hp : p.Prime)
    {a c : H} (he : 2 ≤ e)
    (horder : orderOf a = p ^ e)
    (hcong : s ≡ 1 [MOD p ^ (e - 1)])
    (hsne0 : s ≠ 0)
    (hconj : c * a * c⁻¹ = a ^ s)
    (hgen : Subgroup.zpowers a ⊔ Subgroup.zpowers c = ⊤) :
    orderOf (a ^ (p ^ (e - 1))) = p ∧
      (∀ z : H, Commute (a ^ (p ^ (e - 1))) z) := by
  classical
  let q : ℕ := p ^ (e - 1)
  let a0 : H := a ^ q
  have hsge1 : 1 ≤ s := Nat.pos_of_ne_zero hsne0
  have hdvdsub : q ∣ s - 1 := by
    dsimp [q]
    exact (Nat.modEq_iff_dvd' hsge1).mp hcong.symm
  have hqpos : 0 < q := pow_pos hp.pos _
  have hsmod : s * q ≡ q [MOD p ^ e] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (Nat.le_mul_of_pos_left q hsge1)).mpr
    have hsubeq : s * q - q = (s - 1) * q := by
      calc s * q - q = s * q - 1 * q := by rw [one_mul]
        _ = (s - 1) * q := (Nat.sub_mul s 1 q).symm
    rw [hsubeq]
    obtain ⟨w, hw⟩ := hdvdsub
    have hqq : p ^ e ∣ q * q := by
      have hqqpow : q * q = p ^ (2 * (e - 1)) := by
        dsimp [q]
        rw [← pow_add, ← two_mul]
      rw [hqqpow]
      exact pow_dvd_pow p (by omega)
    rw [hw]
    exact hqq.trans ⟨w, by rw [mul_assoc, mul_comm w q, ← mul_assoc]⟩
  have hca0conj : c * a0 * c⁻¹ = a0 := by
    dsimp [a0]
    calc c * a ^ q * c⁻¹ = (c * a * c⁻¹) ^ q := by
          symm
          exact conj_pow
      _ = (a ^ s) ^ q := by rw [hconj]
      _ = a ^ (s * q) := by rw [← pow_mul]
      _ = a ^ q := by
        rw [pow_eq_pow_iff_modEq, horder]
        exact hsmod
  have hca0 : Commute c a0 := by
    change c * a0 = a0 * c
    calc c * a0 = (c * a0 * c⁻¹) * c := by group
      _ = a0 * c := by rw [hca0conj]
  have hzpowers_a : Subgroup.zpowers a ≤ Subgroup.centralizer {a0} := by
    intro x hx
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hxP : x ∈ Submonoid.powers a := mem_powers_iff_mem_zpowers.mpr hx
    obtain ⟨m, rfl⟩ := hxP
    exact ((Commute.refl a).pow_left m).pow_right q
  have hzpowers_c : Subgroup.zpowers c ≤ Subgroup.centralizer {a0} := by
    intro x hx
    rw [Subgroup.mem_centralizer_singleton_iff]
    have hxP : x ∈ Submonoid.powers c := mem_powers_iff_mem_zpowers.mpr hx
    obtain ⟨m, rfl⟩ := hxP
    exact hca0.pow_left m
  have hcentop : Subgroup.centralizer {a0} = ⊤ := by
    apply (eq_top_iff).mpr
    rw [← hgen]
    exact sup_le hzpowers_a hzpowers_c
  have hcentral : ∀ z : H, Commute a0 z := by
    intro z
    have hz : z ∈ Subgroup.centralizer {a0} := by rw [hcentop]; exact Subgroup.mem_top z
    exact (Subgroup.mem_centralizer_singleton_iff.mp hz).symm
  have hgcd : (p ^ e).gcd q = q := by
    dsimp [q]
    exact Nat.gcd_eq_right (pow_dvd_pow p (by omega))
  have hord : orderOf a0 = p := by
    dsimp [a0]
    rw [orderOf_pow, horder, hgcd]
    dsimp [q]
    calc p ^ e / p ^ (e - 1) = p ^ (e - (e - 1)) := Nat.pow_div (by omega) hp.pos
      _ = p ^ 1 := by
        congr 1
        omega
      _ = p := pow_one p
  exact ⟨hord, hcentral⟩

/-- Explicit prime-layer normal form of an element whose `p`-th power is one. -/
lemma exists_prime_layer_form_of_pow_eq_one
    {H : Type*} [Group H] [Fintype H] {p e s : ℕ} (hp : p.Prime) (hpodd : Odd p)
    {A : Subgroup H} [A.Normal] {a b x : H}
    (haA : Subgroup.zpowers a = A)
    (horder : orderOf a = p ^ e)
    (he : 2 ≤ e)
    (hborder : orderOf b = p)
    (hconj : b * a * b⁻¹ = a ^ s)
    (hcong : s ≡ 1 [MOD p ^ (e - 1)])
    (hsnotp : ¬ p ∣ s)
    (hgen : A ⊔ Subgroup.zpowers b = ⊤)
    (hxp : x ^ p = 1) :
    ∃ v t : ℕ, x = b ^ v * (a ^ (p ^ (e - 1))) ^ t := by
  classical
  have hgenz : Subgroup.zpowers a ⊔ Subgroup.zpowers b = ⊤ := by
    rw [haA]
    exact hgen
  have hsne0 : s ≠ 0 := by
    intro hs0
    exact hsnotp (hs0.symm ▸ dvd_zero p)
  obtain ⟨u, -, hup, hcentral, hca⟩ :=
    exists_central_factor_of_conj_exponent hp he horder hcong hsne0 hconj hgenz
  obtain ⟨i, j, hx⟩ := exists_pow_mul_pow_eq_of_sup_eq_top haA hgen x
  have hsplit := pow_pair_eq_mul_pow_of_central_factor_prime hp hpodd hcentral hup hca i j
  have hbjp : (b ^ j) ^ p = 1 := by
    calc (b ^ j) ^ p = b ^ (j * p) := (pow_mul b j p).symm
      _ = b ^ (p * j) := by rw [mul_comm]
      _ = (b ^ p) ^ j := pow_mul b p j
      _ = 1 := by
        have hbP : b ^ p = 1 := by
          rw [← hborder]
          exact pow_orderOf_eq_one b
        rw [hbP, one_pow]
  have hapower : (a ^ i) ^ p = a ^ (p * i) := by
    calc (a ^ i) ^ p = a ^ (i * p) := (pow_mul a i p).symm
      _ = a ^ (p * i) := by rw [mul_comm]
  have hai : a ^ (p * i) = 1 := by
    have hxpow : (b ^ j * a ^ i) ^ p = 1 := by rwa [← hx]
    rw [hsplit, hbjp, hapower, one_mul] at hxpow
    exact hxpow
  have hdvdpi : p ^ e ∣ p * i := by
    rw [← horder]
    exact orderOf_dvd_iff_pow_eq_one.mpr hai
  have hdvd : p ^ (e - 1) ∣ i :=
    dvd_prime_power_pred_of_prime_power_dvd_mul hp (by omega) hdvdpi
  obtain ⟨t, ht⟩ := hdvd
  have hai0 : a ^ i = (a ^ (p ^ (e - 1))) ^ t := by
    rw [ht, ← pow_mul]
  exact ⟨j, t, by calc x = b ^ j * a ^ i := hx
    _ = b ^ j * (a ^ (p ^ (e - 1))) ^ t := by rw [hai0]⟩

/-- Modular inversion modulo a prime, in the existential form needed for the
eigenvector coefficient calculation. -/
lemma exists_mul_modEq_of_coprime_prime
    {p d t : ℕ} (hp : p.Prime) (hdcop : d.Coprime p) :
    ∃ l : ℕ, t ≡ l * d [MOD p] := by
  have hp2 : 2 ≤ p := hp.two_le
  refine ⟨t * d ^ (p - 2), ?_⟩
  have hfermat : d ^ (p - 1) ≡ 1 [MOD p] :=
    Nat.ModEq.pow_card_sub_one_eq_one hp hdcop
  have htarget : t * (d ^ (p - 1)) ≡ t [MOD p] := by
    simpa using hfermat.mul_left t
  have hpoweq : d ^ (p - 2) * d = d ^ (p - 1) := by
    calc d ^ (p - 2) * d = d ^ (p - 2 + 1) := (pow_succ d (p - 2)).symm
      _ = d ^ (p - 1) := by congr 1; omega
  have hexp : t * d ^ (p - 2) * d = t * d ^ (p - 1) := by
    calc t * d ^ (p - 2) * d = t * (d ^ (p - 2) * d) := by rw [mul_assoc]
      _ = t * d ^ (p - 1) := by rw [hpoweq]
  rw [hexp]
  exact htarget.symm

/-- A unipotent translation by a prime-order central element is trivial for an
automorphism whose order is coprime to the prime. -/
lemma central_translation_trivial_of_unipotent
    {H : Type*} [Group H] [Fintype H] {p v t m : ℕ} (hp : p.Prime)
    {a0 b : H} (ha0order : orderOf a0 = p) (hborder : orderOf b = p)
    (φ : MulAut H) (hφa0 : φ a0 = a0)
    (hform : φ b = b ^ v * a0 ^ t)
    (hv1 : v ≡ 1 [MOD p])
    (hmcop : m.Coprime p) (hφm : φ ^ m = 1) :
    a0 ^ t = 1 := by
  classical
  have hvpow : b ^ v = b := by
    calc b ^ v = b ^ 1 := by
          rw [pow_eq_pow_iff_modEq, hborder]
          exact hv1
      _ = b := pow_one b
  have hform1 : φ b = b * a0 ^ t := by
    rw [hform, hvpow]
  have hiter : ∀ j : ℕ, (φ ^ j) b = b * a0 ^ (j * t) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        calc (φ ^ (j + 1)) b = (φ * φ ^ j) b := by rw [pow_succ']
          _ = φ ((φ ^ j) b) := by rw [MulAut.mul_apply]
          _ = φ (b * a0 ^ (j * t)) := by rw [ih]
          _ = φ b * φ (a0 ^ (j * t)) := map_mul φ b (a0 ^ (j * t))
          _ = (b * a0 ^ t) * a0 ^ (j * t) := by
            have hφpow : φ (a0 ^ (j * t)) = (φ a0) ^ (j * t) := map_pow φ a0 (j * t)
            rw [hform1, hφpow, hφa0]
          _ = b * a0 ^ ((j + 1) * t) := by
            calc (b * a0 ^ t) * a0 ^ (j * t) = b * (a0 ^ t * a0 ^ (j * t)) := by group
              _ = b * a0 ^ (t + j * t) := by rw [← pow_add]
              _ = b * a0 ^ ((j + 1) * t) := by
                congr 2
                ring
  have hmval : (φ ^ m) b = b := by
    rw [hφm]
    rfl
  have hprod : b * a0 ^ (m * t) = b * 1 := by
    rw [← hiter m]
    simpa using hmval
  have hmt : a0 ^ (m * t) = 1 := mul_left_cancel hprod
  have hdvdmt : p ∣ m * t := by
    rw [← ha0order]
    exact orderOf_dvd_iff_pow_eq_one.mpr hmt
  have hpcopm : p.Coprime m := hmcop.symm
  have hpnotm : ¬ p ∣ m := (Nat.Prime.coprime_iff_not_dvd hp).mp hpcopm
  have hpdt : p ∣ t := by
    rcases hp.dvd_mul.mp hdvdmt with hpm | hpt
    · exact False.elim (hpnotm hpm)
    · exact hpt
  obtain ⟨w, hw⟩ := hpdt
  calc a0 ^ t = a0 ^ (p * w) := by rw [hw]
    _ = (a0 ^ p) ^ w := pow_mul a0 p w
    _ = 1 := by
      have ha0p : a0 ^ p = 1 := by
        rw [← ha0order]
        exact pow_orderOf_eq_one a0
      rw [ha0p, one_pow]

/-- Multiplying on the right by a central element does not change conjugation. -/
lemma conj_eq_of_mul_central_right {H : Type*} [Group H]
    {b z a : H} (hz : ∀ x : H, Commute z x) :
    (b * z) * a * (b * z)⁻¹ = b * a * b⁻¹ := by
  have hzconj : MulAut.conj z = 1 := by
    ext x
    rw [MulAut.conj_apply]
    have hzx : z * x = x * z := (hz x).eq
    calc z * x * z⁻¹ = (x * z) * z⁻¹ := by rw [hzx]
      _ = x := by group
  calc (b * z) * a * (b * z)⁻¹ = (MulAut.conj (b * z)) a := by rw [MulAut.conj_apply]
    _ = ((MulAut.conj b) * (MulAut.conj z)) a := by rw [map_mul]
    _ = (MulAut.conj b) a := by rw [hzconj, mul_one]
    _ = b * a * b⁻¹ := by rw [MulAut.conj_apply]

/-- Eigenvector construction in the non-unipotent scalar case. -/
lemma exists_eigenvector_of_nonunipotent_form
    {H : Type*} [Group H] [Fintype H] {p v t k s : ℕ} (hp : p.Prime)
    {A : Subgroup H} {a0 b a : H}
    (ha0order : orderOf a0 = p) (hborder : orderOf b = p)
    (ha0central : ∀ z : H, Commute a0 z)
    (ha0A : a0 ∈ A) (hbnot : b ∉ A)
    (φ : MulAut H) (hφa0 : φ a0 = a0)
    (hform : φ b = b ^ v * a0 ^ t)
    (hvk : b ^ v = b ^ k)
    (hkge2 : 2 ≤ k) (hklt : k < p)
    (hconjb : b * a * b⁻¹ = a ^ s) :
    ∃ c : H, c ∉ A ∧ orderOf c = p ∧ φ c = c ^ k ∧ c * a * c⁻¹ = a ^ s := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hdpos : 0 < k - 1 := by omega
  have hdlt : k - 1 < p := by omega
  have hpnd : ¬ p ∣ k - 1 := Nat.not_dvd_of_pos_of_lt hdpos hdlt
  have hdcop : (k - 1).Coprime p :=
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpnd).symm
  obtain ⟨l, hlcong⟩ := exists_mul_modEq_of_coprime_prime hp (d := k - 1) (t := t) hdcop
  let c : H := b * a0 ^ l
  have hlplus : t + l ≡ l * k [MOD p] := by
    have hadd := hlcong.add_right l
    have hexp : l * (k - 1) + l = l * k := by
      calc l * (k - 1) + l = l * (k - 1) + l * 1 := by rw [mul_one]
        _ = l * ((k - 1) + 1) := by rw [← mul_add]
        _ = l * k := by
          congr 1
          omega
    rwa [hexp] at hadd
  have ha0poweq : a0 ^ (t + l) = (a0 ^ l) ^ k := by
    calc a0 ^ (t + l) = a0 ^ (l * k) := by
          rw [pow_eq_pow_iff_modEq, ha0order]
          exact hlplus
      _ = (a0 ^ l) ^ k := pow_mul a0 l k
  have hφc : φ c = c ^ k := by
    calc φ c = φ b * φ (a0 ^ l) := by dsimp [c]; exact map_mul φ b (a0 ^ l)
      _ = (b ^ v * a0 ^ t) * a0 ^ l := by
        have hφpow : φ (a0 ^ l) = (φ a0) ^ l := map_pow φ a0 l
        rw [hform, hφpow, hφa0]
      _ = b ^ v * a0 ^ (t + l) := by
        calc (b ^ v * a0 ^ t) * a0 ^ l = b ^ v * (a0 ^ t * a0 ^ l) := by group
          _ = b ^ v * a0 ^ (t + l) := by rw [← pow_add]
      _ = b ^ k * a0 ^ (t + l) := by rw [hvk]
      _ = b ^ k * (a0 ^ l) ^ k := by rw [ha0poweq]
      _ = c ^ k := by
        dsimp [c]
        exact (((ha0central b).symm.pow_right l).mul_pow k).symm
  have hcnot : c ∉ A := by
    intro hcA
    have ha0lA : a0 ^ l ∈ A := A.pow_mem ha0A l
    have hbA : b ∈ A := by
      have hmul := A.mul_mem hcA (A.inv_mem ha0lA)
      convert hmul using 1
      dsimp [c]
      group
    exact hbnot hbA
  have hcp : c ^ p = 1 := by
    dsimp [c]
    calc (b * a0 ^ l) ^ p = b ^ p * (a0 ^ l) ^ p :=
          ((ha0central b).symm.pow_right l).mul_pow p
      _ = 1 := by
        have hbP : b ^ p = 1 := by
          rw [← hborder]
          exact pow_orderOf_eq_one b
        have ha0P : (a0 ^ l) ^ p = 1 := by
          calc (a0 ^ l) ^ p = a0 ^ (l * p) := (pow_mul a0 l p).symm
            _ = a0 ^ (p * l) := by rw [mul_comm]
            _ = (a0 ^ p) ^ l := pow_mul a0 p l
            _ = 1 := by
              have h0p : a0 ^ p = 1 := by
                rw [← ha0order]
                exact pow_orderOf_eq_one a0
              rw [h0p, one_pow]
        rw [hbP, ha0P, one_mul]
  have hcne : c ≠ 1 := by
    intro hc1
    exact hcnot (hc1.symm ▸ A.one_mem)
  have hconjc : c * a * c⁻¹ = a ^ s := by
    have hzcentral : ∀ x : H, Commute (a0 ^ l) x := by
      intro x
      exact (ha0central x).pow_left l
    calc c * a * c⁻¹ = (b * a0 ^ l) * a * (b * a0 ^ l)⁻¹ := rfl
      _ = b * a * b⁻¹ := conj_eq_of_mul_central_right hzcentral
      _ = a ^ s := hconjb
  exact ⟨c, hcnot, orderOf_eq_prime hcp hcne, hφc, hconjc⟩

/-- An automorphism fixing the generator of a cyclic subgroup preserves
membership in that subgroup. -/
lemma not_mem_of_mulAut_mem_of_fixed_generator
    {H : Type*} [Group H] {A : Subgroup H} {a b : H}
    (haA : Subgroup.zpowers a = A) (φ : MulAut H) (hφa : φ a = a)
    (hbnot : b ∉ A) :
    φ b ∉ A := by
  intro hmem
  have hmapz : (Subgroup.zpowers a).map (φ : H →* H) = Subgroup.zpowers a := by
    calc (Subgroup.zpowers a).map (φ : H →* H) = Subgroup.zpowers (φ a) :=
          MonoidHom.map_zpowers (φ : H →* H) a
      _ = Subgroup.zpowers a := by rw [hφa]
  have hmapA : (Subgroup.zpowers a).map (φ : H →* H) = A := hmapz.trans haA
  have hmemmap : φ b ∈ (Subgroup.zpowers a).map (φ : H →* H) := by
    rw [hmapA]
    exact hmem
  obtain ⟨x, hx, hfx⟩ := Subgroup.mem_map.mp hmemmap
  have hxb : x = b := φ.injective hfx
  subst x
  have hxA : b ∈ A := by
    rw [← haA]
    exact hx
  exact hbnot hxA

/-- Every coprime-order automorphism fixing the cyclic maximal generator has an
eigenvector of order `p` outside that cyclic subgroup.  This is the explicit
two-dimensional prime-layer calculation behind the Maschke complement step. -/
lemma exists_eigen_order_prime_not_mem_of_fixed_generator
    {H : Type*} [Group H] [Fintype H] {p e s m : ℕ} (hp : p.Prime) (hpodd : Odd p)
    {A : Subgroup H} [A.Normal] {a b : H}
    (haA : Subgroup.zpowers a = A)
    (horder : orderOf a = p ^ e)
    (he : 2 ≤ e)
    (hborder : orderOf b = p)
    (hbnot : b ∉ A)
    (hconj : b * a * b⁻¹ = a ^ s)
    (hcong : s ≡ 1 [MOD p ^ (e - 1)])
    (hsnotp : ¬ p ∣ s)
    (hgen : A ⊔ Subgroup.zpowers b = ⊤)
    (φ : MulAut H) (hφa : φ a = a)
    (hmcop : m.Coprime p) (hφm : φ ^ m = 1) :
    ∃ c : H, ∃ k : ℕ, c ∉ A ∧ orderOf c = p ∧ φ c = c ^ k ∧ ¬ p ∣ k ∧
    c * a * c⁻¹ = a ^ s := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  let q : ℕ := p ^ (e - 1)
  let a0 : H := a ^ q
  have hgenz : Subgroup.zpowers a ⊔ Subgroup.zpowers b = ⊤ := by
    rw [haA]
    exact hgen
  have hsne0 : s ≠ 0 := by
    intro hs0
    exact hsnotp (hs0.symm ▸ dvd_zero p)
  obtain ⟨ha0order, ha0central⟩ :=
    central_prime_layer_of_conj_exponent hp he horder hcong hsne0 hconj hgenz
  have ha0A : a0 ∈ A := by
    dsimp [a0]
    rw [← haA]
    exact Subgroup.npow_mem_zpowers a q
  have hφa0 : φ a0 = a0 := by
    dsimp [a0]
    calc φ (a ^ q) = (φ a) ^ q := map_pow φ a q
      _ = a ^ q := by rw [hφa]
  have hφbnot : φ b ∉ A := not_mem_of_mulAut_mem_of_fixed_generator haA φ hφa hbnot
  have hφborder : orderOf (φ b) = p := by
    rw [φ.orderOf_eq b, hborder]
  have hφbp : (φ b) ^ p = 1 := by
    rw [← hφborder]
    exact pow_orderOf_eq_one (φ b)
  obtain ⟨v, t, hform⟩ := exists_prime_layer_form_of_pow_eq_one hp hpodd haA horder he
    hborder hconj hcong hsnotp hgen hφbp
  change φ b = b ^ v * a0 ^ t at hform
  have hpnotv : ¬ p ∣ v := by
    intro hpv
    obtain ⟨w, hw⟩ := hpv
    have hvpow1 : b ^ v = 1 := by
      calc b ^ v = b ^ (p * w) := by rw [hw]
        _ = (b ^ p) ^ w := pow_mul b p w
        _ = 1 := by
          have hbP : b ^ p = 1 := by
            rw [← hborder]
            exact pow_orderOf_eq_one b
          rw [hbP, one_pow]
    have hφbA : φ b ∈ A := by
      rw [hform, hvpow1, one_mul]
      exact A.pow_mem ha0A t
    exact hφbnot hφbA
  let k : ℕ := v % p
  have hklt : k < p := by
    dsimp [k]
    exact Nat.mod_lt v hp.pos
  have hkne0 : k ≠ 0 := by
    dsimp [k]
    intro hk0
    exact hpnotv (Nat.dvd_of_mod_eq_zero hk0)
  have hkpos : 0 < k := Nat.pos_of_ne_zero hkne0
  have hpnotk : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt hkpos hklt
  have hvmod : v ≡ k [MOD p] := by
    dsimp [k]
    have hz : (v : ZMod p) = ((v % p : ℕ) : ZMod p) := (ZMod.natCast_mod v p).symm
    exact (ZMod.natCast_eq_natCast_iff v (v % p) p).mp hz
  have hvpowk : b ^ v = b ^ k := by
    rw [pow_eq_pow_iff_modEq, hborder]
    exact hvmod
  by_cases hv1 : v ≡ 1 [MOD p]
  · have htr0 : a0 ^ t = 1 := central_translation_trivial_of_unipotent hp ha0order
      hborder φ hφa0 hform hv1 hmcop hφm
    have hφbeigen : φ b = b ^ k := by
      calc φ b = b ^ v * a0 ^ t := hform
        _ = b ^ v := by rw [htr0, mul_one]
        _ = b ^ k := hvpowk
    exact ⟨b, k, hbnot, hborder, hφbeigen, hpnotk, hconj⟩
  · have hkne1 : k ≠ 1 := by
      intro hk1
      apply hv1
      calc v ≡ k [MOD p] := hvmod
        _ = 1 := by rw [hk1]
    have hkge2 : 2 ≤ k := by omega
    obtain ⟨c, hcnot, hcorder, hφc, hconjc⟩ := exists_eigenvector_of_nonunipotent_form hp
      ha0order hborder ha0central ha0A hbnot φ hφa0 hform hvpowk hkge2 hklt hconj
    exact ⟨c, k, hcnot, hcorder, hφc, hpnotk, hconjc⟩


/-- In the modular (nonabelian) alternative, a coprime eigen-action that moves
the eigenvector is impossible.  Hence the nonabelian alternative cannot occur
under a nontrivial action; equivalently, the eigenvector commutes with the
cyclic maximal generator. -/
lemma commute_of_moved_eigenvector_of_prime_layer
    {H : Type*} [Group H] [Fintype H] {p e s k : ℕ} (hp : p.Prime) (hpodd : Odd p)
    {a c : H} (he : 2 ≤ e)
    (hordera : orderOf a = p ^ e)
    (hcong : s ≡ 1 [MOD p ^ (e - 1)])
    (hsnotp : ¬ p ∣ s)
    (hca : c * a * c⁻¹ = a ^ s)
    (hcorder : orderOf c = p)
    (ha0order : orderOf (a ^ (p ^ (e - 1))) = p)
    (ha0central : ∀ z : H, Commute (a ^ (p ^ (e - 1))) z)
    (φ : MulAut H) (hφa : φ a = a) (hφc : φ c = c ^ k)
    (hφcne : φ c ≠ c) :
    Commute a c := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  by_contra hnotcomm
  have hsge1 : 1 ≤ s := by
    by_contra hs0lt
    have hs0 : s = 0 := by omega
    exact hsnotp (hs0.symm ▸ dvd_zero p)
  let q : ℕ := p ^ (e - 1)
  let u : H := a ^ (s - 1)
  have hca_factor : c * a * c⁻¹ = u * a := by
    calc c * a * c⁻¹ = a ^ s := hca
      _ = a ^ ((s - 1) + 1) := by
        congr 1
        omega
      _ = a ^ (s - 1) * a := by rw [pow_add, pow_one]
  have hq_dvd : q ∣ s - 1 := by
    exact (Nat.modEq_iff_dvd' hsge1).mp hcong.symm
  obtain ⟨w, hw⟩ := hq_dvd
  have hu_eq_a0pow : u = (a ^ q) ^ w := by
    dsimp [u]
    calc a ^ (s - 1) = a ^ (q * w) := by rw [hw]
      _ = (a ^ q) ^ w := pow_mul a q w
  have hcentral : ∀ z : H, Commute u z := by
    intro z
    rw [hu_eq_a0pow]
    exact (ha0central z).pow_left w
  have hune : u ≠ 1 := by
    intro hu1
    apply hnotcomm
    have hca_plain : c * a * c⁻¹ = a := by
      rw [hu1, one_mul] at hca_factor
      exact hca_factor
    have hmul : c * a = a * c := by
      calc c * a = (c * a * c⁻¹) * c := by group
        _ = a * c := by rw [hca_plain]
    exact hmul.symm
  have hup : u ^ p = 1 := by
    rw [hu_eq_a0pow]
    calc ((a ^ q) ^ w) ^ p = (a ^ q) ^ (w * p) := (pow_mul (a ^ q) w p).symm
      _ = (a ^ q) ^ (p * w) := by rw [mul_comm]
      _ = ((a ^ q) ^ p) ^ w := pow_mul (a ^ q) p w
      _ = 1 := by
        have h0p : (a ^ (p ^ (e - 1))) ^ p = 1 := by
          calc (a ^ (p ^ (e - 1))) ^ p =
                (a ^ (p ^ (e - 1))) ^ orderOf (a ^ (p ^ (e - 1))) := by
                  rw [ha0order]
            _ = 1 := pow_orderOf_eq_one (a ^ (p ^ (e - 1)))
        have h0pq : (a ^ q) ^ p = 1 := h0p
        rw [h0pq, one_pow]
  have huorder : orderOf u = p := orderOf_eq_prime hup hune
  have hcne : c ≠ 1 := by
    intro hc1
    have horder1 : orderOf c = 1 := by rw [hc1]; exact orderOf_one
    have hp1 : p = 1 := by rw [← hcorder, horder1]
    exact hp.ne_one hp1
  have hcpowpos : 0 < p ^ e := pow_pos hp.pos _
  have hconjpow : c ^ k * a * (c ^ k)⁻¹ = u ^ k * a := by
    simpa using conj_pow_pow_eq_central_factor_mul hcentral hca_factor 1 k
  have hucommutator : u = (c * a * c⁻¹) * a⁻¹ := by
    calc u = (u * a) * a⁻¹ := by group
      _ = (c * a * c⁻¹) * a⁻¹ := by rw [← hca_factor]
  have hφu_scale : φ u = u ^ k := by
    calc φ u = φ ((c * a * c⁻¹) * a⁻¹) := by rw [hucommutator]
      _ = (c ^ k * a * (c ^ k)⁻¹) * a⁻¹ := by
        simp [map_mul, map_inv, hφc, hφa]
      _ = (u ^ k * a) * a⁻¹ := by rw [hconjpow]
      _ = u ^ k := by group
  have hφu_fixed : φ u = u := by
    rw [hu_eq_a0pow]
    calc φ ((a ^ q) ^ w) = (φ (a ^ q)) ^ w := map_pow φ (a ^ q) w
      _ = ((φ a) ^ q) ^ w := by rw [map_pow]
      _ = (a ^ q) ^ w := by rw [hφa]
  have hukeq : u ^ k = u := by
    calc u ^ k = φ u := hφu_scale.symm
      _ = u := hφu_fixed
  have hkne0 : k ≠ 0 := by
    intro hk0
    have hφc1 : φ c = 1 := by
      rw [hφc, hk0, pow_zero]
    have hone : φ c = φ 1 := by
      rw [hφc1, map_one]
    exact hcne (φ.injective hone)
  have hkge1 : 1 ≤ k := Nat.pos_of_ne_zero hkne0
  have hknot1mod : ¬ k ≡ 1 [MOD p] := by
    intro hkmod
    apply hφcne
    have hcpow : c ^ k = c := by
      calc c ^ k = c ^ 1 := by
            rw [pow_eq_pow_iff_modEq, hcorder]
            exact hkmod
        _ = c := pow_one c
    rw [hφc, hcpow]
  have hpowsplit : u ^ k = u ^ (k - 1) * u := by
    calc u ^ k = u ^ ((k - 1) + 1) := by
          congr 1
          omega
      _ = u ^ (k - 1) * u := by rw [pow_add, pow_one]
  have hcancel : u ^ (k - 1) * u = 1 * u := by
    rw [← hpowsplit]
    rw [hukeq, one_mul]
  have hukm1 : u ^ (k - 1) = 1 := mul_right_cancel hcancel
  have hpdkm1 : p ∣ k - 1 := by
    rw [← huorder]
    exact orderOf_dvd_iff_pow_eq_one.mpr hukm1
  have h1modk : 1 ≡ k [MOD p] := (Nat.modEq_iff_dvd' hkge1).mpr hpdkm1
  exact hknot1mod h1modk.symm



/-- In a subgroup of prime index, any order-`p` element outside the subgroup
generates the whole group together with it. -/
lemma zpowers_join_eq_top_of_order_prime_not_mem
    {H : Type*} [Group H] [Fintype H] {p : ℕ} (hp : p.Prime)
    {A : Subgroup H} {c : H}
    (hAindex : A.index = p) (hcorder : orderOf c = p) (hcnot : c ∉ A) :
    A ⊔ Subgroup.zpowers c = ⊤ := by
  classical
  let C : Subgroup H := Subgroup.zpowers c
  have hinterCA : C ⊓ A = ⊥ := zpowers_inf_eq_bot_of_order_prime_not_mem hp hcorder hcnot
  have hinterAC : A ⊓ C = ⊥ := by
    rw [inf_comm]
    exact hinterCA
  let f : A × C → H := fun xz => (xz.1 : H) * (xz.2 : H)
  have hinj : Function.Injective f := by
    intro x y hxy
    exact Subgroup.mul_injective_of_disjoint (disjoint_iff.mpr hinterAC) hxy
  have hcardCnat : Nat.card C = p := by
    dsimp [C]
    rw [Nat.card_zpowers]
    exact hcorder
  have hcardC : Fintype.card C = p := by
    simpa [Nat.card_eq_fintype_card] using hcardCnat
  have hcardH : Fintype.card H = Fintype.card A * p := by
    have hnat := Subgroup.card_mul_index A
    rw [hAindex] at hnat
    repeat rw [Nat.card_eq_fintype_card] at hnat
    exact hnat.symm
  have hcarddom : Fintype.card (A × C) = Fintype.card H := by
    calc Fintype.card (A × C) = Fintype.card A * Fintype.card C := Fintype.card_prod A C
      _ = Fintype.card A * p := by rw [hcardC]
      _ = Fintype.card H := hcardH.symm
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcarddom⟩
  rw [Subgroup.eq_top_iff']
  intro x
  obtain ⟨⟨u, v⟩, huv⟩ := hbij.2 x
  have huA : (u : H) ∈ A ⊔ C := by
    exact (le_sup_left : A ≤ A ⊔ C) u.2
  have hvC : (v : H) ∈ A ⊔ C := by
    exact (le_sup_right : C ≤ A ⊔ C) v.2
  have hmem : (u : H) * (v : H) ∈ A ⊔ C := (A ⊔ C).mul_mem huA hvC
  change (u : H) * (v : H) = x at huv
  rwa [huv] at hmem


/-- A pair of cyclic generators whose join is the whole group also has closure
of the corresponding two-element set equal to the whole group. -/
lemma closure_pair_eq_top_of_zpowers_join
    {H : Type*} [Group H] {a c : H}
    (hgen : Subgroup.zpowers a ⊔ Subgroup.zpowers c = ⊤) :
    Subgroup.closure {a, c} = ⊤ := by
  have hset : ({a, c} : Set H) = {a} ∪ {c} := by
    ext x
    simp [or_comm]
  calc Subgroup.closure {a, c} = Subgroup.closure ({a} ∪ {c}) := by rw [hset]
    _ = Subgroup.closure {a} ⊔ Subgroup.closure {c} := Subgroup.closure_union _ _
    _ = Subgroup.zpowers a ⊔ Subgroup.zpowers c := by
      rw [Subgroup.zpowers_eq_closure a, Subgroup.zpowers_eq_closure c]
    _ = ⊤ := hgen

/-- An automorphism fixing both cyclic generators is the identity. -/
lemma mulAut_apply_eq_self_of_fixed_zpower_generators
    {H : Type*} [Group H] {a c : H} (φ : MulAut H)
    (hgen : Subgroup.zpowers a ⊔ Subgroup.zpowers c = ⊤)
    (hφa : φ a = a) (hφcfix : φ c = c) (x : H) :
    φ x = x := by
  have hclosure := closure_pair_eq_top_of_zpowers_join hgen
  have heq : (φ : H →* H) = MonoidHom.id H := by
    apply MonoidHom.eq_of_eqOn_dense hclosure
    intro x hx
    simp only [MonoidHom.coe_id, id_eq]
    simp at hx
    rcases hx with rfl | rfl
    · exact hφa
    · exact hφcfix
  exact congrFun (congrArg DFunLike.coe heq) x

/-- The structural output of the prime-layer calculation: in the presence of a
nontrivial coprime automorphism fixing the cyclic maximal generator, there is a
commuting order-`p` complement generator which is an eigenvector for that
automorphism. -/
lemma exists_commuting_eigenvector_of_prime_index_pgroup
    {H : Type*} [Group H] [Fintype H] {p e s m : ℕ} (hp : p.Prime) (hpodd : Odd p)
    {A : Subgroup H} [A.Normal] {a b : H}
    (haA : Subgroup.zpowers a = A)
    (horder : orderOf a = p ^ e)
    (he : 2 ≤ e)
    (hborder : orderOf b = p)
    (hbnot : b ∉ A)
    (hconj : b * a * b⁻¹ = a ^ s)
    (hcong : s ≡ 1 [MOD p ^ (e - 1)])
    (hsnotp : ¬ p ∣ s)
    (hAindex : A.index = p)
    (hgen : A ⊔ Subgroup.zpowers b = ⊤)
    (φ : MulAut H) (hφa : φ a = a)
    (hmcop : m.Coprime p) (hφm : φ ^ m = 1)
    (hnontriv : ∃ x : H, φ x ≠ x) :
    ∃ c : H, ∃ k : ℕ, c ∉ A ∧ orderOf c = p ∧
      Subgroup.zpowers a ⊓ Subgroup.zpowers c = ⊥ ∧
      Subgroup.zpowers a ⊔ Subgroup.zpowers c = ⊤ ∧
      Commute a c ∧ φ c = c ^ k ∧ c * a * c⁻¹ = a ^ s := by
  classical
  have hgenz : Subgroup.zpowers a ⊔ Subgroup.zpowers b = ⊤ := by
    rw [haA]
    exact hgen
  have hsne0 : s ≠ 0 := by
    intro hs0
    exact hsnotp (hs0.symm ▸ dvd_zero p)
  obtain ⟨ha0order, ha0central⟩ :=
    central_prime_layer_of_conj_exponent hp he horder hcong hsne0 hconj hgenz
  obtain ⟨c, k, hcnot, hcorder, hφc, hpnotk, hconjc⟩ :=
    exists_eigen_order_prime_not_mem_of_fixed_generator hp hpodd haA horder he
      hborder hbnot hconj hcong hsnotp hgen φ hφa hmcop hφm
  have hAindexz : (Subgroup.zpowers a).index = p := by
    rw [haA]
    exact hAindex
  have hcnotz : c ∉ Subgroup.zpowers a := by
    rw [haA]
    exact hcnot
  have hgenC : Subgroup.zpowers a ⊔ Subgroup.zpowers c = ⊤ :=
    zpowers_join_eq_top_of_order_prime_not_mem hp hAindexz hcorder hcnotz
  have hinterCA : Subgroup.zpowers c ⊓ Subgroup.zpowers a = ⊥ :=
    zpowers_inf_eq_bot_of_order_prime_not_mem hp hcorder hcnotz
  have hinter : Subgroup.zpowers a ⊓ Subgroup.zpowers c = ⊥ := by
    rw [inf_comm]
    exact hinterCA
  have hφcne : φ c ≠ c := by
    by_cases hfix : φ c = c
    · exfalso
      obtain ⟨x, hx⟩ := hnontriv
      exact hx (mulAut_apply_eq_self_of_fixed_zpower_generators φ hgenC hφa hfix x)
    · exact hfix
  have hcomm : Commute a c :=
    commute_of_moved_eigenvector_of_prime_layer hp hpodd he horder hcong hsnotp
      hconjc hcorder ha0order ha0central φ hφa hφc hφcne
  exact ⟨c, k, hcnot, hcorder, hinter, hgenC, hcomm, hφc, hconjc⟩


lemma mem_normal_sylow_of_orderOf_prime_power
    {G : Type*} [Group G] [Fintype G] {p e : ℕ} [Fact p.Prime]
    (P : Sylow p G) [hPnormal : (P : Subgroup G).Normal]
    {g : G} (hg : orderOf g = p ^ e) :
    g ∈ (P : Subgroup G) := by
  classical
  have hpgroup : IsPGroup p (Subgroup.zpowers g) := by
    apply IsPGroup.of_card (n := e)
    rw [Nat.card_zpowers]
    exact hg
  obtain ⟨Q, hle⟩ := IsPGroup.exists_le_sylow hpgroup
  letI := Sylow.unique_of_normal P hPnormal
  have hQP : Q = P := Subsingleton.elim Q P
  rw [hQP] at hle
  exact hle (Subgroup.mem_zpowers g)



lemma pow_pred_dvd_div_of_pow_dvd {p α n : ℕ} (hp : 0 < p) (hα : 1 ≤ α)
    (h : p ^ α ∣ n) :
    p ^ (α - 1) ∣ n / p := by
  obtain ⟨t, ht⟩ := h
  have hexp : p ^ α = p * p ^ (α - 1) := by
    calc p ^ α = p ^ ((α - 1) + 1) := by congr 1; omega
      _ = p ^ (α - 1) * p := pow_succ p (α - 1)
      _ = p * p ^ (α - 1) := mul_comm _ _
  have hn : n = p * (p ^ (α - 1) * t) := by
    rw [ht, hexp, mul_assoc]
  have hdiv : n / p = p ^ (α - 1) * t := Nat.div_eq_of_eq_mul_right hp hn
  exact ⟨t, hdiv⟩

lemma exists_prime_power_mem_normal_sylow_of_prime_index
    {G : Type*} [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (P : Sylow p G) [hPnormal : (P : Subgroup G).Normal]
    (x : G) (hindex : (Subgroup.zpowers x).index = p) :
    ∃ w : G, w ∈ Subgroup.zpowers x ∧ w ∈ (P : Subgroup G) ∧
      orderOf w = p ^ ((Nat.card G).factorization p - 1) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  let n : ℕ := Nat.card G
  let α : ℕ := n.factorization p
  let d : ℕ := p ^ (α - 1)
  have hn_eq : Nat.card (Subgroup.zpowers x) * p = n := by
    rw [← hindex]
    exact Subgroup.card_mul_index _
  have horderx_mul : orderOf x * p = n := by
    rw [← Nat.card_zpowers x]
    exact hn_eq
  have hp_dvd_n : p ∣ n := by
    rw [← horderx_mul]
    exact dvd_mul_left p (orderOf x)
  have hn_ne : n ≠ 0 := Nat.card_pos.ne'
  have hαpos : 1 ≤ α := by
    have hpos : 0 < n.factorization p := Nat.Prime.factorization_pos_of_dvd hp hn_ne hp_dvd_n
    exact hpos
  have hdvd_npow : p ^ α ∣ n := Nat.ordProj_dvd n p
  have hdvd_div : d ∣ n / p := pow_pred_dvd_div_of_pow_dvd hp.pos hαpos hdvd_npow
  have horderx_eq : orderOf x = n / p :=
    Nat.eq_div_of_mul_eq_right hp.ne_zero (by rw [mul_comm]; exact horderx_mul)
  have hdvd_order : d ∣ orderOf x := by
    rw [horderx_eq]
    exact hdvd_div
  let q : ℕ := orderOf x / d
  have hdpos : 0 < d := by
    dsimp [d]
    exact pow_pos hp.pos _
  have hdel_order : d ≤ orderOf x := Nat.le_of_dvd (orderOf_pos x) hdvd_order
  have hqpos : 0 < q := Nat.div_pos hdel_order hdpos
  have hq_dvd : q ∣ orderOf x := Nat.div_dvd_of_dvd hdvd_order
  let w : G := x ^ q
  have horderw : orderOf w = d := by
    calc orderOf w = orderOf x / q := orderOf_pow_of_dvd hqpos.ne' hq_dvd
      _ = d := Nat.div_div_self hdvd_order (orderOf_pos x).ne'
  refine ⟨w, ?_, ?_, ?_⟩
  · exact Subgroup.npow_mem_zpowers x q
  · exact mem_normal_sylow_of_orderOf_prime_power P horderw
  · exact horderw



lemma cyclic_prime_power_subgroupOf_sylow
    {G : Type*} [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (P : Sylow p G)
    (x w : G) (hindex : (Subgroup.zpowers x).index = p)
    (hwP : w ∈ (P : Subgroup G))
    (horderw : orderOf w = p ^ ((Nat.card G).factorization p - 1)) :
    IsCyclic ((Subgroup.zpowers w).subgroupOf (P : Subgroup G)) ∧
      ((Subgroup.zpowers w).subgroupOf (P : Subgroup G)).Normal ∧
      ((Subgroup.zpowers w).subgroupOf (P : Subgroup G)).index = p ∧
      (∀ z : (Subgroup.zpowers w).subgroupOf (P : Subgroup G),
        ((z : P) : G) ∈ Subgroup.zpowers w) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  let n : ℕ := Nat.card G
  let α : ℕ := n.factorization p
  let A : Subgroup G := Subgroup.zpowers w
  let A0 : Subgroup P := A.subgroupOf (P : Subgroup G)
  have hAle : A ≤ (P : Subgroup G) := Subgroup.zpowers_le_of_mem hwP
  have hcardA : Nat.card A = p ^ (α - 1) := by
    dsimp [A]
    rw [Nat.card_zpowers]
    exact horderw
  have hcardA0 : Nat.card A0 = p ^ (α - 1) := by
    have hc := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hAle).toEquiv
    rw [hc]
    exact hcardA
  have hcardP : Nat.card P = p ^ α := by
    change Nat.card (P : Subgroup G) = p ^ α
    rw [← P.card_eq_multiplicity]
  have hαpos : 1 ≤ α := by
    have hn_eq : Nat.card (Subgroup.zpowers x) * p = n := by
      rw [← hindex]
      exact Subgroup.card_mul_index _
    have hp_dvd_n : p ∣ n := by
      rw [← hn_eq]
      exact dvd_mul_left p _
    exact Nat.Prime.factorization_pos_of_dvd hp Nat.card_pos.ne' hp_dvd_n
  have hindexA0 : A0.index = p := by
    have hmul := Subgroup.card_mul_index A0
    rw [hcardA0, hcardP] at hmul
    have hexp : p ^ α = p ^ (α - 1) * p := by
      calc p ^ α = p ^ ((α - 1) + 1) := by congr 1; omega
        _ = p ^ (α - 1) * p := pow_succ p (α - 1)
    rw [hexp] at hmul
    have hpos : 0 < p ^ (α - 1) := pow_pos hp.pos _
    exact Nat.mul_left_cancel hpos hmul
  have hnormal : A0.Normal := by
    exact normal_of_prime_index_in_pgroup hp (P.isPGroup) A0 hindexA0
  have hcyclic : IsCyclic A0 := by
    exact (Subgroup.subgroupOfEquivOfLe hAle).isCyclic.mpr (Subgroup.isCyclic_zpowers w)
  change IsCyclic A0 ∧ A0.Normal ∧ A0.index = p ∧
    (∀ z : A0, ((z : P) : G) ∈ Subgroup.zpowers w)
  refine ⟨hcyclic, hnormal, hindexA0, ?_⟩
  intro z
  exact z.2


lemma orderOf_pow_prime_pred {H : Type*} [Group H] [Fintype H]
    {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) {a : H}
    (horder : orderOf a = p ^ e) :
    orderOf (a ^ (p ^ (e - 1))) = p := by
  have hgcd : (orderOf a).gcd (p ^ (e - 1)) = p ^ (e - 1) := by
    rw [horder]
    exact Nat.gcd_eq_right (pow_dvd_pow p (by omega : e - 1 ≤ e))
  calc orderOf (a ^ (p ^ (e - 1))) = orderOf a / (orderOf a).gcd (p ^ (e - 1)) :=
        orderOf_pow a
    _ = p ^ e / p ^ (e - 1) := by
      have hgcd' : (p ^ e).gcd (p ^ (e - 1)) = p ^ (e - 1) := by
        rw [← horder]
        exact hgcd
      rw [horder, hgcd']
    _ = p := by
      have hexp : p ^ e = p ^ (e - 1) * p := by
        calc p ^ e = p ^ ((e - 1) + 1) := by congr 1; omega
          _ = p ^ (e - 1) * p := pow_succ p (e - 1)
      rw [hexp]
      exact Nat.mul_div_cancel_left p (pow_pos hp.pos _)

/-- The commutative case of the prime-layer eigenvector calculation. -/
lemma exists_eigen_order_prime_not_mem_of_fixed_generator_commutative
    {H : Type*} [Group H] [Fintype H] {p e m : ℕ} (hp : p.Prime)
    {A : Subgroup H} {a b : H}
    (hcommH : IsMulCommutative H)
    (haA : Subgroup.zpowers a = A)
    (horder : orderOf a = p ^ e)
    (he : 1 ≤ e)
    (hborder : orderOf b = p)
    (hbnot : b ∉ A)
    (hgen : A ⊔ Subgroup.zpowers b = ⊤)
    (φ : MulAut H) (hφa : φ a = a)
    (hmcop : m.Coprime p) (hφm : φ ^ m = 1) :
    ∃ c : H, ∃ k : ℕ, c ∉ A ∧ orderOf c = p ∧ φ c = c ^ k ∧ ¬ p ∣ k := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  let q : ℕ := p ^ (e - 1)
  let a0 : H := a ^ q
  have ha0order : orderOf a0 = p := by
    dsimp [a0, q]
    exact orderOf_pow_prime_pred hp he horder
  have hcommutes : ∀ x y : H, x * y = y * x := isMulCommutative_iff.mp hcommH
  have ha0central : ∀ z : H, Commute a0 z := by
    intro z
    exact hcommutes a0 z
  have ha0A : a0 ∈ A := by
    dsimp [a0]
    rw [← haA]
    exact Subgroup.npow_mem_zpowers a q
  have hφa0 : φ a0 = a0 := by
    dsimp [a0]
    calc φ (a ^ q) = (φ a) ^ q := map_pow φ a q
      _ = a ^ q := by rw [hφa]
  have hφbnot : φ b ∉ A := not_mem_of_mulAut_mem_of_fixed_generator haA φ hφa hbnot
  obtain ⟨i, j, hform0⟩ := exists_pow_mul_pow_eq_of_sup_eq_top haA hgen (φ b)
  let v : ℕ := j
  have hφborder : orderOf (φ b) = p := by
    rw [φ.orderOf_eq b, hborder]
  have hφbp : (φ b) ^ p = 1 := by
    rw [← hφborder]
    exact pow_orderOf_eq_one (φ b)
  have hcommpow : (b ^ j * a ^ i) ^ p = (b ^ j) ^ p * (a ^ i) ^ p :=
    (show Commute (b ^ j) (a ^ i) from hcommutes _ _).mul_pow p
  have hbjp : (b ^ j) ^ p = 1 := by
    calc (b ^ j) ^ p = b ^ (j * p) := (pow_mul b j p).symm
      _ = b ^ (p * j) := by rw [mul_comm]
      _ = (b ^ p) ^ j := pow_mul b p j
      _ = 1 := by
        have hbP : b ^ p = 1 := by
          rw [← hborder]
          exact pow_orderOf_eq_one b
        rw [hbP, one_pow]
  have haip : (a ^ i) ^ p = 1 := by
    have hxpow : (b ^ j * a ^ i) ^ p = 1 := by rwa [← hform0]
    rw [hcommpow, hbjp, one_mul] at hxpow
    exact hxpow
  have haip_exp : a ^ (p * i) = 1 := by
    calc a ^ (p * i) = a ^ (i * p) := by rw [mul_comm]
      _ = (a ^ i) ^ p := pow_mul a i p
      _ = 1 := haip
  have hpedvd : p ^ e ∣ p * i := by
    rw [← horder]
    exact orderOf_dvd_iff_pow_eq_one.mpr haip_exp
  have hqdiv : q ∣ i := by
    dsimp [q]
    exact dvd_prime_power_pred_of_prime_power_dvd_mul hp he hpedvd
  obtain ⟨t, ht⟩ := hqdiv
  have haipow : a ^ i = a0 ^ t := by
    calc a ^ i = a ^ (q * t) := by rw [ht]
      _ = (a ^ q) ^ t := pow_mul a q t
      _ = a0 ^ t := rfl
  have hform : φ b = b ^ v * a0 ^ t := by
    calc φ b = b ^ j * a ^ i := hform0
      _ = b ^ j * a0 ^ t := by rw [haipow]
      _ = b ^ v * a0 ^ t := rfl
  change φ b = b ^ v * a0 ^ t at hform
  have hpnotv : ¬ p ∣ v := by
    intro hpv
    obtain ⟨w, hw⟩ := hpv
    have hvpow1 : b ^ v = 1 := by
      calc b ^ v = b ^ (p * w) := by rw [hw]
        _ = (b ^ p) ^ w := pow_mul b p w
        _ = 1 := by
          have hbP : b ^ p = 1 := by
            rw [← hborder]
            exact pow_orderOf_eq_one b
          rw [hbP, one_pow]
    have hφbA : φ b ∈ A := by
      rw [hform, hvpow1, one_mul]
      exact A.pow_mem ha0A t
    exact hφbnot hφbA
  let k : ℕ := v % p
  have hklt : k < p := by
    dsimp [k]
    exact Nat.mod_lt v hp.pos
  have hkne0 : k ≠ 0 := by
    dsimp [k]
    intro hk0
    exact hpnotv (Nat.dvd_of_mod_eq_zero hk0)
  have hkpos : 0 < k := Nat.pos_of_ne_zero hkne0
  have hpnotk : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt hkpos hklt
  have hvmod : v ≡ k [MOD p] := by
    dsimp [k]
    have hz : (v : ZMod p) = ((v % p : ℕ) : ZMod p) := (ZMod.natCast_mod v p).symm
    exact (ZMod.natCast_eq_natCast_iff v (v % p) p).mp hz
  have hvpowk : b ^ v = b ^ k := by
    rw [pow_eq_pow_iff_modEq, hborder]
    exact hvmod
  by_cases hv1 : v ≡ 1 [MOD p]
  · have htr0 : a0 ^ t = 1 := central_translation_trivial_of_unipotent hp ha0order
      hborder φ hφa0 hform hv1 hmcop hφm
    have hφbeigen : φ b = b ^ k := by
      calc φ b = b ^ v * a0 ^ t := hform
        _ = b ^ v := by rw [htr0, mul_one]
        _ = b ^ k := hvpowk
    exact ⟨b, k, hbnot, hborder, hφbeigen, hpnotk⟩
  · have hkne1 : k ≠ 1 := by
      intro hk1
      apply hv1
      calc v ≡ k [MOD p] := hvmod
        _ = 1 := by rw [hk1]
    have hkge2 : 2 ≤ k := by omega
    have hconjb : b * a * b⁻¹ = a ^ 1 := by
      calc b * a * b⁻¹ = a * b * b⁻¹ := by rw [hcommutes b a]
        _ = a := by group
        _ = a ^ 1 := (pow_one a).symm
    obtain ⟨c, hcnot, hcorder, hφc, -⟩ := exists_eigenvector_of_nonunipotent_form hp
      ha0order hborder ha0central ha0A hbnot φ hφa0 hform hvpowk hkge2 hklt hconjb
    exact ⟨c, k, hcnot, hcorder, hφc, hpnotk⟩


/-- Internal cyclic-maximal `p`-group structure under a nontrivial coprime
automorphism fixing the maximal cyclic subgroup pointwise. -/
lemma exists_direct_eigen_decomposition_of_prime_index_pgroup
    {H : Type*} [Group H] [Fintype H] {p m : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (hpH : IsPGroup p H) (A : Subgroup H) [IsCyclic A] [A.Normal]
    (hAindex : A.index = p) (hnoncyc : ¬ IsCyclic H)
    (φ : MulAut H) (hfixA : ∀ z : H, z ∈ A → φ z = z)
    (hmcop : m.Coprime p) (hφm : φ ^ m = 1)
    (hnontriv : ∃ x : H, φ x ≠ x) :
    ∃ a c : H, ∃ e k : ℕ,
      Subgroup.zpowers a = A ∧ orderOf a = p ^ e ∧ 1 ≤ e ∧
      orderOf c = p ∧ c ∉ A ∧
      Subgroup.zpowers a ⊓ Subgroup.zpowers c = ⊥ ∧
      Subgroup.zpowers a ⊔ Subgroup.zpowers c = ⊤ ∧
      Commute a c ∧ φ a = a ∧ φ c = c ^ k ∧ ¬ k ≡ 1 [MOD p] := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, hbnot, hborder⟩ :=
    exists_order_prime_not_mem_of_prime_index_pgroup hp hpodd hpH A hAindex hnoncyc
  have hgenA : A ⊔ Subgroup.zpowers b = ⊤ :=
    sup_zpowers_eq_top_of_prime_index hp A hAindex hbnot
  by_cases hcommH : IsMulCommutative H
  · obtain ⟨e0, hcardA0, -⟩ :=
      exists_card_pow_of_prime_index_pgroup hp hpH A hAindex
    have he0ge1 : 1 ≤ e0 := by
      by_contra hlt
      have he00 : e0 = 0 := by omega
      have hcardA1 : Nat.card A = 1 := by
        rw [hcardA0, he00]
        simp
      have hcm : Nat.card A * p = Nat.card H := by
        rw [← hAindex]
        exact Subgroup.card_mul_index A
      have hcardHp : Nat.card H = p := by
        rw [← hcm, hcardA1, one_mul]
      exact hnoncyc (isCyclic_of_prime_card hcardHp)
    obtain ⟨a0, hag⟩ := IsCyclic.exists_generator (α := A)
    have hztop : Subgroup.zpowers a0 = ⊤ := (Subgroup.zpowers a0).eq_top_iff'.mpr hag
    let a : H := a0
    have haA : Subgroup.zpowers a = A := zpowers_coe_eq_of_zpowers_eq_top (A := A) hztop
    have horder : orderOf a = p ^ e0 := by
      dsimp [a]
      rw [Subgroup.orderOf_coe]
      rw [orderOf_eq_card_of_forall_mem_zpowers hag, hcardA0]
    have haMem : a ∈ A := by
      rw [← haA]
      exact Subgroup.mem_zpowers a
    have hφa : φ a = a := hfixA a haMem
    have hgenz : Subgroup.zpowers a ⊔ Subgroup.zpowers b = ⊤ := by
      rw [haA]
      exact hgenA
    obtain ⟨c, k, hcnot, hcorder, hφc, hpnotk⟩ :=
      exists_eigen_order_prime_not_mem_of_fixed_generator_commutative hp hcommH haA horder
        he0ge1 hborder hbnot hgenA φ hφa hmcop hφm
    have hgenC : Subgroup.zpowers a ⊔ Subgroup.zpowers c = ⊤ := by
      rw [haA]
      exact sup_zpowers_eq_top_of_prime_index hp A hAindex hcnot
    have hcnotz : c ∉ Subgroup.zpowers a := by
      rw [haA]
      exact hcnot
    have hinterCA : Subgroup.zpowers c ⊓ Subgroup.zpowers a = ⊥ :=
      zpowers_inf_eq_bot_of_order_prime_not_mem hp hcorder hcnotz
    have hinter : Subgroup.zpowers a ⊓ Subgroup.zpowers c = ⊥ := by
      rw [inf_comm]
      exact hinterCA
    have hcomm : Commute a c := isMulCommutative_iff.mp hcommH a c
    have hknotmod : ¬ k ≡ 1 [MOD p] := by
      intro hkmod
      have hcpow : c ^ k = c := by
        calc c ^ k = c ^ 1 := by
              rw [pow_eq_pow_iff_modEq, hcorder]
              exact hkmod
          _ = c := pow_one c
      have hfix : φ c = c := by rw [hφc, hcpow]
      obtain ⟨x, hx⟩ := hnontriv
      exact hx (mulAut_apply_eq_self_of_fixed_zpower_generators φ hgenC hφa hfix x)
    exact ⟨a, c, e0, k, haA, horder, he0ge1, hcorder, hcnot, hinter, hgenC, hcomm,
      hφa, hφc, hknotmod⟩
  · obtain ⟨a, e, s, haA, horder, he, hconj, hcong, hsnotp⟩ :=
      cyclic_prime_index_conj_exponent_ambient hp hpodd hpH A hAindex hcommH b hbnot
    have haMem : a ∈ A := by
      rw [← haA]
      exact Subgroup.mem_zpowers a
    have hφa : φ a = a := hfixA a haMem
    have hgenz : Subgroup.zpowers a ⊔ Subgroup.zpowers b = ⊤ := by
      rw [haA]
      exact hgenA
    obtain ⟨c, k, hcnot, hcorder, hinter, hgenC, hcomm, hφc, -⟩ :=
      exists_commuting_eigenvector_of_prime_index_pgroup hp hpodd haA horder he
        hborder hbnot hconj hcong hsnotp hAindex hgenA φ hφa hmcop hφm hnontriv
    have hknotmod : ¬ k ≡ 1 [MOD p] := by
      intro hkmod
      have hcpow : c ^ k = c := by
        calc c ^ k = c ^ 1 := by
              rw [pow_eq_pow_iff_modEq, hcorder]
              exact hkmod
          _ = c := pow_one c
      have hfix : φ c = c := by rw [hφc, hcpow]
      obtain ⟨x, hx⟩ := hnontriv
      exact hx (mulAut_apply_eq_self_of_fixed_zpower_generators φ hgenC hφa hfix x)
    exact ⟨a, c, e, k, haA, horder, (by omega : 1 ≤ e), hcorder, hcnot, hinter, hgenC, hcomm,
      hφa, hφc, hknotmod⟩


lemma mulAut_conjNormal_apply_eq_self_of_commute
    {G : Type*} [Group G] {P : Subgroup G} [P.Normal] {y z : G}
    (hcomm : Commute z y) (hz : z ∈ P) :
    MulAut.conjNormal (G := G) (H := P) y ⟨z, hz⟩ = ⟨z, hz⟩ := by
  apply Subtype.ext
  simp only [MulAut.conjNormal_apply]
  have hyz : y * z = z * y := hcomm.symm.eq
  calc y * z * y⁻¹ = (z * y) * y⁻¹ := by rw [hyz]
    _ = z := by group

lemma map_zpowers_subtype {G : Type*} [Group G] {P : Subgroup G} (a : P) :
    (Subgroup.zpowers a).map P.subtype = Subgroup.zpowers (a : G) := by
  rw [MonoidHom.map_zpowers]
  rfl

lemma zpowers_pair_sup_subtype_eq {G : Type*} [Group G] {P : Subgroup G}
    {a c : P}
    (hgen : Subgroup.zpowers a ⊔ Subgroup.zpowers c = ⊤) :
    Subgroup.zpowers (a : G) ⊔ Subgroup.zpowers (c : G) = P := by
  have hmapsup : ((Subgroup.zpowers a ⊔ Subgroup.zpowers c).map P.subtype) =
      (Subgroup.zpowers a).map P.subtype ⊔ (Subgroup.zpowers c).map P.subtype :=
    Subgroup.map_sup _ _ _
  rw [hgen, Subgroup.map_top, map_zpowers_subtype, map_zpowers_subtype] at hmapsup
  rw [Subgroup.range_subtype] at hmapsup
  exact hmapsup.symm

lemma zpowers_pair_inf_subtype_eq_bot {G : Type*} [Group G] {P : Subgroup G}
    {a c : P}
    (hinter : Subgroup.zpowers a ⊓ Subgroup.zpowers c = ⊥) :
    Subgroup.zpowers (a : G) ⊓ Subgroup.zpowers (c : G) = ⊥ := by
  apply le_antisymm
  · intro x hx
    rcases hx with ⟨hxa, hxc⟩
    have hxamap : x ∈ (Subgroup.zpowers a).map P.subtype := by
      rw [map_zpowers_subtype]
      exact hxa
    have hxcmap : x ∈ (Subgroup.zpowers c).map P.subtype := by
      rw [map_zpowers_subtype]
      exact hxc
    obtain ⟨za, hza, hfza⟩ := Subgroup.mem_map.mp hxamap
    obtain ⟨zc, hzc, hfzc⟩ := Subgroup.mem_map.mp hxcmap
    have hzac : za = zc := by
      apply Subtype.coe_injective
      exact hfza.trans hfzc.symm
    have hzinf : za ∈ Subgroup.zpowers a ⊓ Subgroup.zpowers c := ⟨hza, hzac ▸ hzc⟩
    rw [hinter] at hzinf
    have za1 : za = 1 := hzinf
    change x = 1
    calc x = (za : G) := hfza.symm
      _ = 1 := by rw [za1]; rfl
  · exact bot_le

/-- If `y` generates `K` in the ambient group, the corresponding element of the
subgroup type generates `K` internally. -/
lemma zpowers_subtype_eq_top_of_zpowers_eq
    {G : Type*} [Group G] {K : Subgroup G} {y : G}
    (hyK : Subgroup.zpowers y = K) :
    let yK : K := ⟨y, by rw [← hyK]; exact Subgroup.mem_zpowers y⟩
    Subgroup.zpowers yK = ⊤ := by
  classical
  let yK : K := ⟨y, by rw [← hyK]; exact Subgroup.mem_zpowers y⟩
  change Subgroup.zpowers yK = ⊤
  rw [Subgroup.eq_top_iff']
  intro z
  have hzG : (z : G) ∈ Subgroup.zpowers y := by
    rw [hyK]
    exact z.2
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hzG
  apply Subgroup.mem_zpowers_iff.mpr
  refine ⟨n, ?_⟩
  apply Subtype.ext
  change ((yK : K) ^ n : K) = (z : G)
  change ((yK : G) ^ n) = (z : G)
  exact hn

lemma commute_of_mulAut_conjNormal_apply_eq_self
    {G : Type*} [Group G] {P : Subgroup G} [P.Normal] {y : G}
    {z : P} (h : MulAut.conjNormal (G := G) (H := P) y z = z) :
    Commute (z : G) y := by
  have hv := congrArg Subtype.val h
  have hconj : y * (z : G) * y⁻¹ = (z : G) := by
    simpa [MulAut.conjNormal_apply] using hv
  calc (z : G) * y = (y * (z : G) * y⁻¹) * y := by rw [hconj]
    _ = y * (z : G) := by group

/-- A generating complement element that moves no element of a normal Sylow
subgroup makes the whole ambient group nilpotent. -/
lemma exists_moved_sylow_element_of_nonnilpotent
    {G : Type*} [Group G] [Fintype G] {p : ℕ} [Fact p.Prime]
    (P : Sylow p G) [P.Normal] {K : Subgroup G} [IsCyclic K] {y : G}
    (hcomp : Subgroup.IsComplement' (P : Subgroup G) K)
    (hyK : Subgroup.zpowers y = K)
    (hnonnil : ¬ Group.IsNilpotent G) :
    ∃ z : P, MulAut.conjNormal (G := G) (H := (P : Subgroup G)) y z ≠ z := by
  classical
  by_contra hnone
  push_neg at hnone
  apply hnonnil
  have hymem : y ∈ K := by
    rw [← hyK]
    exact Subgroup.mem_zpowers y
  let yK : K := ⟨y, hymem⟩
  have hytop : Subgroup.zpowers yK = ⊤ := by
    dsimp [yK]
    exact zpowers_subtype_eq_top_of_zpowers_eq hyK
  have hcenty : yK ∈ centralizerIn (P : Subgroup G) K := by
    rw [mem_centralizerIn]
    intro z
    exact (commute_of_mulAut_conjNormal_apply_eq_self (hnone z)).eq
  have hZtop : centralizerIn (P : Subgroup G) K = ⊤ := by
    apply top_le_iff.mp
    rw [← hytop]
    exact Subgroup.zpowers_le_of_mem hcenty
  have hcentral : ∀ f : K, f ∈ centralizerIn (P : Subgroup G) K := by
    intro f
    rw [hZtop]
    trivial
  haveI : Group.IsNilpotent P := IsPGroup.isNilpotent P.isPGroup
  exact Group.nilpotent_of_mulEquiv
    (mulEquivProdOfCentralisingComplement (G := G) hcomp hcentral)


lemma odd_of_maxPrimeFac_of_nonnilpotent
    {G : Type*} [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (hmax : (Nat.card G).maxPrimeFac = p)
    (hnonnil : ¬ Group.IsNilpotent G) : Odd p := by
  classical
  by_cases hp2 : p = 2
  · exfalso
    apply hnonnil
    have hn1 : Nat.card G ≠ 1 := by
      intro h1
      have hm : (Nat.card G).maxPrimeFac = 1 := by
        rw [h1]
        exact Nat.maxPrimeFac_one
      rw [hmax] at hm
      exact hp.ne_one hm
    have hminprime : (Nat.card G).minFac.Prime := Nat.minFac_prime hn1
    have hmindvd : (Nat.card G).minFac ∣ Nat.card G := Nat.minFac_dvd _
    have hminle : (Nat.card G).minFac ≤ p := by
      have hle := Nat.le_maxPrimeFac Nat.card_pos.ne' hminprime hmindvd
      rwa [hmax] at hle
    have hmin2 : (Nat.card G).minFac = 2 := by
      have hge := hminprime.two_le
      rw [hp2] at hminle
      omega
    have hpg : IsPGroup 2 G := by
      have hp2prime : Nat.Prime 2 := hp2 ▸ hp
      have hmax2 : (Nat.card G).maxPrimeFac = 2 := hp2 ▸ hmax
      exact isPGroup_of_minFac_eq_maxPrimeFac G hp2prime hmin2 hmax2
    exact IsPGroup.isNilpotent hpg
  · exact hp.odd_of_ne_two hp2

lemma mulAut_conjNormal_apply_eq_self_of_commute_subtype
    {G : Type*} [Group G] {P : Subgroup G} [P.Normal] {y : G} {z : P}
    (hcomm : Commute (z : G) y) :
    MulAut.conjNormal (G := G) (H := P) y z = z := by
  apply Subtype.ext
  simp only [MulAut.conjNormal_apply]
  have hyz : y * (z : G) = (z : G) * y := hcomm.symm.eq
  calc y * (z : G) * y⁻¹ = ((z : G) * y) * y⁻¹ := by rw [hyz]
    _ = (z : G) := by group

/-- HLM Theorem 3.1, full trichotomy. -/
theorem thm31_trichotomy
    (G : Type u) [Group G] [Fintype G] {p : ℕ} (hp : p.Prime)
    (hmax : (Nat.card G).maxPrimeFac = p)
    (x : G) (hindex : (Subgroup.zpowers x).index = p) :
    ∃ P : Sylow p G, ∃ F : Subgroup G,
      (P : Subgroup G).Normal ∧ Subgroup.IsComplement' (P : Subgroup G) F ∧
      IsCyclic F ∧
        (IsCyclic P ∨ Group.IsNilpotent G ∨
          PrimeIndexCase3 p (P : Subgroup G) F) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, K, hPnormal, hcomp, hKcyc, hKX⟩ := thm31_split G hp hmax x hindex
  refine ⟨P, K, hPnormal, hcomp, hKcyc, ?_⟩
  by_cases hPcyclic : IsCyclic P
  · exact Or.inl hPcyclic
  · by_cases hnil : Group.IsNilpotent G
    · exact Or.inr (Or.inl hnil)
    · refine Or.inr (Or.inr ?_)
      have hpodd : Odd p := odd_of_maxPrimeFac_of_nonnilpotent hp hmax hnil
      obtain ⟨y, hyK⟩ := (Subgroup.isCyclic_iff_exists_zpowers_eq K).mp hKcyc
      obtain ⟨w, hwX, hwP, horderw⟩ :=
        exists_prime_power_mem_normal_sylow_of_prime_index hp P x hindex
      have hA0props := cyclic_prime_power_subgroupOf_sylow hp P x w hindex hwP horderw
      let A0 : Subgroup P := (Subgroup.zpowers w).subgroupOf (P : Subgroup G)
      rcases hA0props with ⟨hA0cyc, hA0normal, hA0index, hA0mem⟩
      letI : IsCyclic A0 := hA0cyc
      letI : A0.Normal := hA0normal
      let φ : MulAut P := MulAut.conjNormal (G := G) (H := (P : Subgroup G)) y
      have hymemK : y ∈ K := by
        rw [← hyK]
        exact Subgroup.mem_zpowers y
      have hyX : y ∈ Subgroup.zpowers x := hKX hymemK
      have hfixA : ∀ z : P, z ∈ A0 → φ z = z := by
        intro z hz
        let zA : A0 := ⟨z, hz⟩
        have hzW : ((zA : P) : G) ∈ Subgroup.zpowers w := hA0mem zA
        have hzX : ((zA : P) : G) ∈ Subgroup.zpowers x :=
          (Subgroup.zpowers_le_of_mem hwX) hzW
        have hcomm : Commute (z : G) y := by
          change Commute (((zA : P) : G)) y
          exact commute_of_mem_zpowers_of_commute (Commute.refl x) hzX hyX
        dsimp [φ]
        exact mulAut_conjNormal_apply_eq_self_of_commute_subtype hcomm
      have hcardFidx : Nat.card K = (P : Subgroup G).index := hcomp.card_right
      have hcopidx : (Nat.card P).Coprime (P : Subgroup G).index := P.card_coprime_index
      have hcopPK : (Nat.card P).Coprime (Nat.card K) := by
        rw [hcardFidx]
        exact hcopidx
      have hn_eq : Nat.card K = Nat.card K := rfl
      have hαpos : 1 ≤ (Nat.card G).factorization p := by
        have hnmul : Nat.card (Subgroup.zpowers x) * p = Nat.card G := by
          rw [← hindex]
          exact Subgroup.card_mul_index _
        have hpdvd : p ∣ Nat.card G := by
          rw [← hnmul]
          exact dvd_mul_left p _
        exact Nat.Prime.factorization_pos_of_dvd hp Nat.card_pos.ne' hpdvd
      have hcardPpow : Nat.card P = p ^ (Nat.card G).factorization p := by
        change Nat.card (P : Subgroup G) = _
        rw [← P.card_eq_multiplicity]
      have hpcopK : p.Coprime (Nat.card K) := by
        rw [hcardPpow] at hcopPK
        exact Nat.Coprime.coprime_dvd_left (dvd_pow_self p (by omega : (Nat.card G).factorization p ≠ 0)) hcopPK
      have hmcop : (Nat.card K).Coprime p := hpcopK.symm
      have hφm : φ ^ (Nat.card K) = 1 := by
        have hmapdiv : orderOf φ ∣ orderOf y :=
          orderOf_map_dvd (MulAut.conjNormal (G := G) (H := (P : Subgroup G))) y
        have hydiv : orderOf y ∣ Nat.card K := by
          have h := orderOf_dvd_natCard (⟨y, hymemK⟩ : K)
          change orderOf ((⟨y, hymemK⟩ : K) : G) ∣ Nat.card K
          rw [Subgroup.orderOf_coe]
          exact h
        have hdiv : orderOf φ ∣ Nat.card K := hmapdiv.trans hydiv
        exact orderOf_dvd_iff_pow_eq_one.mp hdiv
      have hnontriv : ∃ z : P, φ z ≠ z := by
        dsimp [φ]
        exact exists_moved_sylow_element_of_nonnilpotent P hcomp hyK hnil
      obtain ⟨a, c, e, k, haA, hordera, he, hcorder, hcnot, hinter, hgenC,
        hcommac, hφa, hφc, hknot⟩ :=
        exists_direct_eigen_decomposition_of_prime_index_pgroup hp hpodd P.isPGroup A0
          hA0index hPcyclic φ hfixA hmcop hφm hnontriv
      -- transport the internal direct decomposition to the ambient group
      let aG : G := a
      let cG : G := c
      have hsupG : Subgroup.zpowers aG ⊔ Subgroup.zpowers cG = (P : Subgroup G) := by
        dsimp [aG, cG]
        exact zpowers_pair_sup_subtype_eq hgenC
      have hinterG : Subgroup.zpowers aG ⊓ Subgroup.zpowers cG = ⊥ := by
        dsimp [aG, cG]
        exact zpowers_pair_inf_subtype_eq_bot hinter
      have hcommG : Commute aG cG := by
        have hv := congrArg Subtype.val hcommac.eq
        dsimp [aG, cG]
        exact hv
      have horderaG : orderOf aG = p ^ e := by
        dsimp [aG]
        rw [Subgroup.orderOf_coe]
        exact hordera
      have hcorderG : orderOf cG = p := by
        dsimp [cG]
        rw [Subgroup.orderOf_coe]
        exact hcorder
      have hya : y * aG * y⁻¹ = aG := by
        have hv := congrArg Subtype.val hφa
        dsimp [aG]
        simpa [φ, MulAut.conjNormal_apply] using hv
      have hyc : y * cG * y⁻¹ = cG ^ k := by
        have hv := congrArg Subtype.val hφc
        dsimp [cG]
        simpa [φ, MulAut.conjNormal_apply] using hv
      have hycop : (orderOf y).Coprime p := by
        have hydiv : orderOf y ∣ Nat.card K := by
          have h := orderOf_dvd_natCard (⟨y, hymemK⟩ : K)
          change orderOf ((⟨y, hymemK⟩ : K) : G) ∣ Nat.card K
          rw [Subgroup.orderOf_coe]
          exact h
        exact Nat.Coprime.coprime_dvd_left hydiv hmcop
      refine ⟨hPnormal, hcomp, aG, cG, y, e + 1, k, hsupG, hyK, ?_, ?_, hcorderG,
        hycop, hcommG, hinterG, hya, hyc, hknot⟩
      · omega
      · calc orderOf aG = p ^ e := horderaG
          _ = p ^ ((e + 1) - 1) := by congr 1


lemma exists_mul_add_pow_one_add (m d j : ℕ) (hqq : m ∣ d * d) :
    ∃ t : ℕ, (1 + d) ^ j = 1 + j * d + t * m := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨r, hr⟩ := hqq
      refine ⟨j * r + t * (1 + d), ?_⟩
      calc (1 + d) ^ (j + 1) = (1 + d) ^ j * (1 + d) := pow_succ (1 + d) j
        _ = (1 + j * d + t * m) * (1 + d) := by rw [ht]
        _ = 1 + (j + 1) * d + (j * r + t * (1 + d)) * m := by
          have hd : d * d = m * r := hr
          nlinarith

/-- Scale an outside prime-order generator so that its conjugation exponent on
the cyclic maximal subgroup is the standard modular-group exponent. -/
lemma conjugation_exponent_normal_form_of_noncommute
    {H : Type*} [Group H] [Fintype H] {p e s : ℕ} (hp : p.Prime) (hpodd : Odd p)
    {a b : H} (he : 2 ≤ e)
    (horder : orderOf a = p ^ e)
    (hconj : b * a * b⁻¹ = a ^ s)
    (hcong : s ≡ 1 [MOD p ^ (e - 1)])
    (hsnotp : ¬ p ∣ s)
    (hnotcomm : ¬ Commute a b) :
    ∃ j : ℕ, p.Coprime j ∧
      (b ^ j) * a * (b ^ j)⁻¹ = a ^ (1 + p ^ (e - 1)) := by
  classical
  let q : ℕ := p ^ (e - 1)
  have hsge1 : 1 ≤ s := by
    by_contra hlt
    have hs0 : s = 0 := by omega
    exact hsnotp (hs0.symm ▸ dvd_zero p)
  have hqpos : 0 < q := pow_pos hp.pos _
  have hdvdsub : q ∣ s - 1 := by
    dsimp [q]
    exact (Nat.modEq_iff_dvd' hsge1).mp hcong.symm
  obtain ⟨l, hl⟩ := hdvdsub
  have hs_eq : s = 1 + q * l := by
    calc s = 1 + (s - 1) := by omega
      _ = 1 + q * l := by rw [hl]
  have hpq : p * q = p ^ e := by
    dsimp [q]
    calc p * p ^ (e - 1) = p ^ 1 * p ^ (e - 1) := by rw [pow_one]
      _ = p ^ (1 + (e - 1)) := (pow_add p 1 (e - 1)).symm
      _ = p ^ e := by congr 1; omega
  have hqq : p ^ e ∣ (q * l) * (q * l) := by
    have hqsq : p ^ e ∣ q * q := by
      have hqqpow : q * q = p ^ (2 * (e - 1)) := by
        dsimp [q]
        rw [← pow_add, ← two_mul]
      rw [hqqpow]
      exact pow_dvd_pow p (by omega)
    exact hqsq.trans ⟨l * l, by ring⟩
  have hplnot : ¬ p ∣ l := by
    intro hpl
    apply hnotcomm
    obtain ⟨u, hu⟩ := hpl
    have hcongfull : s ≡ 1 [MOD p ^ e] := by
      have hsform : s = 1 + u * p ^ e := by
        calc s = 1 + q * l := hs_eq
          _ = 1 + q * (p * u) := by rw [hu]
          _ = 1 + u * p ^ e := by
            congr 1
            calc q * (p * u) = (p * q) * u := by ring
              _ = p ^ e * u := by rw [hpq]
              _ = u * p ^ e := mul_comm _ _
      rw [hsform]
      exact (Nat.modEq_zero_iff_dvd.mpr ⟨u, by rw [mul_comm]⟩).add_left 1
    have hconjplain : b * a * b⁻¹ = a := by
      calc b * a * b⁻¹ = a ^ s := hconj
        _ = a ^ 1 := by
          rw [pow_eq_pow_iff_modEq, horder]
          exact hcongfull
        _ = a := pow_one a
    have hmul : b * a = a * b := by
      calc b * a = (b * a * b⁻¹) * b := by group
        _ = a * b := by rw [hconjplain]
    exact hmul.symm
  have hlcop : l.Coprime p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hplnot).symm
  obtain ⟨j, hjmod⟩ := exists_mul_modEq_of_coprime_prime hp (d := l) (t := 1) hlcop
  have hjcop' : p.Coprime j := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro hdiv
    have hzeroj : j ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hdiv
    have hzeroprod : j * l ≡ 0 [MOD p] := by
      have hmul := hzeroj.mul_right l
      simpa using hmul
    have h10 : (1 : ℕ) ≡ 0 [MOD p] := hjmod.trans hzeroprod
    exact hp.ne_one (Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp h10))
  refine ⟨j, hjcop', ?_⟩
  obtain ⟨t, ht⟩ := exists_mul_add_pow_one_add (p ^ e) (q * l) j hqq
  have hsj : s ^ j = 1 + j * (q * l) + t * p ^ e := by
    rw [hs_eq]
    exact ht
  have hjpos : 0 < j := by
    by_contra hnot
    have hj0 : j = 0 := by omega
    rw [hj0] at hjmod
    simp at hjmod
    exact hp.ne_one (Nat.dvd_one.mp (Nat.modEq_zero_iff_dvd.mp hjmod))
  have hlpos : 0 < l := Nat.pos_of_ne_zero (fun hl0 => hplnot (hl0.symm ▸ dvd_zero p))
  have hjlpos : 1 ≤ j * l := Nat.succ_le_of_lt (Nat.mul_pos hjpos hlpos)
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_dvd' hjlpos).mp hjmod
  have hjl : j * l = 1 + p * u := by omega
  have hsjnorm : s ^ j = (1 + q) + (u + t) * p ^ e := by
    nlinarith [hsj, hjl, hpq]
  have hpe1 : a ^ (p ^ e) = 1 := by
    rw [← horder]
    exact pow_orderOf_eq_one a
  have hpow_congr : a ^ (s ^ j) = a ^ (1 + q) := by
    calc a ^ (s ^ j) = a ^ ((1 + q) + (u + t) * p ^ e) := by rw [hsjnorm]
      _ = a ^ (1 + q) * a ^ ((u + t) * p ^ e) := by rw [pow_add]
      _ = a ^ (1 + q) * (a ^ (p ^ e)) ^ (u + t) := by
        congr 1
        rw [mul_comm (u + t) (p ^ e), pow_mul]
      _ = a ^ (1 + q) := by rw [hpe1, one_pow, mul_one]
  have hφ : (MulAut.conj b) a = a ^ s := hconj
  have hiter : ((MulAut.conj b) ^ j) a = a ^ (s ^ j) :=
    mulAut_pow_apply_eq_pow (MulAut.conj b) a s j hφ
  have hact : (MulAut.conj (b ^ j)) a = a ^ (1 + q) := by
    calc (MulAut.conj (b ^ j)) a = ((MulAut.conj b) ^ j) a := by rw [map_pow]
      _ = a ^ (s ^ j) := hiter
      _ = a ^ (1 + q) := hpow_congr
  change (b ^ j) * a * (b ^ j)⁻¹ = a ^ (1 + q)
  exact hact

/-- A coprime power of a finite-order element generates the same cyclic
subgroup. -/
lemma zpowers_pow_eq_zpowers_of_orderOf_coprime
    {H : Type*} [Group H] [Fintype H] {b : H} {j : ℕ}
    (h : (orderOf b).Coprime j) :
    Subgroup.zpowers (b ^ j) = Subgroup.zpowers b := by
  classical
  have hbjorder : orderOf (b ^ j) = orderOf b := h.orderOf_pow
  apply Subgroup.eq_of_le_of_card_ge
  · exact Subgroup.zpowers_le_of_mem (Subgroup.npow_mem_zpowers b j)
  · rw [Nat.card_zpowers, Nat.card_zpowers, hbjorder]

/-- **Gorenstein 5.3.4, cyclic-maximal odd `p`-group classification.**  This is
the project's own proof of the classification input used in HLM Theorem 3.1.
The modular alternative is recorded by the equivalent standard conjugation
exponent `1 + p^(e-1)`. -/
theorem pgroup_cyclic_index_p
    {H : Type*} [Group H] [Fintype H] {p : ℕ} (hp : p.Prime) (hpodd : Odd p)
    (hpH : IsPGroup p H) (A : Subgroup H) [IsCyclic A]
    (hAindex : A.index = p) :
    IsCyclic H ∨
      (∃ a b : H, ∃ e : ℕ,
        Subgroup.zpowers a = A ∧ orderOf a = p ^ e ∧ orderOf b = p ∧ b ∉ A ∧
        Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ ∧
        Subgroup.zpowers a ⊔ Subgroup.zpowers b = ⊤ ∧ Commute a b) ∨
      (∃ a b : H, ∃ e : ℕ,
        Subgroup.zpowers a = A ∧ orderOf a = p ^ e ∧ 2 ≤ e ∧ orderOf b = p ∧ b ∉ A ∧
        Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ ∧
        Subgroup.zpowers a ⊔ Subgroup.zpowers b = ⊤ ∧ ¬ Commute a b ∧
        b * a * b⁻¹ = a ^ (1 + p ^ (e - 1))) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : A.Normal := normal_of_prime_index_in_pgroup hp hpH A hAindex
  by_cases hcy : IsCyclic H
  · exact Or.inl hcy
  · obtain ⟨e0, hcardA0, hcardH0⟩ :=
      exists_card_pow_of_prime_index_pgroup hp hpH A hAindex
    obtain ⟨b0, hb0not, hb0order⟩ :=
      exists_order_prime_not_mem_of_prime_index_pgroup hp hpodd hpH A hAindex hcy
    have hb0interA : Subgroup.zpowers b0 ⊓ A = ⊥ :=
      zpowers_inf_eq_bot_of_order_prime_not_mem hp hb0order hb0not
    have hgenAb0 : A ⊔ Subgroup.zpowers b0 = ⊤ :=
      sup_zpowers_eq_top_of_prime_index hp A hAindex hb0not
    by_cases he1 : e0 = 1
    · -- the elementary abelian order-`p²` case
      have hcommH : IsMulCommutative H := by
        have hcardsq : Nat.card H = p ^ 2 := by
          rw [hcardH0, he1]
        exact IsPGroup.isMulCommutative_of_card_eq_prime_sq hcardsq
      obtain ⟨a0, hag⟩ := IsCyclic.exists_generator (α := A)
      let a : H := a0
      have hztop : Subgroup.zpowers a0 = ⊤ := (Subgroup.zpowers a0).eq_top_iff'.mpr hag
      have haA : Subgroup.zpowers a = A := zpowers_coe_eq_of_zpowers_eq_top (A := A) hztop
      have hordera : orderOf a = p ^ 1 := by
        dsimp [a]
        rw [Subgroup.orderOf_coe, orderOf_eq_card_of_forall_mem_zpowers hag, hcardA0, he1]
      have hgen : Subgroup.zpowers a ⊔ Subgroup.zpowers b0 = ⊤ := by
        rw [haA]
        exact hgenAb0
      have hinterCA : Subgroup.zpowers b0 ⊓ Subgroup.zpowers a = ⊥ := by
        rw [haA]
        exact hb0interA
      have hinter : Subgroup.zpowers a ⊓ Subgroup.zpowers b0 = ⊥ := by
        rw [inf_comm]
        exact hinterCA
      refine Or.inr (Or.inl ⟨a, b0, 1, haA, hordera, hb0order, hb0not, hinter, hgen, ?_⟩)
      exact isMulCommutative_iff.mp hcommH a b0
    · -- exponent at least two: use the conjugation exponent data
      have he0ge2 : 2 ≤ e0 := by
        have he0ne0 : e0 ≠ 0 := by
          intro he00
          have hcardprime : Nat.card H = p := by
            rw [hcardH0, he00]
            simp
          exact hcy (isCyclic_of_prime_card hcardprime)
        omega
      have hcardbig : p ^ 2 ≤ Nat.card A := by
        rw [hcardA0]
        exact pow_le_pow_right₀ hp.pos he0ge2
      obtain ⟨a, e, s, haA, hordera, he, hconj, hcong, hsnotp⟩ :=
        exists_conj_exponent_data_of_prime_index_pgroup hp hpodd hpH A hAindex hcardbig b0 hb0not
      have hgen : Subgroup.zpowers a ⊔ Subgroup.zpowers b0 = ⊤ := by
        rw [haA]
        exact hgenAb0
      have hinterCA : Subgroup.zpowers b0 ⊓ Subgroup.zpowers a = ⊥ := by
        rw [haA]
        exact hb0interA
      have hinter : Subgroup.zpowers a ⊓ Subgroup.zpowers b0 = ⊥ := by
        rw [inf_comm]
        exact hinterCA
      by_cases hcommab : Commute a b0
      · exact Or.inr (Or.inl ⟨a, b0, e, haA, hordera, hb0order, hb0not, hinter, hgen, hcommab⟩)
      · obtain ⟨j, hjcop, hnormalconj⟩ :=
          conjugation_exponent_normal_form_of_noncommute hp hpodd he hordera hconj hcong hsnotp hcommab
        let b : H := b0 ^ j
        have hordercop : (orderOf b0).Coprime j := by
          rw [hb0order]
          exact hjcop
        have hbjorder : orderOf b = p := by
          dsimp [b]
          rw [hordercop.orderOf_pow, hb0order]
        have hzpow : Subgroup.zpowers b = Subgroup.zpowers b0 := by
          dsimp [b]
          exact zpowers_pow_eq_zpowers_of_orderOf_coprime hordercop
        have hbjnot : b ∉ A := by
          intro hbjmem
          have hzle : Subgroup.zpowers b ≤ A := Subgroup.zpowers_le_of_mem hbjmem
          rw [hzpow] at hzle
          exact hb0not (hzle (Subgroup.mem_zpowers b0))
        have hgenj : Subgroup.zpowers a ⊔ Subgroup.zpowers b = ⊤ := by
          rw [hzpow]
          exact hgen
        have hinterj : Subgroup.zpowers a ⊓ Subgroup.zpowers b = ⊥ := by
          rw [hzpow]
          exact hinter
        have hnotcommj : ¬ Commute a b := by
          intro hcj
          apply hcommab
          -- since the power generates the same cyclic subgroup, `b0` is a power of `b`
          have hb0mem : b0 ∈ Subgroup.zpowers b := by
            rw [hzpow]
            exact Subgroup.mem_zpowers b0
          exact commute_of_mem_zpowers_of_commute hcj (Subgroup.mem_zpowers a) hb0mem
        exact Or.inr (Or.inr ⟨a, b, e, haA, hordera, he, hbjorder, hbjnot, hinterj, hgenj,
          hnotcommj, hnormalconj⟩)

/-- The encoded Theorem 3.1 input is now proved. -/
theorem thm31Statement_proved : Thm31Statement.{u} := by
  intro G instG instF r hmax x hindex
  by_cases hcard1 : Nat.card G = 1
  · have hf1 : Fintype.card G = 1 := by
      rw [← Nat.card_eq_fintype_card]
      exact hcard1
    obtain ⟨g0, hg0⟩ := Fintype.card_eq_one_iff.mp hf1
    haveI : Subsingleton G := ⟨fun a b => by rw [hg0 a, hg0 b]⟩
    let P : Sylow r G := default
    have htop : (P : Subgroup G) = ⊤ := by
      rw [Subgroup.eq_top_iff']
      intro z
      have hz1 : z = 1 := Subsingleton.elim z 1
      rw [hz1]
      exact one_mem _
    refine ⟨P, ⊥, ?_, ?_, inferInstance, Or.inr (Or.inl Group.isNilpotent_of_subsingleton)⟩
    · rw [htop]
      infer_instance
    · rw [htop]
      exact Subgroup.isComplement'_top_bot
  · have hmaxN : (Nat.card G).maxPrimeFac = r := by
      rw [Nat.card_eq_fintype_card]
      exact hmax
    have hnpos : 0 < Nat.card G := Nat.card_pos
    have hn1 : 1 < Nat.card G := by omega
    have hp : r.Prime := by
      have hmaxprime := Nat.prime_maxPrimeFac_of_one_lt (n := Nat.card G) hn1
      rw [← hmaxN]
      exact hmaxprime
    exact thm31_trichotomy G hp hmaxN x hindex

/-- The residual `q²` theorem, with the final prime-index input instantiated. -/
theorem main (G : Type u) [Group G] [Fintype G] : ResidualQ2Statement G :=
  main_conditional_v3 thm31Statement_proved G

end PsiQ2
