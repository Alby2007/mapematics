import PsiQ2.Thm9

/-!
# The Amiri–Jafarian Amiri–Isaacs cyclic-maximality theorem

This file formalizes the published theorem that cyclic groups are the unique
maximizers of the element-order sum among finite groups of a fixed order.  The
proof follows the openly accessible reproduction of the AAI proof in Adler
Vieira Marques's 2020 University of Brasília master's dissertation, *Sobre a
soma das ordens de elementos de um grupo finito*, Chapter 2, Section 2.1
(Lemmas A–D and Theorem I).  The exact source provenance and the small
packaging differences are recorded in `docs/aai_proof_map.md`.

No part of the published statement is assumed.  In particular,
`aaiStatement_proved` is a proof of the proposition previously used as the
explicit input `H_AAI`, and `main_conditional_v3` consequently retains only
the prime-index trichotomy input.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

variable {G : Type u} [Group G] [Fintype G]



lemma card_le_psi (H : Type*) [Group H] [Fintype H] :
    Fintype.card H ≤ psi H := by
  dsimp [psi]
  calc
    Fintype.card H = ∑ _g : H, 1 := by simp
    _ ≤ ∑ g : H, orderOf g := by
      exact Finset.sum_le_sum (fun g _ => orderOf_pos g)

lemma card_lt_psi_of_nontrivial (H : Type*) [Group H] [Fintype H] [Nontrivial H] :
    Fintype.card H < psi H := by
  obtain ⟨g, hg⟩ := exists_ne (1 : H)
  dsimp [psi]
  calc
    Fintype.card H = ∑ _x : H, 1 := by simp
    _ < ∑ x : H, orderOf x := by
      refine Finset.sum_lt_sum (fun x _ => orderOf_pos x) ?_
      refine ⟨g, Finset.mem_univ g, ?_⟩
      have hneorder : orderOf g ≠ 1 := by
        intro h1
        exact hg (orderOf_eq_one_iff.mp h1)
      have hpos : 0 < orderOf g := orderOf_pos g
      omega

/-- Complement-coset form of AAI Lemma A.  In the source, for a normal cyclic
Sylow subgroup `P` and a coset `Px` of order `m` in `G/P`,
`ψ(Px) ≤ m ψ(P)`, with equality exactly when the representative centralizes
`P`.  Here the coset representative is an element `f` of a coprime complement;
its order is the quotient-coset order under the canonical quotient/complement
isomorphism.  The theorem also records the pointwise equality case. -/
theorem sum_coset_le_orderOf_mul_psi
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hcard : Nat.card P = p ^ a)
    (hcop : (Nat.card P).Coprime (Nat.card F)) (f : F) :
    (∑ x : P, orderOf ((x : G) * (f : G))) ≤ orderOf (f : G) * psi P ∧
      ((∑ x : P, orderOf ((x : G) * (f : G))) = orderOf (f : G) * psi P ↔
        f ∈ centralizerIn P F) := by
  classical
  have hcardFT : Fintype.card P = p ^ a := by
    simpa [Nat.card_eq_fintype_card] using hcard
  have hp1card : 1 < Fintype.card P := by
    rw [hcardFT]
    exact Nat.one_lt_pow (show a ≠ 0 by omega) hp.one_lt
  have : Nontrivial P := Fintype.one_lt_card_iff_nontrivial.mp hp1card
  have hcardlt : Fintype.card P < psi P := card_lt_psi_of_nontrivial P
  by_cases hf : f ∈ centralizerIn P F
  · have hcopFT : (Fintype.card P).Coprime (Fintype.card F) := by
      simpa [Nat.card_eq_fintype_card] using hcop
    have hsum := sum_orderOf_coset_eq_psi_mul_of_mem_centralizerIn
      (P := P) (F := F) hcopFT hf
    constructor
    · rw [hsum, mul_comm]
    · constructor
      · intro _
        exact hf
      · intro _
        rw [hsum, mul_comm]
  · have hfp := conj_action_fixedPointFree_of_not_mem_centralizerIn
      (P := P) (F := F) hp ha hcard hcop hf
    have hsum := sum_orderOf_coset_eq_card_mul_of_fixedPointFree
      (P := P) (F := F) f hfp
    constructor
    · rw [hsum]
      calc
        Fintype.card P * orderOf (f : G) ≤ psi P * orderOf (f : G) :=
          Nat.mul_le_mul_right (orderOf (f : G)) hcardlt.le
        _ = orderOf (f : G) * psi P := mul_comm _ _
    · constructor
      · intro heq
        exfalso
        have hordpos : 0 < orderOf (f : G) := orderOf_pos (f : G)
        have hlt : Fintype.card P * orderOf (f : G) < psi P * orderOf (f : G) :=
          (Nat.mul_lt_mul_right hordpos).mpr hcardlt
        rw [hsum, mul_comm (orderOf (f : G)) (psi P)] at heq
        exact hlt.ne heq
      · intro hfc
        exact (hf hfc).elim



/-- Complement form of AAI Corollary B, obtained by summing the preceding
coset estimate over the complement representatives.  Equality holds exactly
when every complement element centralizes the normal cyclic Sylow subgroup. -/
theorem psi_le_mul_complement_and_eq_iff_centralizer
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hcard : Nat.card P = p ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F)) :
    psi G ≤ psi P * psi F ∧
      (psi G = psi P * psi F ↔ centralizerIn P F = ⊤) := by
  classical
  have hsumG : psi G = ∑ f : F, ∑ x : P, orderOf ((x : G) * (f : G)) := by
    calc
      psi G = ∑ x : P, ∑ f : F, orderOf ((x : G) * (f : G)) :=
        psi_eq_sum_prod_of_isComplement hcomp
      _ = ∑ f : F, ∑ x : P, orderOf ((x : G) * (f : G)) := Finset.sum_comm
  have hpoint : ∀ f : F,
      (∑ x : P, orderOf ((x : G) * (f : G))) ≤ orderOf (f : G) * psi P ∧
        ((∑ x : P, orderOf ((x : G) * (f : G))) = orderOf (f : G) * psi P ↔
          f ∈ centralizerIn P F) := by
    intro f
    exact sum_coset_le_orderOf_mul_psi (P := P) (F := F) hp ha hcard hcop f
  have hsumorders : (∑ f : F, orderOf (f : G)) = psi F := by
    dsimp [psi]
    refine Finset.sum_congr rfl ?_
    intro f _
    exact Subgroup.orderOf_coe f
  have hsumbound : (∑ f : F, orderOf (f : G) * psi P) = psi P * psi F := by
    calc
      (∑ f : F, orderOf (f : G) * psi P) = (∑ f : F, orderOf (f : G)) * psi P := by
        exact (Finset.sum_mul Finset.univ (fun f : F => orderOf (f : G)) (psi P)).symm
      _ = psi F * psi P := by rw [hsumorders]
      _ = psi P * psi F := mul_comm _ _
  have hlesum : (∑ f : F, ∑ x : P, orderOf ((x : G) * (f : G))) ≤
      ∑ f : F, orderOf (f : G) * psi P :=
    Finset.sum_le_sum (fun f _ => (hpoint f).1)
  have hle : psi G ≤ psi P * psi F := by
    rw [hsumG, ← hsumbound]
    exact hlesum
  have hsum_eq_iff_all : (∑ f : F, ∑ x : P, orderOf ((x : G) * (f : G))) =
        (∑ f : F, orderOf (f : G) * psi P) ↔
      centralizerIn P F = ⊤ := by
    constructor
    · intro heqsum
      rw [Subgroup.eq_top_iff']
      intro f
      by_contra hf
      have hstrict : (∑ x : P, orderOf ((x : G) * (f : G))) < orderOf (f : G) * psi P := by
        refine lt_of_le_of_ne (hpoint f).1 ?_
        intro hcoeq
        exact hf ((hpoint f).2.mp hcoeq)
      have hlt : (∑ g : F, ∑ x : P, orderOf ((x : G) * (g : G))) <
          ∑ g : F, orderOf (g : G) * psi P := by
        exact Finset.sum_lt_sum (fun g _ => (hpoint g).1) ⟨f, Finset.mem_univ f, hstrict⟩
      exact hlt.ne heqsum
    · intro htop
      refine Finset.sum_congr rfl ?_
      intro f _
      have hf : f ∈ centralizerIn P F := by
        rw [htop]
        exact trivial
      exact (hpoint f).2.mpr hf
  constructor
  · exact hle
  · constructor
    · intro heq
      apply hsum_eq_iff_all.mp
      calc
        (∑ f : F, ∑ x : P, orderOf ((x : G) * (f : G))) = psi G := hsumG.symm
        _ = psi P * psi F := heq
        _ = ∑ f : F, orderOf (f : G) * psi P := hsumbound.symm
    · intro htop
      have heqsum := hsum_eq_iff_all.mpr htop
      calc
        psi G = ∑ f : F, ∑ x : P, orderOf ((x : G) * (f : G)) := hsumG
        _ = ∑ f : F, orderOf (f : G) * psi P := heqsum
        _ = psi P * psi F := hsumbound

lemma centralizerIn_eq_top_iff_central {P F : Subgroup G} [IsCyclic P]
    (hcomp : Subgroup.IsComplement' P F) :
    centralizerIn P F = ⊤ ↔ P ≤ Subgroup.center G := by
  constructor
  · intro hZ x hx
    rw [Subgroup.mem_center_iff]
    intro g
    obtain ⟨⟨p, f⟩, rfl⟩ := hcomp.2 g
    let xp : P := ⟨x, hx⟩
    let : CommGroup P := IsCyclic.commGroup (α := P)
    have hpxP : p * xp = xp * p := mul_comm _ _
    have hpx : (p : G) * x = x * (p : G) := congrArg Subtype.val hpxP
    have hfcent : f ∈ centralizerIn P F := by
      rw [hZ]
      exact trivial
    have hfx : x * (f : G) = (f : G) * x := (mem_centralizerIn.mp hfcent) xp
    calc
      ((p : G) * (f : G)) * x = (p : G) * ((f : G) * x) := by group
      _ = (p : G) * (x * (f : G)) := by rw [← hfx]
      _ = ((p : G) * x) * (f : G) := by group
      _ = (x * (p : G)) * (f : G) := by rw [hpx]
      _ = x * ((p : G) * (f : G)) := by group
  · intro hPcenter
    rw [Subgroup.eq_top_iff']
    intro f
    rw [mem_centralizerIn]
    intro x
    have hc := Subgroup.mem_center_iff.mp (hPcenter x.2) (f : G)
    exact hc.symm

/-- AAI Corollary B in quotient form: for a normal cyclic Sylow `p`-subgroup
`P`, `ψ(G) ≤ ψ(P) ψ(G/P)`, with equality exactly when `P` is central in `G`.
This is the statement used by the induction in the main AAI proof. -/
theorem psi_sylow_factor_bound {p : ℕ} (hp : p.Prime) (hpG : p ∣ Nat.card G)
    (P : Sylow p G) [P.Normal] [IsCyclic P] :
    psi G ≤ psi P * psi (G ⧸ (P : Subgroup G)) ∧
      (psi G = psi P * psi (G ⧸ (P : Subgroup G)) ↔
        (P : Subgroup G) ≤ Subgroup.center G) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨F, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime (P.card_coprime_index)
  have hcardFidx : Nat.card F = (P : Subgroup G).index := hcomp.card_right
  have hcop : (Nat.card P).Coprime (Nat.card F) := by
    rw [hcardFidx]
    exact P.card_coprime_index
  let a : ℕ := (Nat.card G).factorization p
  have ha : 0 < a := hp.factorization_pos_of_dvd Nat.card_pos.ne' hpG
  have hcardP : Nat.card P = p ^ a := P.card_eq_multiplicity
  obtain ⟨hle, heqZ⟩ := psi_le_mul_complement_and_eq_iff_centralizer
    (P := (P : Subgroup G)) (F := F) hp ha hcardP hcomp hcop
  let e : (G ⧸ (P : Subgroup G)) ≃* F := hcomp.symm.QuotientMulEquiv
  have hpsiQ : psi (G ⧸ (P : Subgroup G)) = psi F := psi_mulEquiv e
  refine ⟨?_, ?_⟩
  · rwa [hpsiQ]
  · rw [hpsiQ]
    exact heqZ.trans (centralizerIn_eq_top_iff_central (P := (P : Subgroup G)) (F := F) hcomp)


/-- The normalizer-index argument in the main AAI proof.  If the cyclic
subgroup generated by `x` has index below the largest prime `p`, then a cyclic
Sylow `p`-subgroup contained in it is normal.  Unlike the residual-`q²`
application, no oddness hypothesis is needed. -/
lemma sylow_normal_of_le_zpowers_prime_index {p : ℕ} (hp : p.Prime)
    (x : G) (hlt : (Subgroup.zpowers x).index < p)
    (P : Sylow p G) (hPC : (P : Subgroup G) ≤ Subgroup.zpowers x) :
    P.Normal := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let C : Subgroup G := Subgroup.zpowers x
  let N : Subgroup G := Subgroup.normalizer ((P : Subgroup G) : Set G)
  have hCN : C ≤ N := by
    dsimp [C, N]
    exact le_normalizer_of_le_of_isCyclic hPC
  have hdividx : N.index ∣ C.index := Subgroup.index_dvd_of_le hCN
  have hle : N.index ≤ C.index := Nat.le_of_dvd (Subgroup.index_pos) hdividx
  have hNlt : N.index < p := lt_of_le_of_lt hle hlt
  have hcardEq : Nat.card (Sylow p G) = N.index := by
    dsimp [N]
    exact Sylow.card_eq_index_normalizer P
  have hmod : N.index ≡ 1 [MOD p] := by
    rw [← hcardEq]
    exact card_sylow_modEq_one p G
  have hmoddef : N.index % p = 1 % p := hmod
  have h1p : 1 < p := hp.one_lt
  have hmodm : N.index % p = 1 := by
    rw [Nat.mod_eq_of_lt h1p] at hmoddef
    exact hmoddef
  have hq : N.index / p < 2 := by
    rw [Nat.div_lt_iff_lt_mul hp.pos]
    have : N.index < 2 * p := lt_trans hNlt (by
      have hppos : 0 < p := hp.pos
      omega)
    exact this
  have hdecomp : p * (N.index / p) + 1 = N.index := by
    simpa [hmodm] using Nat.div_add_mod N.index p
  have hsmall : ∀ q : ℕ, q < 2 → q = 0 ∨ q = 1 := by
    intro q hq2
    omega
  have hqcases : N.index / p = 0 ∨ N.index / p = 1 := hsmall (N.index / p) hq
  have hcases : N.index = 1 ∨ N.index = p + 1 := by
    cases hqcases with
    | inl hq0 =>
        left
        rw [hq0, mul_zero, zero_add] at hdecomp
        exact hdecomp.symm
    | inr hq1 =>
        right
        rw [hq1, mul_one] at hdecomp
        exact hdecomp.symm
  cases hcases with
  | inl hN1 =>
      have hNtop : N = ⊤ := Subgroup.index_eq_one.mp hN1
      dsimp [N] at hNtop
      exact Subgroup.normalizer_eq_top_iff.mp hNtop
  | inr hNr1 =>
      omega

/-- Existence of the normal cyclic Sylow subgroup used in the AAI induction:
a cyclic subgroup of index `< p` contains a cyclic Sylow `p`-subgroup, and the
Sylow congruence forces that subgroup to be normal. -/
lemma exists_normal_cyclic_sylow_of_prime_index {p : ℕ} (hp : p.Prime)
    (x : G) (hlt : (Subgroup.zpowers x).index < p) :
    ∃ P : Sylow p G, P.Normal ∧ IsCyclic P := by
  have hnot : ¬ p ∣ (Subgroup.zpowers x).index := by
    intro hd
    have hle : p ≤ (Subgroup.zpowers x).index :=
      Nat.le_of_dvd Subgroup.index_pos hd
    omega
  obtain ⟨P, hle, hcyc⟩ := exists_cyclic_sylow_le_zpowers hp x hnot
  exact ⟨P, sylow_normal_of_le_zpowers_prime_index hp x hlt P hle, hcyc⟩


lemma pow_le_prime_mul_totient_prime_pow {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    p ^ e ≤ p * (p ^ e).totient := by
  rw [Nat.totient_prime_pow hp he]
  have hpow : p * p ^ (e - 1) = p ^ e := by
    obtain ⟨e0, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
    simp [pow_succ]
    ring
  calc
    p ^ e = p ^ e * 1 := by simp
    _ ≤ p ^ e * (p - 1) := by
      exact Nat.mul_le_mul_left (p ^ e) (by
        have hp2 : 2 ≤ p := hp.two_le
        omega : 1 ≤ p - 1)
    _ = p * (p ^ (e - 1) * (p - 1)) := by
      rw [← hpow]
      ring


/-- AAI Lemma C, in exact multiplicative form: for `n > 1` with largest
prime divisor `p`, one has `n ≤ p * φ(n)`, equivalently `n / p ≤ φ(n)`. -/
theorem maxPrimeFac_mul_totient_ge (n : ℕ) (hn : 1 < n) :
    n ≤ n.maxPrimeFac * n.totient := by
  have key : ∀ n : ℕ, 1 < n → n ≤ n.maxPrimeFac * n.totient := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      let p : ℕ := n.maxPrimeFac
      let e : ℕ := n.factorization p
      let m : ℕ := n / p ^ e
      have hnne : n ≠ 0 := by omega
      have hpprime : p.Prime := by
        dsimp [p]
        exact Nat.prime_maxPrimeFac_of_one_lt hn
      have hpdvd : p ∣ n := by
        dsimp [p]
        exact Nat.maxPrimeFac_dvd
      have he : 0 < e := by
        dsimp [e]
        exact hpprime.factorization_pos_of_dvd hnne hpdvd
      have hmpos : 0 < m := by
        dsimp [m]
        exact Nat.ordCompl_pos p hnne
      have hdecomp : p ^ e * m = n := by
        dsimp [m, e]
        exact Nat.ordProj_mul_ordCompl_eq_self n p
      by_cases hm1 : m = 1
      · have hnppow : n = p ^ e := by
          rw [hm1, mul_one] at hdecomp
          exact hdecomp.symm
        calc
          n = p ^ e := hnppow
          _ ≤ p * (p ^ e).totient := pow_le_prime_mul_totient_prime_pow hpprime he
          _ = p * n.totient := by rw [← hnppow]
      · have hmgt1 : 1 < m := by
          have hmne1 : m ≠ 1 := hm1
          omega
        have hprojgt1 : 1 < p ^ e := Nat.one_lt_pow (show e ≠ 0 by omega) hpprime.one_lt
        have hmltprod : m < p ^ e * m := lt_mul_of_one_lt_left hmpos hprojgt1
        have hmltn : m < n := by
          rwa [hdecomp] at hmltprod
        have ihm := ih m hmltn hmgt1
        let q : ℕ := m.maxPrimeFac
        have hqprime : q.Prime := by
          dsimp [q]
          exact Nat.prime_maxPrimeFac_of_one_lt hmgt1
        have hqdvdm : q ∣ m := by
          dsimp [q]
          exact Nat.maxPrimeFac_dvd
        have hmdvdn : m ∣ n := by
          dsimp [m, e]
          exact Nat.ordCompl_dvd n p
        have hqdvdn : q ∣ n := dvd_trans hqdvdm hmdvdn
        have hqlep : q ≤ p := by
          dsimp [p]
          exact Nat.le_maxPrimeFac hnne hqprime hqdvdn
        have hqnep : q ≠ p := by
          intro hqp
          have hp_dvdm : p ∣ m := by
            rw [← hqp]
            exact hqdvdm
          have hpnot : ¬ p ∣ m := by
            dsimp [m, e]
            exact Nat.not_dvd_ordCompl hpprime hnne
          exact hpnot hp_dvdm
        have hqltp : q < p := lt_of_le_of_ne hqlep hqnep
        have hqlepm1 : q ≤ p - 1 := Nat.le_pred_of_lt hqltp
        have hm_le : m ≤ (p - 1) * m.totient := by
          calc
            m ≤ q * m.totient := ihm
            _ ≤ (p - 1) * m.totient := Nat.mul_le_mul_right m.totient hqlepm1
        have hmain0 : p ^ e * m ≤ p ^ e * ((p - 1) * m.totient) :=
          Nat.mul_le_mul_left (p ^ e) hm_le
        have hcop : (p ^ e).Coprime m := by
          dsimp [m, e]
          exact (Nat.coprime_ordCompl hpprime hnne).pow_left e
        have hphi : n.totient = (p ^ e).totient * m.totient := by
          rw [← hdecomp]
          exact Nat.totient_mul hcop
        have hpow : p * p ^ (e - 1) = p ^ e := by
          calc
            p * p ^ (e - 1) = p ^ (e - 1 + 1) := (pow_succ' p (e - 1)).symm
            _ = p ^ e := by rw [Nat.sub_one_add_one (show e ≠ 0 by omega)]
        have hrhs : p * n.totient = p ^ e * ((p - 1) * m.totient) := by
          calc
            p * n.totient = p * (p ^ (e - 1) * (p - 1) * m.totient) := by
              rw [hphi, Nat.totient_prime_pow hpprime he]
            _ = (p * p ^ (e - 1)) * ((p - 1) * m.totient) := by ring
            _ = p ^ e * ((p - 1) * m.totient) := by rw [hpow]
        calc
          n = p ^ e * m := hdecomp.symm
          _ ≤ p ^ e * ((p - 1) * m.totient) := hmain0
          _ = p * n.totient := hrhs.symm
  exact key n hn


/-- AAI Corollary D, proved in the source's form: the `d = n` divisor term is
strictly below `ψ(C_n)` because the order-one element also contributes.
In the cyclic-group notation of the source this is `ψ(C_n) > n²/p`, where `p`
is the largest prime divisor of `n`. -/
theorem sq_div_maxPrimeFac_lt_psiC {n : ℕ} (hn : 1 < n) :
    ((n : ℚ) ^ 2 / n.maxPrimeFac) < psiC n := by
  let p : ℕ := n.maxPrimeFac
  have hnne : n ≠ 0 := by omega
  have hpprime : p.Prime := by
    dsimp [p]
    exact Nat.prime_maxPrimeFac_of_one_lt hn
  have hlemnat : n ≤ p * n.totient := by
    dsimp [p]
    exact maxPrimeFac_mul_totient_ge n hn
  let f : ℕ → ℕ := fun d => d * Nat.totient d
  have hmemn : n ∈ n.divisors := Nat.mem_divisors_self n hnne
  have honein : 1 ∈ n.divisors.erase n := by
    have h1 : 1 ∈ n.divisors := Nat.one_mem_divisors.mpr hnne
    have hne : 1 ≠ n := by omega
    simp [h1, hne]
  have honele : f 1 ≤ ∑ d ∈ n.divisors.erase n, f d :=
    Finset.single_le_sum (fun d _ => Nat.zero_le (f d)) honein
  have hfone : f 1 = 1 := rfl
  have hsumone : 1 ≤ ∑ d ∈ n.divisors.erase n, f d := by
    rwa [hfone] at honele
  have hsplit := Finset.sum_erase_add n.divisors f hmemn
  have hpsi : psiC n = ∑ d ∈ n.divisors, f d := by
    dsimp [f]
    exact psiC_apply n
  have hpsi_lower : n * n.totient + 1 ≤ psiC n := by
    calc
      n * n.totient + 1 ≤ n * n.totient + (∑ d ∈ n.divisors.erase n, f d) :=
        add_le_add_right hsumone _
      _ = (∑ d ∈ n.divisors.erase n, f d) + n * n.totient := by rw [add_comm]
      _ = psiC n := by
        dsimp [f] at hsplit
        rw [hpsi]
        exact hsplit
  have hnltpsi_nat : n * n.totient < psiC n := by
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (by simpa [Nat.succ_eq_add_one] using hpsi_lower)
  have hpposQ : (0 : ℚ) < p := by exact_mod_cast hpprime.pos
  have hnposQ : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlemQ : (n : ℚ) ≤ p * n.totient := by exact_mod_cast hlemnat
  have hmul : (n : ℚ) * n ≤ n * (p * n.totient) :=
    mul_le_mul_of_nonneg_left hlemQ hnposQ.le
  have hdivle : (n : ℚ)^2 / p ≤ n * n.totient := by
    rw [div_le_iff₀ hpposQ]
    nlinarith
  have hnltpsiQ : (n : ℚ) * n.totient < psiC n := by exact_mod_cast hnltpsi_nat
  exact lt_of_le_of_lt hdivle hnltpsiQ

lemma exists_orderOf_large_of_psiC_le (H : Type*) [Group H] [Fintype H]
    (hn : 1 < Fintype.card H)
    (hpsi : psiC (Fintype.card H) ≤ psi H) :
    ∃ x : H, ((Fintype.card H : ℚ) / (Fintype.card H).maxPrimeFac) < orderOf x := by
  let n : ℕ := Fintype.card H
  have hn0 : n ≠ 0 := by
    dsimp [n]
    exact Fintype.card_ne_zero
  have hpprime : n.maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt (by simpa [n] using hn)
  have hpposQ : (0 : ℚ) < n.maxPrimeFac := by
    exact_mod_cast hpprime.pos
  have hstrict := sq_div_maxPrimeFac_lt_psiC (n := n) (by simpa [n] using hn)
  have hpsiQ : (psiC n : ℚ) ≤ psi H := by
    exact_mod_cast (by simpa [n] using hpsi)
  have hltpsi : (n : ℚ)^2 / n.maxPrimeFac < psi H := hstrict.trans_le hpsiQ
  have hsumcast : (psi H : ℚ) = ∑ x : H, (orderOf x : ℚ) := by
    dsimp [psi]
    exact_mod_cast rfl
  have hconstlt : ∑ _x : H, ((n : ℚ) / n.maxPrimeFac) < ∑ x : H, (orderOf x : ℚ) := by
    have hsumconst : ∑ _x : H, ((n : ℚ) / n.maxPrimeFac) = (n : ℚ)^2 / n.maxPrimeFac := by
      have hcard : Fintype.card H = n := rfl
      simp [hcard]
      ring
    rw [hsumconst, ← hsumcast]
    exact hltpsi
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_of_sum_lt hconstlt
  exact ⟨x, hx⟩

lemma exists_zpowers_index_lt_maxPrimeFac_of_psiC_le (H : Type*) [Group H] [Fintype H]
    (hn : 1 < Fintype.card H)
    (hpsi : psiC (Fintype.card H) ≤ psi H) :
    ∃ x : H, (Subgroup.zpowers x).index < (Fintype.card H).maxPrimeFac := by
  obtain ⟨x, hx⟩ := exists_orderOf_large_of_psiC_le H hn hpsi
  refine ⟨x, ?_⟩
  let n : ℕ := Fintype.card H
  let p : ℕ := n.maxPrimeFac
  have hpprime : p.Prime := by
    dsimp [p]
    exact Nat.prime_maxPrimeFac_of_one_lt (by simpa [n] using hn)
  have hpposQ : (0 : ℚ) < p := by exact_mod_cast hpprime.pos
  have hpneQ : (p : ℚ) ≠ 0 := hpposQ.ne'
  have hxn : ((n : ℚ) / p) < orderOf x := by
    simpa [n, p] using hx
  have hmulQ : (n : ℚ) < (orderOf x : ℚ) * p := by
    have h := mul_lt_mul_of_pos_right hxn hpposQ
    have hcancel : ((n : ℚ) / p) * p = n := div_mul_cancel₀ _ hpneQ
    rw [hcancel] at h
    exact h
  have hnatlt0 : n < orderOf x * p := by
    exact_mod_cast hmulQ
  have hnatlt : n < p * orderOf x := by
    simpa [mul_comm] using hnatlt0
  have hdivlt : n / orderOf x < p :=
    (Nat.div_lt_iff_lt_mul (orderOf_pos x)).mpr hnatlt
  let C : Subgroup H := Subgroup.zpowers x
  have hcardmul : orderOf x * C.index = n := by
    have hnat := Subgroup.card_mul_index C
    repeat rw [Nat.card_eq_fintype_card] at hnat
    rw [Fintype.card_zpowers] at hnat
    exact hnat
  have horderdvd : orderOf x ∣ n := by
    dsimp [n]
    exact orderOf_dvd_card (x := x)
  have hdiv : n / orderOf x = C.index := by
    apply Nat.div_eq_of_eq_mul_left (orderOf_pos x)
    rw [mul_comm]
    exact hcardmul.symm
  rw [← hdiv]
  simpa [n, p] using hdivlt


lemma one_lt_card_sylow_of_dvd {p : ℕ} (hp : p.Prime) (hpG : p ∣ Nat.card G)
    (P : Sylow p G) : 1 < Fintype.card P := by
  have : Fact p.Prime := ⟨hp⟩
  let a : ℕ := (Nat.card G).factorization p
  have ha : 0 < a := hp.factorization_pos_of_dvd Nat.card_pos.ne' hpG
  have hcardP : Nat.card P = p ^ a := P.card_eq_multiplicity
  have hcardFT : Fintype.card P = p ^ a := by
    simpa [Nat.card_eq_fintype_card] using hcardP
  rw [hcardFT]
  exact Nat.one_lt_pow (show a ≠ 0 by omega) hp.one_lt


/-- The contrapositive induction at the heart of the AAI proof: if
`ψ(C_|H|) ≤ ψ(H)`, then `H` is cyclic.  The proof follows the source's strong
induction on the group order, using Corollaries B and D and the small-index
normal-Sylow argument. -/
theorem isCyclic_of_psiC_le_psi {H : Type u} [Group H] [Fintype H]
    (hpsi : psiC (Fintype.card H) ≤ psi H) : IsCyclic H := by
  classical
  have key : ∀ n : ℕ, ∀ {K : Type u} [Group K] [Fintype K],
      Fintype.card K = n → psiC (Fintype.card K) ≤ psi K → IsCyclic K := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro K hgr hfin hcard hpsiK
      by_cases hn : 1 < n
      · let p : ℕ := n.maxPrimeFac
        have : Fact p.Prime := ⟨by
          dsimp [p]
          exact Nat.prime_maxPrimeFac_of_one_lt hn⟩
        have hpprime : p.Prime := by
          dsimp [p]
          exact Nat.prime_maxPrimeFac_of_one_lt hn
        have hpdvdn : p ∣ n := by
          dsimp [p]
          exact Nat.maxPrimeFac_dvd
        have hpG : p ∣ Nat.card K := by
          have hF : p ∣ Fintype.card K := by
            rw [hcard]
            exact hpdvdn
          simpa [Nat.card_eq_fintype_card] using hF
        have hnK : 1 < Fintype.card K := by
          rwa [hcard]
        obtain ⟨x, hlt0⟩ := exists_zpowers_index_lt_maxPrimeFac_of_psiC_le K hnK hpsiK
        have hlt : (Subgroup.zpowers x).index < p := by
          rw [hcard] at hlt0
          simpa [p] using hlt0
        obtain ⟨P, hPnormal, hPcyclic⟩ :=
          exists_normal_cyclic_sylow_of_prime_index hpprime x hlt
        have := hPnormal
        have := hPcyclic
        obtain ⟨hupper, heqcentral⟩ :=
          psi_sylow_factor_bound (G := K) hpprime hpG P
        have hcardPKQ : Fintype.card K = Fintype.card P *
            Fintype.card (K ⧸ (P : Subgroup K)) := by
          have hnat := Subgroup.card_mul_index (P : Subgroup K)
          rw [Subgroup.index_eq_card] at hnat
          repeat rw [Nat.card_eq_fintype_card] at hnat
          exact hnat.symm
        have hcopPF : (Fintype.card P).Coprime
            (Fintype.card (K ⧸ (P : Subgroup K))) := by
          have hcopNat : (Nat.card P).Coprime
              (Nat.card (K ⧸ (P : Subgroup K))) := by
            rw [← Subgroup.index_eq_card]
            exact P.card_coprime_index
          simpa [Nat.card_eq_fintype_card] using hcopNat
        have hpsiCH : psiC (Fintype.card K) = psiC (Fintype.card P) *
            psiC (Fintype.card (K ⧸ (P : Subgroup K))) := by
          rw [hcardPKQ]
          exact psiC_mul_coprime hcopPF
        have hpsiP : psi P = psiC (Fintype.card P) := psi_of_cyclic P
        have hlePQ : psiC (Fintype.card P) *
              psiC (Fintype.card (K ⧸ (P : Subgroup K))) ≤
            psi P * psi (K ⧸ (P : Subgroup K)) := by
          calc
            psiC (Fintype.card P) * psiC (Fintype.card (K ⧸ (P : Subgroup K)))
                = psiC (Fintype.card K) := hpsiCH.symm
            _ ≤ psi K := hpsiK
            _ ≤ psi P * psi (K ⧸ (P : Subgroup K)) := hupper
        have hlePQ0 : psiC (Fintype.card P) *
              psiC (Fintype.card (K ⧸ (P : Subgroup K))) ≤
            psiC (Fintype.card P) * psi (K ⧸ (P : Subgroup K)) := by
          rwa [hpsiP] at hlePQ
        have hpospsiP : 0 < psiC (Fintype.card P) := psiC_pos Fintype.card_ne_zero
        have hpsiQlower : psiC (Fintype.card (K ⧸ (P : Subgroup K))) ≤
            psi (K ⧸ (P : Subgroup K)) :=
          (Nat.mul_le_mul_left_iff hpospsiP).mp hlePQ0
        have hp1card : 1 < Fintype.card P :=
          one_lt_card_sylow_of_dvd (G := K) hpprime hpG P
        have hqpos : 0 < Fintype.card (K ⧸ (P : Subgroup K)) := Fintype.card_pos
        have hQltcard : Fintype.card (K ⧸ (P : Subgroup K)) < Fintype.card K := by
          rw [hcardPKQ]
          exact lt_mul_of_one_lt_left hqpos hp1card
        have hQltn : Fintype.card (K ⧸ (P : Subgroup K)) < n := by
          rw [← hcard]
          exact hQltcard
        have hQcyc : IsCyclic (K ⧸ (P : Subgroup K)) :=
          ih (Fintype.card (K ⧸ (P : Subgroup K))) hQltn rfl hpsiQlower
        have : IsCyclic (K ⧸ (P : Subgroup K)) := hQcyc
        have hpsiQcyc : psi (K ⧸ (P : Subgroup K)) =
            psiC (Fintype.card (K ⧸ (P : Subgroup K))) :=
          psi_of_cyclic (K ⧸ (P : Subgroup K))
        have hprodEq : psi P * psi (K ⧸ (P : Subgroup K)) = psiC (Fintype.card K) := by
          calc
            psi P * psi (K ⧸ (P : Subgroup K))
                = psiC (Fintype.card P) * psiC (Fintype.card (K ⧸ (P : Subgroup K))) := by
                  rw [hpsiP, hpsiQcyc]
            _ = psiC (Fintype.card K) := hpsiCH.symm
        have hlowerH : psi P * psi (K ⧸ (P : Subgroup K)) ≤ psi K := by
          rw [hprodEq]
          exact hpsiK
        have hpsiHeq : psi K = psi P * psi (K ⧸ (P : Subgroup K)) :=
          le_antisymm hupper hlowerH
        have hcentral : (P : Subgroup K) ≤ Subgroup.center K := heqcentral.mp hpsiHeq
        obtain ⟨F, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime (P.card_coprime_index)
        let e : (K ⧸ (P : Subgroup K)) ≃* F := hcomp.symm.QuotientMulEquiv
        have hFcyc : IsCyclic F := (MulEquiv.isCyclic e).mp hQcyc
        have hcentralF : ∀ f : F, f ∈ centralizerIn (P : Subgroup K) F := by
          have htop : centralizerIn (P : Subgroup K) F = ⊤ :=
            (centralizerIn_eq_top_iff_central (P := (P : Subgroup K)) (F := F) hcomp).mpr hcentral
          exact (Subgroup.eq_top_iff' _).mp htop
        let eprod : (↥(P : Subgroup K) × ↥F) ≃* K :=
          mulEquivProdOfCentralisingComplement (G := K) hcomp hcentralF
        have hcardFidx : Nat.card F = (P : Subgroup K).index := hcomp.card_right
        have hcopPFnat : (Nat.card P).Coprime (Nat.card F) := by
          rw [hcardFidx]
          exact P.card_coprime_index
        have hcycprod : IsCyclic (↥(P : Subgroup K) × ↥F) := by
          rw [Group.isCyclic_prod_iff]
          exact ⟨hPcyclic, hFcyc, hcopPFnat⟩
        exact (MulEquiv.isCyclic eprod).mp hcycprod
      · have hnpos : 0 < n := by
          rw [← hcard]
          exact Fintype.card_pos
        have hn1 : n = 1 := by omega
        have hcard1 : Fintype.card K = 1 := by
          rw [hcard, hn1]
        obtain ⟨x, hx⟩ := Fintype.card_eq_one_iff.mp hcard1
        have : Subsingleton K := ⟨fun a b => by rw [hx a, hx b]⟩
        exact isCyclic_of_subsingleton
  exact key (Fintype.card H) rfl hpsi


/-- **AAI strict form.**  The published theorem is:

> If `G` is a finite non-cyclic group of order `n`, then
> `ψ(G) < ψ(C_n)`.

This is the theorem of H. Amiri, S. M. Jafarian Amiri, and I. M. Isaacs,
“Sums of element orders in finite groups”, *Communications in Algebra* 37
(2009), 2978–2980.  The proof here follows the openly accessible reproduction
of that proof in Adler Vieira Marques's 2020 University of Brasília master's
dissertation, Chapter 2, Section 2.1, pages 34–38. -/
theorem aai_strict {H : Type u} [Group H] [Fintype H] (hnc : ¬ IsCyclic H) :
    psi H < psiC (Fintype.card H) := by
  by_contra hnot
  have hle : psiC (Fintype.card H) ≤ psi H := le_of_not_gt hnot
  exact hnc (isCyclic_of_psiC_le_psi hle)

/-- The encoded AAI inequality, proved from the strict cyclic-maximality
theorem. -/
theorem aaiStatement_proved : AAIStatement.{u} := by
  intro H hgr hfin
  by_cases hcyc : IsCyclic H
  · let : IsCyclic H := hcyc
    rw [psi_of_cyclic H]
  · exact (aai_strict (H := H) hcyc).le

/-- The residual `q²` theorem conditional only on the prime-index
trichotomy.  The AAI input of `main_conditional_v2` is instantiated by
`aaiStatement_proved`. -/
theorem main_conditional_v3
    (H_Thm31 : Thm31Statement.{u})
    (G : Type u) [Group G] [Fintype G] :
    ResidualQ2Statement G :=
  main_conditional_v2 aaiStatement_proved H_Thm31 G

end PsiQ2
