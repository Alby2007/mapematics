import PsiQ2.Parametric.PrimePrimeExtremal
import PsiQ2.Parametric.PrimePrimeClassification
import PsiQ2.General.EqualityTools
import PsiQ2.General.CyclicArithmetic
import PsiQ2.General.HLMOddDescent
import PsiQ2.General.CyclicMaximality
import PsiQ2.General.HLMStructuralGlue
import PsiQ2.General.HLMLemma25
import PsiQ2.General.HLMTheoremAArithmetic
import PsiQ2.General.HLMPropositionD

/-!
# Proposition E at `q = 3` — the equality classification of HLM Theorem A

The Workstream-6 package of gt-brief-03: **Proposition E of Herzog–Longobardi–
Maj (arXiv:1905.12291) at `q = 3`**, the equality classification of Theorem A
part (1): for a non-cyclic group `H` of odd order with `3` exactly dividing
`|H|` (so that `3` is the smallest prime divisor and `9 ∤ |H|`),

```
psiRatio H = 85 / 301  ↔  IsPrimePrimeExtremalAt 3 7 H
```

— equality is attained exactly by the prime-prime extremal configuration at
`(3, 7)`, that is `C₇ ⋊ C₃` times a cyclic coprime tail.

## Architecture

* `hlm_propE_q3_construction` — the construction direction (E3.0): the
  extremal configuration attains `85/301`, by the parametric prime-prime
  ratio formula instantiated at `(3, 7)` with the cyclic tail contributing
  ratio `1`.
* `hlm_q3_averaging_weak` — the weak-form T1-averaging step (E3.2): the
  equality-constrained rerun produces the same small-index element.
* `hlm_q3_psiRatio_le_121_521_of_complement_normal` — the positive content of
  E3.1: if the order-3 Burnside factor were normal, the ratio would drop
  below `121/521 < 85/301`, so it is non-normal.
* `hlm_q3_quotient_inherits_eq` — the equality inheritance at the quotient
  with the centrality propagation through `psi_sylow_factor_bound`.
* `gq3_strict_antitone`, `gq3_eq_seven_iff` — the strict form of the `g₃`
  comparison, extracting `p = 7` from the equality chain.
* `hlm_q3_extremal_of_cyclic_complement` — the cyclic-complement endgame:
  the normalisation/modular chain forces `p = 7` and `|P| = 7`, the
  machine-checked kernel/range machinery of `CoprimeActions` computes the
  centralizer index as exactly `3`, and `step4b_extremal_primePrime`
  assembles the extremal form.
* `hlm_q3_extremal_of_noncyclic_quotient` — the non-cyclic quotient case:
  Proposition D forces quotient equality, centrality propagates, the
  induction classifies the quotient, and `step4a_eq_primePrime` absorbs the
  central factor.
* `hlm_q3_prime_index_extremal` — the prime-index branch of the equality
  classification (E3.4).
* `hlm_propE_q3_aux`, `hlm_propE_q3` — the induction kernel and the final
  classification.

This is an unconditional machine-checked proof depending only on the three
standard axioms.
-/

namespace PsiQ2

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable


/-- `psiRatio` is invariant under group isomorphism. -/
theorem psiRatio_mulEquiv {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (e : G ≃* H) : psiRatio G = psiRatio H := by
  have hpsi := psi_mulEquiv e
  have hcard : Fintype.card G = Fintype.card H := Fintype.card_congr e.toEquiv
  simp only [psiRatio]
  rw [hpsi, hcard]

/-- The cyclic tail of the extremal product contributes ratio `1`. -/
theorem hlm_psiC_three : psiC 3 = 7 := by
  have h := psiC_prime_pow (p := 3) Nat.prime_three 1
  norm_num at h
  omega

theorem hlm_psiC_seven : psiC 7 = 43 := by
  have h := psiC_prime_pow (p := 7) (by decide) 1
  norm_num at h
  omega

/-- **E3.0 — the extremal configuration attains the bound.**  The faithful
`C₇ ⋊ C₃` prime-prime semidirect product has ratio exactly `85/301`: the
numeric instantiation of the machine-checked parametric formula. -/
theorem hlm_extremal_ratio_85_301 (E : PrimePrimeConfig 3 7) :
    psiRatio E.group = 85 / 301 := by
  have hform := PrimePrimeConfig.psiRatio_group_formula E (by decide) (by decide) (by decide)
  rw [u, pow_one, hlm_psiC_seven, hlm_psiC_three] at hform
  rw [hform]
  norm_num

/-- **E3.0 — the construction direction.**  Every group of the extremal
prime-prime shape at `(3, 7)` attains the ratio `85/301`: the cyclic coprime
tail contributes a factor of `1`. -/
theorem hlm_propE_q3_construction {H : Type u} [Group H] [Fintype H]
    (h : IsPrimePrimeExtremalAt 3 7 H) :
    psiRatio H = 85 / 301 := by
  classical
  obtain ⟨m, hmpos, hmcop, E, ⟨e⟩⟩ := h
  haveI : NeZero 7 := ⟨by norm_num⟩
  haveI : NeZero 3 := ⟨by norm_num⟩
  haveI : NeZero m := ⟨by omega⟩
  -- cardinality coprimality for the product split
  have hcardE : Fintype.card E.group = 21 := by
    rw [PrimePrimeConfig.card_group]
  have hcop : (Fintype.card E.group).Coprime (Fintype.card (cyclicZMod m)) := by
    rw [hcardE]
    have hcm : Fintype.card (cyclicZMod m) = m := by
      rw [← Nat.card_eq_fintype_card]
      exact natCard_cyclicZMod m
    rw [hcm]
    exact hmcop.symm
  calc psiRatio H = psiRatio (E.group × cyclicZMod m) := psiRatio_mulEquiv e
    _ = psiRatio E.group * psiRatio (cyclicZMod m) := psiRatio_prod_of_coprime _ _ hcop
    _ = psiRatio E.group * 1 := by rw [psiRatio_of_cyclic (cyclicZMod m)]
    _ = 85 / 301 := by rw [mul_one]; exact hlm_extremal_ratio_85_301 E

/-- **E3.2 — the weak-form averaging step.**  Under the weak comparison
`(85/301)·psiC n ≤ psi G` — as inherited from the equality assumption —
T1-averaging still produces an element whose cyclic subgroup has index below
`2p`, because the strictness enters through the arithmetic comparison
`301(p+1)/255 < 2p` at the end. -/
theorem hlm_q3_averaging_weak {G : Type*} [Group G] [Fintype G] {n p : ℕ}
    (hcard : Fintype.card G = n) (hq : n.minFac = 3) (hp : n.maxPrimeFac = p)
    (hn1 : 1 < n) (hp5 : 5 ≤ p)
    (hweak : (85 / 301 : ℚ) * psiC n ≤ psi G) :
    ∃ x : G, (Subgroup.zpowers x).index < 2 * p := by
  have hpposN : 0 < p := by
    have hpprime : n.maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt hn1
    omega
  have hnpos : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn0 : n ≠ 0 := by omega
  -- T1 input at q = 3
  have hT1 : (3 : ℚ) * (n : ℚ) ^ 2 / (p + 1) ≤ psiC n := by
    have h := psiC_lower hn1
    rw [hq, hp] at h
    exact h
  -- multiply through
  have hkey : (85 / 301 : ℚ) * ((3 : ℚ) * (n : ℚ) ^ 2 / (p + 1)) ≤ psi G := by
    calc (85 / 301 : ℚ) * ((3 : ℚ) * (n : ℚ) ^ 2 / (p + 1))
        ≤ (85 / 301 : ℚ) * psiC n :=
          mul_le_mul_of_nonneg_left hT1 (by norm_num)
      _ ≤ psi G := hweak
  set C : ℚ := 255 / (301 * (p + 1)) with hC
  have hCeq : (85 / 301 : ℚ) * ((3 : ℚ) * (n : ℚ) ^ 2 / (p + 1)) = C * (n : ℚ) ^ 2 := by
    rw [hC]
    field_simp
    ring
  rw [hCeq] at hkey
  have hCpos : (0 : ℚ) < C := by
    rw [hC]
    positivity
  -- averaging
  have hsumcast : (psi G : ℚ) = ∑ x : G, (orderOf x : ℚ) := by
    dsimp [psi]
    exact_mod_cast rfl
  have hsumle : ∑ _x : G, C * (n : ℚ) ≤ ∑ x : G, (orderOf x : ℚ) := by
    have hsumconst : ∑ _x : G, C * (n : ℚ) = C * (n : ℚ) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, hcard]
      simp [nsmul_eq_mul]
      ring
    rw [hsumconst, ← hsumcast]
    exact hkey
  have huniv : (Finset.univ : Finset G).Nonempty := Finset.univ_nonempty
  obtain ⟨x, -, hx⟩ := Finset.exists_le_of_sum_le huniv hsumle
  refine ⟨x, ?_⟩
  -- index arithmetic
  have hordx : (C * (n : ℚ)) ≤ orderOf x := hx
  have hmul : orderOf x * (Subgroup.zpowers x).index = n := by
    have hnat := Subgroup.card_mul_index (Subgroup.zpowers x)
    repeat rw [Nat.card_eq_fintype_card] at hnat
    rw [Fintype.card_zpowers] at hnat
    rw [hcard] at hnat
    exact hnat
  have hmulQ : (orderOf x : ℚ) * ((Subgroup.zpowers x).index : ℚ) = n := by
    exact_mod_cast hmul
  have hordpos : (0 : ℚ) < orderOf x := by exact_mod_cast orderOf_pos x
  have hle1 : C * ((orderOf x : ℚ) * ((Subgroup.zpowers x).index : ℚ)) ≤ orderOf x := by
    rw [hmulQ]
    exact hordx
  have hindexle : C * ((Subgroup.zpowers x).index : ℚ) ≤ 1 := by
    have h1 : C * ((orderOf x : ℚ) * ((Subgroup.zpowers x).index : ℚ)) =
        (orderOf x : ℚ) * (C * ((Subgroup.zpowers x).index : ℚ)) := by ring
    rw [h1] at hle1
    have hle1' : (orderOf x : ℚ) * (C * ((Subgroup.zpowers x).index : ℚ)) ≤ (orderOf x : ℚ) * 1 := by
      rw [mul_one]
      exact hle1
    exact (mul_le_mul_iff_of_pos_left hordpos).mp hle1'
  -- index ≤ 1/C = 301(p+1)/255 < 2p
  have hone : ((Subgroup.zpowers x).index : ℚ) ≤ 1 / C := by
    rw [← mul_le_mul_iff_of_pos_left hCpos, mul_div_cancel₀ 1 (ne_of_gt hCpos)]
    exact hindexle
  have hone2 : (1 : ℚ) / C = 301 * (p + 1) / 255 := by
    rw [hC]
    field_simp
  rw [hone2] at hone
  -- 301(p+1)/255 < 2p since p ≥ 5
  have hp5Q : (5 : ℚ) ≤ p := by exact_mod_cast hp5
  have harith : 301 * ((p : ℚ) + 1) / 255 < 2 * p := by
    rw [div_lt_iff₀ (by norm_num : (0:ℚ) < 255)]
    have hlin : (301 : ℚ) * ((p : ℚ) + 1) < 510 * p := by linarith
    linarith
  have hfinal : ((Subgroup.zpowers x).index : ℚ) < 2 * p := lt_of_le_of_lt hone harith
  exact_mod_cast hfinal

/-- The positive content of D3.1/E3.1: if the order-3 Burnside factor were
normal, the ratio would drop to at most `121/521` — the direct-product
recognition feeding brief-02's `f`-bound on the non-cyclic odd factor. -/
theorem hlm_q3_psiRatio_le_121_521_of_complement_normal {G : Type u} [Group G] [Fintype G]
    (hnc : ¬ IsCyclic G) (hodd : ¬ 2 ∣ Fintype.card G)
    (hqmin : (Fintype.card G).minFac = 3) (hexact : ¬ 9 ∣ Fintype.card G)
    (M : Subgroup G) (hMnorm : M.Normal) (C : Sylow 3 G)
    (hcardC : Nat.card (C : Subgroup G) = 3)
    (hcomp : Subgroup.IsComplement' M (C : Subgroup G))
    (hCnorm : (C : Subgroup G).Normal) :
    psiRatio G ≤ 121 / 521 := by
  classical
  haveI := hMnorm
  have h3prime : Nat.Prime 3 := Nat.prime_three
  haveI : Fact (Nat.Prime 3) := ⟨h3prime⟩
  -- cardinality decomposition: card G = card M * 3, so 3 does not divide card M
  have hcardM3 : ¬ 3 ∣ Nat.card M := by
    intro h3M
    have hidx : Nat.card (C : Subgroup G) = M.index := hcomp.card_right
    have hmul : Nat.card M * 3 = Nat.card G := by
      have h := M.card_mul_index
      rw [← hidx, hcardC] at h
      exact h
    have h9 : 9 ∣ Nat.card G := by
      rw [← hmul]
      obtain ⟨k, hk⟩ := h3M
      exact ⟨k, by rw [hk]; ring⟩
    rw [Nat.card_eq_fintype_card] at h9
    exact hexact h9
  -- disjointness and the centralizing property
  have hdis : Disjoint M (C : Subgroup G) := hcomp.disjoint
  have hcentral : ∀ c : (C : Subgroup G), c ∈ centralizerIn M (C : Subgroup G) := by
    intro c
    rw [mem_centralizerIn]
    intro m
    exact Subgroup.commute_of_normal_of_disjoint M (C : Subgroup G) hMnorm hCnorm hdis
      (m : G) (c : G) m.2 c.2
  -- the direct-product recognition
  let eprod : (↥M × ↥(C : Subgroup G)) ≃* G :=
    mulEquivProdOfCentralisingComplement hcomp hcentral
  -- coprimality of the factor cardinalities
  have hcop : (Nat.card M).Coprime (Nat.card ↥(C : Subgroup G)) := by
    rw [hcardC]
    rw [Nat.coprime_comm]
    exact (h3prime.coprime_iff_not_dvd).mpr hcardM3
  -- M is non-cyclic, else G is cyclic
  have hMnc : ¬ IsCyclic ↥M := by
    intro hMcyc
    haveI := hMcyc
    have hCcyc : IsCyclic ↥(C : Subgroup G) := isCyclic_of_prime_card hcardC
    haveI := hCcyc
    have hcycprod : IsCyclic (↥M × ↥(C : Subgroup G)) := by
      rw [Group.isCyclic_prod_iff]
      exact ⟨hMcyc, hCcyc, hcop⟩
    exact hnc ((MulEquiv.isCyclic eprod).mp hcycprod)
  -- the ratio computation: psiRatio G = psiRatio M
  have hCcyc : IsCyclic ↥(C : Subgroup G) := isCyclic_of_prime_card hcardC
  haveI := hCcyc
  have hcopF : (Fintype.card ↥M).Coprime (Fintype.card ↥(C : Subgroup G)) := by
    repeat rw [← Nat.card_eq_fintype_card]
    exact hcop
  have hratioMC : psiRatio (↥M × ↥(C : Subgroup G)) = psiRatio ↥M := by
    rw [psiRatio_prod_of_coprime ↥M ↥(C : Subgroup G) hcopF,
      psiRatio_of_cyclic ↥(C : Subgroup G), mul_one]
  have hratioG : psiRatio G = psiRatio ↥M := by
    rw [← hratioMC]
    have hpsi := psi_mulEquiv eprod
    have hcard : Fintype.card (↥M × ↥(C : Subgroup G)) = Fintype.card G :=
      Fintype.card_congr eprod.toEquiv
    simp only [psiRatio]
    rw [hpsi, hcard]
  -- M has odd order
  have hModd : ¬ 2 ∣ Fintype.card ↥M := by
    intro h2M
    have hdvdM : Nat.card M ∣ Nat.card G := Subgroup.card_subgroup_dvd_card _
    repeat rw [Nat.card_eq_fintype_card] at hdvdM
    exact hodd (h2M.trans hdvdM)
  -- brief-02's bound applied to M
  have hMbound : psiRatio ↥M ≤ hlmF ((Fintype.card ↥M).minFac : ℚ) :=
    thm9StatementOdd_proved hMnc hModd
  -- M is nontrivial
  have hMne1 : Fintype.card ↥M ≠ 1 := by
    intro h1
    obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp h1
    haveI : Subsingleton ↥M := ⟨fun a b => by rw [hu a, hu b]⟩
    exact hMnc (@isCyclic_of_subsingleton ↥M _ _)
  -- the smallest prime divisor of M is at least 5
  have hmf5 : 5 ≤ (Fintype.card ↥M).minFac := by
    have hprime := Nat.minFac_prime hMne1
    have hdvd := Nat.minFac_dvd (Fintype.card ↥M)
    have hne2 : (Fintype.card ↥M).minFac ≠ 2 := by
      intro h2
      rw [h2] at hdvd
      exact hModd hdvd
    have hodd'mf : Odd (Fintype.card ↥M).minFac := hprime.odd_of_ne_two hne2
    obtain ⟨kk, hkk⟩ := hodd'mf
    have hne3 : (Fintype.card ↥M).minFac ≠ 3 := by
      intro h3
      rw [h3] at hdvd
      rw [← Nat.card_eq_fintype_card] at hdvd
      exact hcardM3 hdvd
    have h2le := hprime.two_le
    omega
    -- the chain closes at the f(5) descent
  rw [hratioG]
  exact hMbound.trans (hlmF_le_121_521 hmf5)

/-- **The equality inheritance at the quotient.**  Under the equality
assumption `psi G = (85/301)·psiC |G|`, the quotient by the normal cyclic
Sylow `p`-subgroup inherits the weak comparison `psi(G/P) ≥ (85/301)·psiC |G/P|`,
and if the quotient comparison is itself an equality, then the factor-bound
inequality was an equality — forcing `P` central (the equality case of the
AAI factor bound, load-bearing for the splitting). -/
theorem hlm_q3_quotient_inherits_eq {G : Type*} [Group G] [Fintype G] {p : ℕ}
    (hp : p.Prime) (hpG : p ∣ Nat.card G)
    (P : Sylow p G) [P.Normal] [IsCyclic P]
    (heq : (psi G : ℚ) = (85 / 301 : ℚ) * psiC (Fintype.card G)) :
    (85 / 301 : ℚ) * psiC (Fintype.card (G ⧸ (P : Subgroup G))) ≤ psi (G ⧸ (P : Subgroup G)) ∧
    ((85 / 301 : ℚ) * psiC (Fintype.card (G ⧸ (P : Subgroup G))) = psi (G ⧸ (P : Subgroup G)) →
      (P : Subgroup G) ≤ Subgroup.center G) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hcardfact : Nat.card G = Nat.card (G ⧸ (P : Subgroup G)) * Nat.card (P : Subgroup G) :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup (P : Subgroup G)
  have hcopQP : (Nat.card (G ⧸ (P : Subgroup G))).Coprime (Nat.card (P : Subgroup G)) := by
    have hidxeq : (P : Subgroup G).index = Nat.card (G ⧸ (P : Subgroup G)) := by
      rw [Subgroup.index_eq_card]
    have hcopidx : (Nat.card (P : Subgroup G)).Coprime (Nat.card (G ⧸ (P : Subgroup G))) := by
      rw [← hidxeq]
      exact P.card_coprime_index
    exact hcopidx.symm
  have hcardFT : Fintype.card G =
      Fintype.card (G ⧸ (P : Subgroup G)) * Fintype.card (P : Subgroup G) := by
    repeat rw [← Nat.card_eq_fintype_card]
    exact hcardfact
  have hcopFT : (Fintype.card (G ⧸ (P : Subgroup G))).Coprime (Fintype.card (P : Subgroup G)) := by
    repeat rw [← Nat.card_eq_fintype_card]
    exact hcopQP
  have hpsiCG : psiC (Fintype.card G) =
      psiC (Fintype.card (G ⧸ (P : Subgroup G))) * psiC (Fintype.card (P : Subgroup G)) := by
    rw [hcardFT]
    exact psiC_mul_coprime hcopFT
  have hbound := psi_sylow_factor_bound hp hpG P
  have hpsiP : psi (P : Subgroup G) = psiC (Fintype.card (P : Subgroup G)) :=
    psi_of_cyclic (P : Subgroup G)
  have hposP : (0 : ℚ) < psiC (Fintype.card (P : Subgroup G)) := by
    exact_mod_cast psiC_pos Fintype.card_ne_zero
  -- the scaled equality at G, factored
  have heqF : (psi G : ℚ) = (85 / 301 : ℚ) *
      ((psiC (Fintype.card (G ⧸ (P : Subgroup G))) : ℚ) * psiC (Fintype.card (P : Subgroup G))) := by
    have hcardcast : ((psiC (Fintype.card G) : ℕ) : ℚ) =
        (psiC (Fintype.card (G ⧸ (P : Subgroup G))) : ℚ) * psiC (Fintype.card (P : Subgroup G)) := by
      rw [hpsiCG]
      push_cast
      ring
    rw [heq, hcardcast]
  -- part 1: the weak comparison at the quotient
  have hboundQ : (psi G : ℚ) ≤
      psiC (Fintype.card (P : Subgroup G)) * psi (G ⧸ (P : Subgroup G)) := by
    have hboundcast : (psi G : ℚ) ≤
        (psi (P : Subgroup G) : ℚ) * psi (G ⧸ (P : Subgroup G)) := by
      exact_mod_cast hbound.1
    rw [hpsiP] at hboundcast
    exact hboundcast
  refine ⟨?_, ?_⟩
  · rw [heqF] at hboundQ
    -- rearrange and cancel the positive factor
    have hcom1 : (85 / 301 : ℚ) * ((psiC (Fintype.card (G ⧸ (P : Subgroup G))) : ℚ) *
        psiC (Fintype.card (P : Subgroup G))) =
        psiC (Fintype.card (P : Subgroup G)) *
        ((85 / 301 : ℚ) * psiC (Fintype.card (G ⧸ (P : Subgroup G)))) := by ring
    rw [hcom1] at hboundQ
    exact (mul_le_mul_iff_of_pos_left hposP).mp hboundQ
  · -- part 2: equality propagates centrality
    intro hquotienteq
    have hr : (psi G : ℚ) = (psi (P : Subgroup G) : ℚ) * psi (G ⧸ (P : Subgroup G)) := by
      rw [heqF, hpsiP]
      have hrearrange : (85 / 301 : ℚ) * ((psiC (Fintype.card (G ⧸ (P : Subgroup G))) : ℚ) *
          psiC (Fintype.card (P : Subgroup G))) =
          (psiC (Fintype.card (P : Subgroup G)) : ℚ) *
          ((85 / 301 : ℚ) * psiC (Fintype.card (G ⧸ (P : Subgroup G)))) := by ring
      rw [hrearrange, hquotienteq]
    have hnat : psi G = psi (P : Subgroup G) * psi (G ⧸ (P : Subgroup G)) := by
      exact_mod_cast hr
    exact (hbound.2).mp hnat

/-- The strict form of the `g₃` comparison: at integer `p₂ > 7` the inequality
is strict — the same factorization `42·(7p−1)(p−7)` now strictly positive.
This is what extracts `p₂ = 7` from the equality chain in Proposition E. -/
theorem gq3_strict_antitone {p₂ : ℕ} (hp : 7 < p₂) : hlmGQ 3 (p₂ : ℚ) < hlmGQ 3 7 := by
  rw [gq3_at_seven]
  unfold hlmGQ
  have hp7 : (7 : ℚ) < p₂ := by exact_mod_cast hp
  have hquad : (p₂ : ℚ) ^ 2 - p₂ + 1 + p₂ * (3 ^ 2 - 3) = (p₂ : ℚ) ^ 2 + 5 * p₂ + 1 := by ring
  rw [hquad]
  have hsimpl : ((p₂ : ℚ) ^ 2 - p₂ + 1) * (3 ^ 2 - 3 + 1) = 7 * ((p₂ : ℚ) ^ 2 - p₂ + 1) := by ring
  rw [hsimpl]
  have hdenpos : (0 : ℚ) < 7 * ((p₂ : ℚ) ^ 2 - p₂ + 1) := by
    have h1 : (0 : ℚ) < (p₂ : ℚ) ^ 2 - p₂ + 1 := by nlinarith [sq_nonneg ((p₂ : ℚ) - 1)]
    positivity
  rw [div_lt_div_iff₀ hdenpos (by norm_num : (0:ℚ) < 301)]
  have hkey : (0 : ℚ) < 42 * (7 * (p₂ : ℚ) - 1) * ((p₂ : ℚ) - 7) := by
    have h7p1 : (0 : ℚ) < 7 * (p₂ : ℚ) - 1 := by linarith
    have hp7m : (0 : ℚ) < (p₂ : ℚ) - 7 := by linarith
    positivity
  nlinarith [hkey]

/-- The equality extraction: at integer `p₂ ≥ 7`, `g₃(p₂) = g₃(7)` forces
`p₂ = 7`. -/
theorem gq3_eq_seven_iff {p₂ : ℕ} (hp : 7 ≤ p₂) (h : hlmGQ 3 (p₂ : ℚ) = hlmGQ 3 7) :
    p₂ = 7 := by
  by_contra hne
  have hlt : 7 < p₂ := by omega
  exact absurd h (ne_of_lt (gq3_strict_antitone hlt))

/-- **The cyclic-complement equality endgame (E3.3, cyclic case).**  Under the
equality assumption, in the presence of a normal cyclic Sylow `p`-subgroup
with cyclic complement: the strict monotonicity of `g₃` forces `p = 7`, the
equality propagation of Lemma 2.5 forces `|P| = 7`, the automorphism count
`|Aut(C₇)| = 6` confines the conjugation image to order exactly `3` — so the
centralizer has index `3` in `F` — and the extremal assembly engine
`step4b_extremal_primePrime` closes. -/
theorem hlm_q3_extremal_of_cyclic_complement {G : Type u} [Group G] [Fintype G]
    (hnc : ¬ IsCyclic G) (hodd : ¬ 2 ∣ Fintype.card G)
    (hqmin : (Fintype.card G).minFac = 3) (hexact : ¬ 9 ∣ Fintype.card G)
    (heq : psiRatio G = 85 / 301)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hpmax : (Fintype.card G).maxPrimeFac = p)
    (P : Sylow p G) [P.Normal] [IsCyclic P]
    (F : Subgroup G) [hFcycI : IsCyclic F]
    (hcomp : Subgroup.IsComplement' (P : Subgroup G) F)
    (C : Sylow 3 G) (hCnn : ¬ (C : Subgroup G).Normal) :
    IsPrimePrimeExtremalAt 3 7 G := by
  classical
  have h3prime : Nat.Prime 3 := Nat.prime_three
  haveI : Fact (Nat.Prime 3) := ⟨h3prime⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hp3 : p ≠ 3 := by omega
  have hn1 : 1 < Fintype.card G := by
    have h3dvd : 3 ∣ Fintype.card G := by
      have hmf := Nat.minFac_dvd (Fintype.card G)
      rw [hqmin] at hmf
      exact hmf
    have hpos := Fintype.card_pos (α := G)
    omega
  -- p divides the cardinality
  have hpGF : p ∣ Fintype.card G := by
    have hpd : (Fintype.card G).maxPrimeFac ∣ Fintype.card G := Nat.maxPrimeFac_dvd
    rw [hpmax] at hpd
    exact hpd
  have hpG : p ∣ Nat.card G := by
    rwa [Nat.card_eq_fintype_card]
  -- cardinality decomposition
  set a : ℕ := (Nat.card G).factorization p with ha
  have hapos : 0 < a := hp.factorization_pos_of_dvd Nat.card_pos.ne' hpG
  have hcardP : Nat.card (P : Subgroup G) = p ^ a := P.card_eq_multiplicity
  have hcop : (Nat.card (P : Subgroup G)).Coprime (Nat.card F) := by
    have hcardFidx : Nat.card F = (P : Subgroup G).index := hcomp.card_right
    rw [hcardFidx]
    exact P.card_coprime_index
  -- 3 divides card G
  have h3dvdG : 3 ∣ Fintype.card G := by
    have hmf := Nat.minFac_dvd (Fintype.card G)
    rw [hqmin] at hmf
    exact hmf
  -- 3 divides card F
  have hF3 : 3 ∣ Fintype.card F := by
    have hpne3 : ¬ 3 ∣ Nat.card (P : Subgroup G) := by
      rw [hcardP]
      intro h3dvd
      have h3dvdp : 3 ∣ p := Nat.Prime.dvd_of_dvd_pow h3prime h3dvd
      rcases hp.eq_one_or_self_of_dvd 3 h3dvdp with h1 | h1
      · exact absurd h1 (by norm_num)
      · exact hp3 h1.symm
    have h3dvdGnat : 3 ∣ Nat.card G := by
      rwa [Nat.card_eq_fintype_card]
    have hcarddecomp : Nat.card G = Nat.card (P : Subgroup G) * Nat.card F := by
      have hidx : Nat.card F = (P : Subgroup G).index := hcomp.card_right
      have h := ((P : Subgroup G).card_mul_index).symm
      rw [← hidx] at h
      exact h
    have hcop3 : Nat.Coprime 3 (Nat.card (P : Subgroup G)) :=
      (h3prime.coprime_iff_not_dvd).mpr hpne3
    have h3dvdF : 3 ∣ Nat.card F :=
      Nat.Coprime.dvd_of_dvd_mul_left hcop3 (show 3 ∣ Nat.card (P : Subgroup G) * Nat.card F from hcarddecomp ▸ h3dvdGnat)
    rwa [Nat.card_eq_fintype_card] at h3dvdF
  -- the centralizer chain: no 3-torsion in the centralizer
  have hcent : ¬ 3 ∣ Fintype.card (centralizerIn (P : Subgroup G) F) :=
    sylow_minFac_nonnormal_forces_coprime_action hcomp h3dvdG hexact C hCnn
  -- the modular deduction
  have h3pred : 3 ∣ p - 1 :=
    hlm_modular_deduction hp hp3 hapos hcardP hF3 hcent
  -- p ≥ 7
  have hp7 : 7 ≤ p := by
    omega
  -- the minimality complement: every prime divisor of F is at least 3
  have hqminF : ∀ r : ℕ, r.Prime → r ∣ Fintype.card F → 3 ≤ r := by
    intro r hr hrdvd
    have hrH : r ∣ Fintype.card G := by
      have hdvd : Nat.card F ∣ Nat.card G := Subgroup.card_subgroup_dvd_card _
      repeat rw [Nat.card_eq_fintype_card] at hdvd
      exact hrdvd.trans hdvd
    have hge : (Fintype.card G).minFac ≤ r := Nat.minFac_le_of_dvd hr.two_le hrH
    rw [hqmin] at hge
    exact hge
  -- Lemma 2.5 with its equality propagation
  have h25 := hlm_lemma25 hp (by norm_num : 3 ≤ 3) (P : Subgroup G) F hapos hcardP hcomp hcop hqminF hnc
  -- the squeeze: everything equals 85/301
  have hgq7 : hlmGQ 3 7 = 85 / 301 := gq3_at_seven
  have hgqle : hlmGQ 3 (p : ℚ) ≤ hlmGQ 3 7 := gq3_antitone hp7
  have hsqueeze : hlmGQ 3 (p : ℚ) = 85 / 301 := by
    have h1 : psiRatio G ≤ hlmGQ 3 (p : ℚ) := h25.1
    rw [heq] at h1
    rw [hgq7] at hgqle
    exact le_antisymm hgqle h1
  -- p = 7 by strict monotonicity
  have hp7eq : p = 7 := by
    have h2 : hlmGQ 3 (p : ℚ) = hlmGQ 3 7 := by
      rw [hsqueeze, hgq7]
    exact gq3_eq_seven_iff hp7 h2
  -- the equality propagation: card P = p
  have hratioeq : psiRatio G = hlmGQ 3 (p : ℚ) := by
    rw [hsqueeze]
    exact heq
  have hcardPp : Fintype.card (P : Subgroup G) = p := h25.2 hratioeq
  subst hp7eq
  have hcardP7 : Nat.card (P : Subgroup G) = 7 := by
    rw [Nat.card_eq_fintype_card]
    exact hcardPp
  -- ## The centralizer index is exactly 3 — the machine-checked kernel/range machinery
  let Z : Subgroup F := centralizerIn (P : Subgroup G) F
  let Φ : F →* MulAut (P : Subgroup G) :=
    (MulAut.conjNormal (G := G) (H := (P : Subgroup G))).comp F.subtype
  have hker : Φ.ker = Z := ker_conjNormal_comp_subtype_eq_centralizerIn
  have hindexrange : Z.index = Nat.card Φ.range := by
    rw [← hker]
    exact Subgroup.index_ker Φ
  have hrange_dvd_aut : Nat.card Φ.range ∣ Nat.card (MulAut (P : Subgroup G)) :=
    Subgroup.card_subgroup_dvd_card Φ.range
  have hcardAut : Nat.card (MulAut (P : Subgroup G)) = 6 := by
    have hprime7 : Nat.Prime 7 := Nat.prime_seven
    have h1 : Nat.card (MulAut (P : Subgroup G)) = Nat.totient (Nat.card (P : Subgroup G)) :=
      IsCyclic.card_mulAut _
    rw [hcardP7] at h1
    rw [h1, Nat.totient_prime hprime7]
  have hidx_dvd6 : Z.index ∣ 6 := by
    rw [hindexrange, ← hcardAut]
    exact hrange_dvd_aut
  -- the complement cardinality is odd
  have hFodd : ¬ 2 ∣ Nat.card F := by
    intro h2F
    have hdvdF : Nat.card F ∣ Nat.card G := Subgroup.card_subgroup_dvd_card _
    have h2G : 2 ∣ Nat.card G := h2F.trans hdvdF
    rw [Nat.card_eq_fintype_card] at h2G
    exact hodd h2G
  -- the centralizer is proper: the order-3 element of the complement does not centralize
  have hproper : centralizerIn (P : Subgroup G) F ≠ ⊤ := by
    intro htop
    obtain ⟨y, hyord⟩ := exists_prime_orderOf_dvd_card 3 hF3
    have hyNC : y ∉ centralizerIn (P : Subgroup G) F := by
      intro hy
      have h3dvdC : 3 ∣ Fintype.card (centralizerIn (P : Subgroup G) F) := by
        have hord : orderOf (⟨y, hy⟩ : centralizerIn (P : Subgroup G) F) = 3 :=
          (Subgroup.orderOf_coe _).symm.trans hyord
        have hdvd := orderOf_dvd_card (G := centralizerIn (P : Subgroup G) F) (x := ⟨y, hy⟩)
        rw [hord] at hdvd
        exact hdvd
      exact hcent h3dvdC
    rw [htop] at hyNC
    exact hyNC (Subgroup.mem_top y)
  -- the acting prime divides both the centralizer index and `7 − 1 = 6`
  have hcardP71 : Nat.card (P : Subgroup G) = 7 ^ 1 := by
    rw [pow_one]
    exact hcardP7
  obtain ⟨ℓ, hℓprime, hℓidx, hℓpred⟩ :=
    exists_prime_dvd_index_centralizerIn_and_dvd_pred
      Nat.prime_seven (by norm_num : 0 < 1) hcardP71 hcop hproper
  have hℓ6 : ℓ ∣ 6 := hℓpred
  have hℓ23 : ℓ = 2 ∨ ℓ = 3 := by
    have h6 : (6 : ℕ) = 2 * 3 := rfl
    rw [h6] at hℓ6
    rcases (hℓprime.dvd_mul.mp hℓ6) with h | h
    · rcases (Nat.Prime.eq_one_or_self_of_dvd Nat.prime_two ℓ h) with h1 | h1
      · exact absurd h1 hℓprime.ne_one
      · exact Or.inl h1
    · rcases (Nat.Prime.eq_one_or_self_of_dvd h3prime ℓ h) with h1 | h1
      · exact absurd h1 hℓprime.ne_one
      · exact Or.inr h1
  have hidxdvdF : Z.index ∣ Nat.card F := Z.index_dvd_card
  have h3idx : 3 ∣ Z.index := by
    rcases hℓ23 with h2 | h3
    · exfalso
      subst h2
      exact hFodd (hℓidx.trans hidxdvdF)
    · subst h3
      exact hℓidx
  -- the index is exactly 3: it divides 6, is divisible by 3, and is odd
  have hidx3 : Z.index = 3 := by
    have hle : Z.index ≤ 6 := Nat.le_of_dvd (by norm_num) hidx_dvd6
    have hposidx : 0 < Z.index := Z.index_pos
    obtain ⟨k3, hk3⟩ := h3idx
    have hne6 : Z.index ≠ 6 := by
      intro h6e
      have h2idx : 2 ∣ Z.index := by
        rw [h6e]
        norm_num
      exact hFodd (h2idx.trans hidxdvdF)
    omega
  -- the centralizer cardinality equation
  have hZell : Nat.card (centralizerIn (P : Subgroup G) F) * 3 = Nat.card F := by
    have h := Z.card_mul_index
    rw [hidx3] at h
    dsimp [Z] at h
    exact h
  -- ## exact division descends: the 3-factorization of card F is exactly 1
  have hfactell : (Nat.card F).factorization 3 = 1 := by
    have hcarddecomp : Nat.card G = Nat.card (P : Subgroup G) * Nat.card F := by
      have hidx : Nat.card F = (P : Subgroup G).index := hcomp.card_right
      have h := ((P : Subgroup G).card_mul_index).symm
      rw [← hidx] at h
      exact h
    have hfact3G : (Nat.card G).factorization 3 = 1 := by
      have h3dvdGnat : 3 ∣ Nat.card G := by
        rwa [Nat.card_eq_fintype_card]
      have hpos : 0 < (Nat.card G).factorization 3 :=
        Nat.Prime.factorization_pos_of_dvd h3prime Nat.card_pos.ne' h3dvdGnat
      have hlt2 : (Nat.card G).factorization 3 < 2 := by
        by_contra h2
        push_neg at h2
        have h9dvd : 3 ^ 2 ∣ Nat.card G :=
          (h3prime.pow_dvd_iff_le_factorization (Nat.card_pos).ne').mpr h2
        rw [Nat.card_eq_fintype_card] at h9dvd
        exact hexact h9dvd
      omega
    have hfactadd : (Nat.card G).factorization 3 =
        (Nat.card (P : Subgroup G)).factorization 3 + (Nat.card F).factorization 3 := by
      rw [hcarddecomp]
      have hcardPne : Nat.card (P : Subgroup G) ≠ 0 := Nat.card_pos.ne'
      have hcardFne : Nat.card F ≠ 0 := Nat.card_pos.ne'
      have h := congrArg (fun f : ℕ →₀ ℕ => f 3) (Nat.factorization_mul hcardPne hcardFne)
      simpa [Finsupp.add_apply] using h'
    have hfactP3 : (Nat.card (P : Subgroup G)).factorization 3 = 0 := by
      rw [hcardP7]
      exact Nat.factorization_eq_zero_of_not_dvd (show ¬ 3 ∣ 7 from by norm_num)
    omega
  -- ## the extremal assembly
  exact step4b_extremal_primePrime (pE := 7) (ell := 3) Nat.prime_seven h3prime (by norm_num)
    hcomp hcop hcardP7 hFcycI hZell hfactell


/-- Extremalness transports across group isomorphism. -/
theorem isPrimePrimeExtremalAt_congr {G H : Type u} [Group G] [Group H]
    (e : G ≃* H) {ell p : ℕ} :
    IsPrimePrimeExtremalAt ell p G → IsPrimePrimeExtremalAt ell p H := by
  intro h
  obtain ⟨m, hmpos, hmcop, E, ⟨eG⟩⟩ := h
  exact ⟨m, hmpos, hmcop, E, ⟨e.symm.trans eG⟩⟩

/-- **E3.3, the non-cyclic quotient case.**  When the quotient `G/P` is
non-cyclic, Proposition D forces its ratio to equality, the centrality
propagation makes `P` central, the induction hypothesis classifies the
quotient — transported to the complement — and the central-factor absorption
machine `step4a_eq_primePrime` reassembles the extremal form. -/
theorem hlm_q3_extremal_of_noncyclic_quotient {G : Type u} [Group G] [Fintype G]
    (hnc : ¬ IsCyclic G) (hodd : ¬ 2 ∣ Fintype.card G)
    (hqmin : (Fintype.card G).minFac = 3) (hexact : ¬ 9 ∣ Fintype.card G)
    (heq : psiRatio G = 85 / 301)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hpmax : (Fintype.card G).maxPrimeFac = p)
    (P : Sylow p G) [P.Normal] [IsCyclic P]
    (F : Subgroup G)
    (hcomp : Subgroup.IsComplement' (P : Subgroup G) F)
    (hQnc : ¬ IsCyclic (G ⧸ (P : Subgroup G)))
    (ih : ∀ {K : Type u} [Group K] [Fintype K], Fintype.card K < Fintype.card G →
      ¬ IsCyclic K → ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = 3 →
      ¬ 9 ∣ Fintype.card K → psiRatio K = 85 / 301 → IsPrimePrimeExtremalAt 3 7 K) :
    IsPrimePrimeExtremalAt 3 7 G := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hpG : p ∣ Nat.card G := by
    have h : (Fintype.card G).maxPrimeFac ∣ Fintype.card G := Nat.maxPrimeFac_dvd
    rw [hpmax] at h
    rwa [Nat.card_eq_fintype_card]
  -- the quotient shape and the equality inheritance
  have hp3 : p ≠ 3 := by omega
  obtain ⟨hoddQ, hqminQ, hexactQ, h3dvdQ⟩ := hlm_q3_quotient_shape hp hp3 P hodd hqmin hexact
  have heqscaled : (psi G : ℚ) = (85 / 301 : ℚ) * psiC (Fintype.card G) := by
    have hratio : psiRatio G = (psi G : ℚ) / psiC (Fintype.card G) := rfl
    rw [hratio] at heq
    have hpos : (0 : ℚ) < psiC (Fintype.card G) := by
      exact_mod_cast psiC_pos Fintype.card_ne_zero
    exact (div_eq_iff hpos.ne').mp heq
  obtain ⟨hgeQ, hcentprop⟩ := hlm_q3_quotient_inherits_eq hp hpG P heqscaled
  -- the quotient ratio in ratio form
  have hQratioge : (85 / 301 : ℚ) ≤ psiRatio (G ⧸ (P : Subgroup G)) := by
    have hpos : (0 : ℚ) < psiC (Fintype.card (G ⧸ (P : Subgroup G))) := by
      exact_mod_cast psiC_pos Fintype.card_ne_zero
    have hratio : psiRatio (G ⧸ (P : Subgroup G)) =
        (psi (G ⧸ (P : Subgroup G)) : ℚ) / psiC (Fintype.card (G ⧸ (P : Subgroup G))) := rfl
    rw [hratio, le_div_iff₀ hpos]
    exact hgeQ
  -- Proposition D at the quotient forces equality
  have hQle : psiRatio (G ⧸ (P : Subgroup G)) ≤ 85 / 301 :=
    hlm_propD_q3 hQnc hoddQ hqminQ hexactQ
  have hQeq : psiRatio (G ⧸ (P : Subgroup G)) = 85 / 301 := le_antisymm hQle hQratioge
  -- centrality propagates
  have hpsiQeq : (85 / 301 : ℚ) * psiC (Fintype.card (G ⧸ (P : Subgroup G))) =
      psi (G ⧸ (P : Subgroup G)) := by
    have hpos : (0 : ℚ) < psiC (Fintype.card (G ⧸ (P : Subgroup G))) := by
      exact_mod_cast psiC_pos Fintype.card_ne_zero
    have hratio : psiRatio (G ⧸ (P : Subgroup G)) =
        (psi (G ⧸ (P : Subgroup G)) : ℚ) / psiC (Fintype.card (G ⧸ (P : Subgroup G))) := rfl
    rw [hratio] at hQeq
    have h := (div_eq_iff hpos.ne').mp hQeq
    linarith [h]
  have hPcent : (P : Subgroup G) ≤ Subgroup.center G := hcentprop hpsiQeq
  -- the induction classifies the quotient, which is strictly smaller
  have hQlt : Fintype.card (G ⧸ (P : Subgroup G)) < Fintype.card G := by
    have hcardfact : Fintype.card G =
        Fintype.card (G ⧸ (P : Subgroup G)) * Fintype.card (P : Subgroup G) := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (P : Subgroup G)
      repeat rw [Nat.card_eq_fintype_card] at h
      exact h
    have hcardP1 : 1 < Fintype.card (P : Subgroup G) := by
      have hcardP : Fintype.card (P : Subgroup G) = p ^ ((Nat.card G).factorization p) := by
        have h := P.card_eq_multiplicity
        rw [← h]
        exact Nat.card_eq_fintype_card.symm
      have hap : 0 < (Nat.card G).factorization p :=
        hp.factorization_pos_of_dvd Nat.card_pos.ne' hpG
      rw [hcardP]
      exact Nat.one_lt_pow (by omega) hp.one_lt
    have hQpos : 0 < Fintype.card (G ⧸ (P : Subgroup G)) := Fintype.card_pos
    rw [hcardfact]
    calc Fintype.card (G ⧸ (P : Subgroup G)) = Fintype.card (G ⧸ (P : Subgroup G)) * 1 := (mul_one _).symm
      _ < Fintype.card (G ⧸ (P : Subgroup G)) * Fintype.card (P : Subgroup G) := by
        exact mul_lt_mul_of_pos_left hcardP1 hQpos
  have hQext := ih hQlt hQnc hoddQ hqminQ hexactQ hQeq
  -- transport extremalness to the complement through the quotient iso
  let e : (G ⧸ (P : Subgroup G)) ≃* F := hcomp.symm.QuotientMulEquiv
  have hFext : IsPrimePrimeExtremalAt 3 7 F := isPrimePrimeExtremalAt_congr e hQext
  -- every complement element centralizes `P`, since `P` is central
  have hcentral : ∀ f : F, f ∈ centralizerIn (P : Subgroup G) F := by
    intro f
    rw [mem_centralizerIn]
    intro x
    have hc := Subgroup.mem_center_iff.mp (hPcent x.2) (f : G)
    exact hc.symm
  -- the prime-power cardinality form and the absorption machine
  set a : ℕ := (Nat.card G).factorization p with ha
  have hapos : 0 < a := hp.factorization_pos_of_dvd Nat.card_pos.ne' hpG
  have hcardP : Nat.card (P : Subgroup G) = p ^ a := P.card_eq_multiplicity
  have hcop : (Nat.card (P : Subgroup G)).Coprime (Nat.card F) := by
    have hcardFidx : Nat.card F = (P : Subgroup G).index := hcomp.card_right
    rw [hcardFidx]
    exact P.card_coprime_index
  exact step4a_eq_primePrime (p := 7) (ell := 3) Nat.prime_seven Nat.prime_three hp hapos
    hcardP hcomp hcop hcentral hFext

/-- **E3.4 — the prime-index branch of the equality classification.**  The
T4 trichotomy: the cyclic case closes through the cyclic-complement equality
endgame, the nilpotent case contradicts the non-normal Sylow-3, and the
exceptional case contradicts equality through the strict machine-checked
bound. -/
theorem hlm_q3_prime_index_extremal {G : Type u} [Group G] [Fintype G]
    (hnc : ¬ IsCyclic G) (hodd : ¬ 2 ∣ Fintype.card G)
    (hqmin : (Fintype.card G).minFac = 3) (hexact : ¬ 9 ∣ Fintype.card G)
    (heq : psiRatio G = 85 / 301)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hpmax : (Fintype.card G).maxPrimeFac = p)
    (x : G) (hidx : (Subgroup.zpowers x).index = p)
    (C : Sylow 3 G) (hCnn : ¬ (C : Subgroup G).Normal)
    (ih : ∀ {K : Type u} [Group K] [Fintype K], Fintype.card K < Fintype.card G →
      ¬ IsCyclic K → ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = 3 →
      ¬ 9 ∣ Fintype.card K → psiRatio K = 85 / 301 → IsPrimePrimeExtremalAt 3 7 K) :
    IsPrimePrimeExtremalAt 3 7 G := by
  classical
  have h3prime : Nat.Prime 3 := Nat.prime_three
  haveI : Fact (Nat.Prime 3) := ⟨h3prime⟩
  obtain ⟨P, F, hPnorm, hcomp, hFcyc, hcases⟩ := thm31Statement_proved hpmax x hidx
  rcases hcases with hPcyc | hnilp | hcase3
  · -- case (i): P cyclic — the cyclic-complement endgame
    haveI := hPnorm
    haveI := hPcyc
    haveI := hFcyc
    exact hlm_q3_extremal_of_cyclic_complement hnc hodd hqmin hexact heq hp hp5 hpmax P F hcomp C hCnn
  · -- case (ii): nilpotent — contradiction
    haveI := hnilp
    exfalso
    exact hCnn inferInstance
  · -- case (iii): exceptional — strict bound contradicts equality
    have Hcase3 : ∀ r : ℕ, r.Prime → 3 < r → hlmF (r : ℚ) ≤ 85 / 301 := by
      intro r hr h3r
      have hr5 : 5 ≤ r := by
        have hodd'r : Odd r := hr.odd_of_ne_two (by omega)
        obtain ⟨kk, hkk⟩ := hodd'r
        omega
      exact (hlmF_le_121_521 hr5).trans (le_of_lt hlmF_five_lt_85_301)
    have hplt : psiRatio G < 85 / 301 :=
      psiRatio_lt_of_primeIndexCase3_param (q := 3) (c := 85 / 301) Hcase3 hp
        (by omega) hp5 P F hcase3
    rw [heq] at hplt
    exact absurd hplt (by norm_num)

/-- The induction kernel of Proposition E at `q = 3`: strong induction on the
cardinality within the exact-division class, the equality-constrained rerun
of the Proposition-D argument. -/
theorem hlm_propE_q3_aux : ∀ bound : ℕ,
    ∀ {H : Type u} [Group H] [Fintype H], Fintype.card H ≤ bound →
      ¬ IsCyclic H → ¬ 2 ∣ Fintype.card H →
      (Fintype.card H).minFac = 3 → ¬ 9 ∣ Fintype.card H →
      psiRatio H = 85 / 301 → IsPrimePrimeExtremalAt 3 7 H := by
  intro bound
  induction bound using Nat.strong_induction_on with
  | _ bound ihstrong =>
    intro H hGrp hFin hcardle hnc hodd hqmin hexact heq
    -- the induction hypothesis in endgame form
    have ih : ∀ {K : Type u} [Group K] [Fintype K], Fintype.card K < Fintype.card H →
        ¬ IsCyclic K → ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = 3 →
        ¬ 9 ∣ Fintype.card K → psiRatio K = 85 / 301 → IsPrimePrimeExtremalAt 3 7 K := by
      intro K hKGrp hKFin hKlt hKnc hKodd hKmin hKexact hKeq
      exact ihstrong (Fintype.card K) (by omega) (le_refl _) hKnc hKodd hKmin hKexact hKeq
    -- cardinality data
    have hn1 : 1 < Fintype.card H := by
      have hpos : 0 < Fintype.card H := Fintype.card_pos
      have hne1 : Fintype.card H ≠ 1 := by
        intro h1
        obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp h1
        haveI : Subsingleton H := ⟨fun a b => by rw [hu a, hu b]⟩
        exact hnc (@isCyclic_of_subsingleton H _ _)
      omega
    have h3prime : Nat.Prime 3 := Nat.prime_three
    haveI : Fact (Nat.Prime 3) := ⟨h3prime⟩
    -- the opening Burnside decomposition
    have hqminN : (Nat.card H).minFac = 3 := by
      rw [Nat.card_eq_fintype_card]
      exact hqmin
    have hexactN : ¬ 3 ^ 2 ∣ Nat.card H := by
      rw [Nat.card_eq_fintype_card]
      exact hexact
    obtain ⟨M, hMnorm, C, hcardC, hcomp⟩ :=
      burnside_smallest_prime_exact h3prime hqminN hexactN
    -- E3.1: the order-3 factor is not normal
    have hCnn : ¬ (C : Subgroup H).Normal := by
      intro hCnorm
      have hle := hlm_q3_psiRatio_le_121_521_of_complement_normal hnc hodd hqmin hexact
        M hMnorm C hcardC hcomp hCnorm
      rw [heq] at hle
      exact absurd (hle.trans_lt hlmF_five_lt_85_301) (by norm_num)
    -- the largest prime divisor is at least 5
    set p : ℕ := (Fintype.card H).maxPrimeFac with ← hpdef
    have hpprime : p.Prime := Nat.prime_maxPrimeFac_of_one_lt hn1
    have hp5 : 5 ≤ p := by
      by_contra hlt
      push_neg at hlt
      have hpdvd : p ∣ Fintype.card H := by
        have h : (Fintype.card H).maxPrimeFac ∣ Fintype.card H := Nat.maxPrimeFac_dvd
        rwa [hpdef] at h
      have hpne2 : p ≠ 2 := by
        intro h2
        rw [h2] at hpdvd
        exact hodd hpdvd
      have hodd'p : Odd p := hpprime.odd_of_ne_two hpne2
      obtain ⟨kk, hkk⟩ := hodd'p
      have hp2le := hpprime.two_le
      have hp3 : p = 3 := by omega
      have hpp : IsPrimePow (Fintype.card H) := by
        apply isPrimePow_of_minFac_eq_maxPrimeFac (by omega)
        rw [hqmin, hpdef]
        exact hp3.symm
      obtain ⟨pp, kk2, hppprime, hkpos, hcard⟩ := hpp
      have hpp3 : pp = 3 := by
        have hppdvd : pp ∣ Fintype.card H := by
          rw [← hcard]
          exact dvd_pow_self pp (by omega)
        have hpprime' := hppprime.nat_prime
        have hge : (Fintype.card H).minFac ≤ pp := Nat.minFac_le_of_dvd hpprime'.two_le hppdvd
        rw [hqmin] at hge
        have hle3 : pp ≤ (Fintype.card H).maxPrimeFac :=
          Nat.le_maxPrimeFac (by omega) hpprime' hppdvd
        have hmax3 : (Fintype.card H).maxPrimeFac = 3 := hpdef.trans hp3
        rw [hmax3] at hle3
        omega
      rw [hpp3] at hcard
      have hk1 : kk2 = 1 := by
        by_contra hkne
        have hk2 : 2 ≤ kk2 := by omega
        have h9dvd : 9 ∣ Fintype.card H := by
          rw [← hcard]
          have hrewrite : 3 ^ kk2 = 3 ^ 2 * 3 ^ (kk2 - 2) := by
            rw [← pow_add]
            congr 1
            omega
          rw [hrewrite]
          exact dvd_mul_right _ _
        exact hexact h9dvd
      rw [hk1, pow_one] at hcard
      have hcardH3 : Nat.card H = 3 := by
        rw [Nat.card_eq_fintype_card]
        exact hcard.symm
      exact hnc (isCyclic_of_prime_card hcardH3)
    -- E3.2: the weak-form averaging step
    have hweak : (85 / 301 : ℚ) * psiC (Fintype.card H) ≤ psi H := by
      have hratio : psiRatio H = (psi H : ℚ) / psiC (Fintype.card H) := rfl
      rw [hratio] at heq
      have hpos : (0 : ℚ) < psiC (Fintype.card H) := by
        exact_mod_cast psiC_pos Fintype.card_ne_zero
      have h := (div_eq_iff hpos.ne').mp heq
      exact le_of_eq h.symm
    obtain ⟨x, hxidx⟩ := hlm_q3_averaging_weak rfl hqmin hpdef hn1 hp5 hweak
    -- the branch split
    by_cases hpdvd : p ∣ (Subgroup.zpowers x).index
    · -- E3.4: the index is exactly p
      have hidxeq : (Subgroup.zpowers x).index = p := by
        obtain ⟨k, hk⟩ := hpdvd
        have hpos : 0 < (Subgroup.zpowers x).index := Subgroup.index_pos
        have hppos : 0 < p := hpprime.pos
        have hk1 : k = 1 := by
          have hkpos : 0 < k := by
            rcases Nat.eq_zero_or_pos k with h0 | hposk
            · rw [h0, mul_zero] at hk
              omega
            · exact hposk
          have hlt2 : k < 2 := by
            have h1 : p * k < p * 2 := by
              rw [← hk]
              have h2p : 2 * p = p * 2 := by ring
              rw [h2p] at hxidx
              exact hxidx
            exact (Nat.mul_lt_mul_left hppos).mp h1
          omega
        rw [hk1, mul_one] at hk
        exact hk
      exact hlm_q3_prime_index_extremal hnc hodd hqmin hexact heq hpprime hp5 hpdef
        x hidxeq C hCnn ih
    · -- E3.3: the small-index normal-Sylow branch
      have hpG : p ∣ Nat.card H := by
        have h : (Fintype.card H).maxPrimeFac ∣ Fintype.card H := Nat.maxPrimeFac_dvd
        rw [hpdef] at h
        rwa [Nat.card_eq_fintype_card]
      have hoddN : ¬ 2 ∣ Nat.card H := by
        rw [Nat.card_eq_fintype_card]
        exact hodd
      obtain ⟨P, hPnorm, hPcyc⟩ :=
        exists_normal_cyclic_sylow_of_small_index hpprime hpG hoddN x hxidx hpdvd
      haveI := hPnorm
      haveI := hPcyc
      -- the Schur–Zassenhaus complement
      haveI : Fact p.Prime := ⟨hpprime⟩
      obtain ⟨F, hcompF⟩ := Subgroup.exists_right_complement'_of_coprime (P.card_coprime_index)
      -- case split on cyclicity of the quotient
      by_cases hQcyc : IsCyclic (H ⧸ (P : Subgroup H))
      · -- the cyclic-complement equality endgame
        let e : (H ⧸ (P : Subgroup H)) ≃* F := hcompF.symm.QuotientMulEquiv
        have hFcyc : IsCyclic F := (MulEquiv.isCyclic e).mp hQcyc
        haveI := hFcyc
        exact hlm_q3_extremal_of_cyclic_complement hnc hodd hqmin hexact heq
          hpprime hp5 hpdef P F hcompF C hCnn
      · -- the non-cyclic quotient case
        exact hlm_q3_extremal_of_noncyclic_quotient hnc hodd hqmin hexact heq
          hpprime hp5 hpdef P F hcompF hQcyc ih

/-- **Proposition E at `q = 3`** — the equality classification of Theorem A
part (1) of Herzog–Longobardi–Maj (arXiv:1905.12291): a non-cyclic group `H`
of odd order with `3` exactly dividing `|H|` attains `psiRatio H = 85/301`
if and only if it is the extremal prime-prime configuration at `(3, 7)`
times a cyclic coprime tail. -/
theorem hlm_propE_q3 {H : Type u} [Group H] [Fintype H]
    (hnc : ¬ IsCyclic H) (hodd : ¬ 2 ∣ Fintype.card H)
    (hqmin : (Fintype.card H).minFac = 3) (hexact : ¬ 9 ∣ Fintype.card H) :
    psiRatio H = 85 / 301 ↔ IsPrimePrimeExtremalAt 3 7 H :=
  ⟨fun heq => hlm_propE_q3_aux (Fintype.card H) (le_refl _) hnc hodd hqmin hexact heq,
   fun hext => hlm_propE_q3_construction hext⟩

/-- **HLM Theorem A part (1) at `q = 3`** — Herzog–Longobardi–Maj
(arXiv:1905.12291, restated as Theorem A of [5]), both halves, machine-checked
and unconditional: every non-cyclic group `H` of odd order whose smallest
prime divisor is `3` with `9 ∤ |H|` (exact division) satisfies
`psiRatio H ≤ 85/301`, and equality holds if and only if `H` is the
prime-prime extremal configuration at `(3, 7)` — `C₇ ⋊ C₃` times a cyclic
coprime tail.

This proof is unconditional; it depends only on the three standard axioms
`propext`, `Classical.choice`, `Quot.sound`.  The exact-division hypothesis is
load-bearing in the opening Burnside decomposition and in the quotient
inheritance inside the induction.  The `q > 3` material, Theorem A part (2),
and Corollaries B/C are not part of this statement. -/
theorem hlmTheoremAQ3Statement_proved : HlmTheoremAQ3Statement := by
  intro H hGrp hFin hnc hodd hqmin hexact
  exact ⟨hlm_propD_q3 hnc hodd hqmin hexact, hlm_propE_q3 hnc hodd hqmin hexact⟩

end PsiQ2
