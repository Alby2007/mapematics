import PsiQ2.General.PrimeIndex
import PsiQ2.General.HLMOddDescent
import PsiQ2.General.HLMStructuralGlue
import PsiQ2.General.HLMLemma25
import PsiQ2.General.HLMTheoremAArithmetic
import PsiQ2.General.EqualityTools
import PsiQ2.General.SylowSmallIndex
import PsiQ2.Parametric.Bounds

/-!
# Proposition D at `q = 3` — the inequality half of HLM Theorem A

The Workstream-5 package of gt-brief-03: **Proposition D of Herzog–Longobardi–
Maj (arXiv:1905.12291) at `q = 3`**, the inequality half of Theorem A part (1):
every non-cyclic group `H` of odd order with `3` exactly dividing `|H|`
satisfies `psiRatio H ≤ 85/301`.

The assembly follows the extraction document `docs/gt_dependencies.md` §3.4.1
line by line:

* **D3.1** (`hlm_q3_complement_nonnormal`) — the direct-product exclusion: in
  the Burnside decomposition `G = M ⋊ C`, normality of the order-3 factor
  would make the product direct (the coprime commutator argument through
  mathlib's `Subgroup.commute_of_normal_of_disjoint` and the project's
  `mulEquivProdOfCentralisingComplement`), and then brief-02's `f`-bound
  applied to the non-cyclic odd-order `M` forces the ratio below `85/301`.
  This is the consumption point of `thm9StatementOdd_proved` — the coupling
  input of the whole track.
* **D3.2** (`hlm_q3_averaging`) — the T1-averaging step: under the strict
  comparison, an element whose cyclic subgroup has index below `2p` at the
  largest prime divisor `p`.
* **D3.3** (`hlm_q3_sylow_endgame`) — the normal-Sylow branch: the quotient
  descent (`hlm_q3_quotient_shape`, `hlm_q3_quotient_cyclic`,
  `hlm_quotient_inherits_const`), the Workstream-4 normalisation chain, the
  modular deduction forcing `p ≥ 7`, and Lemma 2.5 closing through
  `gq3_antitone` at `g₃(7) = 85/301`.
* **D3.4** (`hlm_q3_prime_index_branch`) — the prime-index branch: the T4
  trichotomy `thm31Statement_proved`, the nilpotent case forcing the Sylow-3
  normal, and the exceptional case already machine-checked through
  `psiRatio_lt_of_primeIndexCase3_param`.

The induction runs on `|G|` within the exact-division class
(`hlm_propD_q3_aux`): the quotient `G/P` inherits exact divisibility by 3
(`hlm_q3_quotient_shape`), which is what keeps the induction inside the
theorem's class — one of the two load-bearing uses of the exact-division
hypothesis.
-/

namespace PsiQ2

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

/-- **D3.2 — the small-index element.**  Under the strict comparison
`85/301 < psiRatio G` at smallest prime 3 and largest prime `p`, T1-averaging
produces an element whose cyclic subgroup has index below `2p`. -/
theorem hlm_q3_averaging {G : Type*} [Group G] [Fintype G] {n p : ℕ}
    (hcard : Fintype.card G = n) (hq : n.minFac = 3) (hp : n.maxPrimeFac = p)
    (hn1 : 1 < n) (hp5 : 5 ≤ p)
    (hcontra : (85 / 301 : ℚ) < psiRatio G) :
    ∃ x : G, (Subgroup.zpowers x).index < 2 * p := by
  have hpposN : 0 < p := by
    have hpprime : n.maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt hn1
    omega
  have hnpos : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn0 : n ≠ 0 := by omega
  have hpsiCpos : (0 : ℚ) < psiC n := by exact_mod_cast psiC_pos hn0
  -- unpack the strict comparison
  have hcontra' : (85 / 301 : ℚ) * psiC n < psi G := by
    have hratio : psiRatio G = (psi G : ℚ) / psiC n := by
      dsimp [psiRatio]
      rw [hcard]
    rw [hratio] at hcontra
    exact (lt_div_iff₀ hpsiCpos).mp hcontra
  -- T1 input at q = 3
  have hT1 : (3 : ℚ) * (n : ℚ) ^ 2 / (p + 1) ≤ psiC n := by
    have h := psiC_lower hn1
    rw [hq, hp] at h
    exact h
  -- multiply through
  have hp1pos : (0 : ℚ) < p + 1 := by positivity
  have hkey : (85 / 301 : ℚ) * ((3 : ℚ) * (n : ℚ) ^ 2 / (p + 1)) < psi G := by
    calc (85 / 301 : ℚ) * ((3 : ℚ) * (n : ℚ) ^ 2 / (p + 1))
        ≤ (85 / 301 : ℚ) * psiC n := by
          apply mul_le_mul_of_nonneg_left hT1 (by norm_num)
      _ < psi G := hcontra'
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
  have hsumlt : ∑ _x : G, C * (n : ℚ) < ∑ x : G, (orderOf x : ℚ) := by
    have hsumconst : ∑ _x : G, C * (n : ℚ) = C * (n : ℚ) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, hcard]
      simp [nsmul_eq_mul]
      ring
    rw [hsumconst, ← hsumcast]
    exact hkey
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_of_sum_lt hsumlt
  refine ⟨x, ?_⟩
  -- index arithmetic
  have hordx : (C * (n : ℚ)) < orderOf x := hx
  have hmul : orderOf x * (Subgroup.zpowers x).index = n := by
    have hnat := Subgroup.card_mul_index (Subgroup.zpowers x)
    repeat rw [Nat.card_eq_fintype_card] at hnat
    rw [Fintype.card_zpowers] at hnat
    rw [hcard] at hnat
    exact hnat
  have hmulQ : (orderOf x : ℚ) * ((Subgroup.zpowers x).index : ℚ) = n := by
    exact_mod_cast hmul
  have hordpos : (0 : ℚ) < orderOf x := by exact_mod_cast orderOf_pos x
  have hlt1 : C * ((orderOf x : ℚ) * ((Subgroup.zpowers x).index : ℚ)) < orderOf x := by
    rw [hmulQ]
    exact hordx
  have hindexlt : C * ((Subgroup.zpowers x).index : ℚ) < 1 := by
    have h1 : C * ((orderOf x : ℚ) * ((Subgroup.zpowers x).index : ℚ)) =
        (orderOf x : ℚ) * (C * ((Subgroup.zpowers x).index : ℚ)) := by ring
    rw [h1] at hlt1
    exact (mul_lt_mul_iff_of_pos_left hordpos).mp (by simpa using hlt1)
  -- index < 1/C = 301(p+1)/255 < 2p
  have hone : ((Subgroup.zpowers x).index : ℚ) < 1 / C := by
    rw [← mul_lt_mul_iff_of_pos_left hCpos, mul_div_cancel₀ 1 (ne_of_gt hCpos)]
    exact hindexlt
  have hone2 : (1 : ℚ) / C = 301 * (p + 1) / 255 := by
    rw [hC]
    field_simp
  rw [hone2] at hone
  -- 301(p+1)/255 < 2p since p ≥ 5
  have hp5Q : (5 : ℚ) ≤ p := by exact_mod_cast hp5
  have harith : 301 * ((p : ℚ) + 1) / 255 < 2 * p := by
    rw [div_lt_iff₀ (by norm_num : (0:ℚ) < 255)]
    have : (301 : ℚ) * ((p : ℚ) + 1) < 510 * p := by linarith
    linarith
  have hfinal : ((Subgroup.zpowers x).index : ℚ) < 2 * p := lt_trans hone harith
  exact_mod_cast hfinal


/-- The constant-generic form of brief-02's `hlm_quotient_inherits`: the
strict scaled comparison descends to the quotient by a normal cyclic Sylow
subgroup.  Identical proof, parametric coefficient — brief-02's version is
frozen at `hlmF q` and left untouched. -/
theorem hlm_quotient_inherits_const {G : Type*} [Group G] [Fintype G] {p : ℕ}
    (hp : p.Prime) (hpG : p ∣ Nat.card G)
    (P : Sylow p G) [P.Normal] [IsCyclic P]
    {c : ℚ} (hcontra : c * (psiC (Fintype.card G) : ℚ) < psi G) :
    c * (psiC (Fintype.card (G ⧸ (P : Subgroup G))) : ℚ) <
      psi (G ⧸ (P : Subgroup G)) := by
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
  have hbound := (psi_sylow_factor_bound hp hpG P).1
  have hpsiP : psi (P : Subgroup G) = psiC (Fintype.card (P : Subgroup G)) :=
    psi_of_cyclic (P : Subgroup G)
  have hcontraQ : c * ((psiC (Fintype.card (G ⧸ (P : Subgroup G))) : ℚ) *
      psiC (Fintype.card (P : Subgroup G))) < psi G := by
    have hcardcast : ((psiC (Fintype.card G) : ℕ) : ℚ) =
        (psiC (Fintype.card (G ⧸ (P : Subgroup G))) : ℚ) * psiC (Fintype.card (P : Subgroup G)) := by
      rw [hpsiCG]
      push_cast
      ring
    rw [hcardcast] at hcontra
    exact hcontra
  have hboundQ : (psi G : ℚ) ≤
      psiC (Fintype.card (P : Subgroup G)) * psi (G ⧸ (P : Subgroup G)) := by
    have hboundcast : (psi G : ℚ) ≤
        (psi (P : Subgroup G) : ℚ) * psi (G ⧸ (P : Subgroup G)) := by
      exact_mod_cast hbound
    rw [hpsiP] at hboundcast
    exact hboundcast
  have hposP : (0 : ℚ) < psiC (Fintype.card (P : Subgroup G)) := by
    exact_mod_cast psiC_pos Fintype.card_ne_zero
  have hchain : c * ((psiC (Fintype.card (G ⧸ (P : Subgroup G))) : ℚ) *
      psiC (Fintype.card (P : Subgroup G))) <
      psiC (Fintype.card (P : Subgroup G)) * psi (G ⧸ (P : Subgroup G)) :=
    lt_of_lt_of_le hcontraQ hboundQ
  have hcom : c * ((psiC (Fintype.card (G ⧸ (P : Subgroup G))) : ℚ) *
      psiC (Fintype.card (P : Subgroup G))) =
      psiC (Fintype.card (P : Subgroup G)) *
        (c * psiC (Fintype.card (G ⧸ (P : Subgroup G)))) := by ring
  rw [hcom] at hchain
  exact (mul_lt_mul_iff_of_pos_left hposP).mp hchain

/-- Exact division by 3 descends to the quotient by a normal Sylow subgroup
of a larger prime: the quotient still has smallest prime divisor 3, exactly
one factor of 3, odd order, and `3` divides it. -/
theorem hlm_q3_quotient_shape {G : Type*} [Group G] [Fintype G] {p : ℕ}
    (hp : p.Prime) (hp3 : p ≠ 3)
    (P : Sylow p G) [P.Normal]
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hqmin : (Fintype.card G).minFac = 3) (hexact : ¬ 9 ∣ Fintype.card G) :
    ¬ 2 ∣ Fintype.card (G ⧸ (P : Subgroup G)) ∧
    (Fintype.card (G ⧸ (P : Subgroup G))).minFac = 3 ∧
    ¬ 9 ∣ Fintype.card (G ⧸ (P : Subgroup G)) ∧
    3 ∣ Fintype.card (G ⧸ (P : Subgroup G)) := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hcardQdvd : Fintype.card (G ⧸ (P : Subgroup G)) ∣ Fintype.card G := by
    have h := Subgroup.card_quotient_dvd_card (P : Subgroup G)
    repeat rw [Nat.card_eq_fintype_card] at h
    exact h
  have hoddQ : ¬ 2 ∣ Fintype.card (G ⧸ (P : Subgroup G)) := by
    intro h2
    exact hodd (h2.trans hcardQdvd)
  have hexactQ : ¬ 9 ∣ Fintype.card (G ⧸ (P : Subgroup G)) := by
    intro h9
    exact hexact (h9.trans hcardQdvd)
  have h3dvdG : 3 ∣ Fintype.card G := by
    have hmf := Nat.minFac_dvd (Fintype.card G)
    rw [hqmin] at hmf
    exact hmf
  -- 3 divides the quotient since it does not divide the prime-power kernel
  have h3dvdQ : 3 ∣ Fintype.card (G ⧸ (P : Subgroup G)) := by
    have hcardfact : Fintype.card G =
        Fintype.card (G ⧸ (P : Subgroup G)) * Fintype.card (P : Subgroup G) := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (P : Subgroup G)
      repeat rw [Nat.card_eq_fintype_card] at h
      exact h
    have h3prime : Nat.Prime 3 := Nat.prime_three
    rcases h3prime.dvd_mul.mp (hcardfact ▸ h3dvdG) with h | h
    · exact h
    · exfalso
      -- 3 divides card P = p^a, impossible for p ≠ 3
      have hcardP : Fintype.card (P : Subgroup G) = p ^ ((Nat.card G).factorization p) := by
        have h := P.card_eq_multiplicity
        rw [← h]
        exact Nat.card_eq_fintype_card.symm
      rw [hcardP] at h
      have h3dvdp : 3 ∣ p := h3prime.dvd_of_dvd_pow h
      have heq : p = 3 := (hp.dvd_iff_eq (Nat.Prime.ne_one h3prime)).mp h3dvdp
      exact hp3 heq
  -- minFac of the quotient is 3: 3 divides it, and nothing smaller can
  have hqminQ : (Fintype.card (G ⧸ (P : Subgroup G))).minFac = 3 := by
    set m := Fintype.card (G ⧸ (P : Subgroup G)) with hm
    have hm3 : 3 ≤ m := by
      have hmpos : 0 < m := Fintype.card_pos
      have h3d : 3 ∣ m := h3dvdQ
      omega
    have hupper : m.minFac ≤ 3 :=
      Nat.minFac_le_of_dvd (by norm_num : 2 ≤ 3) h3dvdQ
    have hlower : 3 ≤ m.minFac := by
      have hmfp : m.minFac.Prime := Nat.minFac_prime (by omega : m ≠ 1)
      have hmfdvd : m.minFac ∣ m := Nat.minFac_dvd m
      have hmfG : m.minFac ∣ Fintype.card G := hmfdvd.trans hcardQdvd
      have hmfp2 : 2 ≤ m.minFac := hmfp.two_le
      -- minFac of the quotient is a prime divisor of G, hence at least 3
      have hge : (Fintype.card G).minFac ≤ m.minFac :=
        Nat.minFac_le_of_dvd hmfp.two_le hmfG
      rw [hqmin] at hge
      exact hge
    exact le_antisymm hupper hlower
  exact ⟨hoddQ, hqminQ, hexactQ, h3dvdQ⟩


theorem hlm_q3_quotient_cyclic {H : Type u} [Group H] [Fintype H] {p : ℕ}
    (hp : p.Prime) (hp3 : p ≠ 3)
    (hodd : ¬ 2 ∣ Fintype.card H)
    (hqmin : (Fintype.card H).minFac = 3) (hexact : ¬ 9 ∣ Fintype.card H)
    (P : Sylow p H) [P.Normal] [IsCyclic P]
    (hpG : p ∣ Nat.card H)
    (hcontra : (85 / 301 : ℚ) * (psiC (Fintype.card H) : ℚ) < psi H)
    (ih : ∀ {K : Type u} [Group K] [Fintype K], Fintype.card K < Fintype.card H →
      ¬ IsCyclic K → ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = 3 →
      ¬ 9 ∣ Fintype.card K → psiRatio K ≤ 85 / 301) :
    ∃ F : Subgroup H, IsCyclic F ∧ Subgroup.IsComplement' (P : Subgroup H) F := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  set Q := H ⧸ (P : Subgroup H) with hQ
  -- descent of the strict comparison
  have hdescent : (85 / 301 : ℚ) * (psiC (Fintype.card Q) : ℚ) < psi Q :=
    hlm_quotient_inherits_const hp hpG P hcontra
  -- the quotient is cyclic: shape inheritance plus induction
  have hQcyc : IsCyclic Q := by
    by_contra hnotcyc
    obtain ⟨hoddQ, hqminQ, hexactQ, h3dvdQ⟩ := hlm_q3_quotient_shape hp hp3 P hodd hqmin hexact
    -- the quotient is strictly smaller
    have hcardlt : Fintype.card Q < Fintype.card H := by
      have hcardfact : Fintype.card H = Fintype.card Q * Fintype.card (P : Subgroup H) := by
        have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (P : Subgroup H)
        repeat rw [Nat.card_eq_fintype_card] at h
        exact h
      have hcardP1 : 1 < Fintype.card (P : Subgroup H) := by
        have hcardP : Fintype.card (P : Subgroup H) = p ^ ((Nat.card H).factorization p) := by
          have h := P.card_eq_multiplicity
          rw [← h]
          exact Nat.card_eq_fintype_card.symm
        have hap : 0 < (Nat.card H).factorization p :=
          hp.factorization_pos_of_dvd Nat.card_pos.ne' hpG
        rw [hcardP]
        exact Nat.one_lt_pow (by omega) hp.one_lt
      have hQpos : 0 < Fintype.card Q := Fintype.card_pos
      rw [hcardfact]
      calc Fintype.card Q = Fintype.card Q * 1 := (mul_one _).symm
        _ < Fintype.card Q * Fintype.card (P : Subgroup H) := by
          exact mul_lt_mul_of_pos_left hcardP1 hQpos
    have hIH := ih hcardlt hnotcyc hoddQ hqminQ hexactQ
    -- contradiction with the descent
    have hpsiCQpos : (0 : ℚ) < psiC (Fintype.card Q) := by
      exact_mod_cast psiC_pos Fintype.card_ne_zero
    have hle : (psi Q : ℚ) ≤ 85 / 301 * psiC (Fintype.card Q) := by
      have hratio : psiRatio Q = (psi Q : ℚ) / psiC (Fintype.card Q) := rfl
      rw [hratio] at hIH
      exact (div_le_iff₀ hpsiCQpos).mp hIH
    exact absurd hle (not_le_of_gt hdescent)
  -- Schur–Zassenhaus
  obtain ⟨F, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime (P.card_coprime_index)
  let e : Q ≃* F := hcomp.symm.QuotientMulEquiv
  have hFcyc : IsCyclic F := (MulEquiv.isCyclic e).mp hQcyc
  exact ⟨F, hFcyc, hcomp⟩

/-- **The q = 3 Sylow endgame** — the reusable contradiction machine shared
by both branches of Proposition D: given a normal cyclic Sylow `p`-subgroup
at the largest prime and the non-normal Sylow-3 witness, the descent closes
through the quotient-cyclic extraction, Burnside complementarity, the
normalisation chain, the modular deduction, and Lemma 2.5. -/
theorem hlm_q3_sylow_endgame {H : Type u} [Group H] [Fintype H] {p : ℕ}
    (hp : p.Prime) (hp5 : 5 ≤ p) (hpmax : (Fintype.card H).maxPrimeFac = p)
    (hnc : ¬ IsCyclic H) (hodd : ¬ 2 ∣ Fintype.card H)
    (hqmin : (Fintype.card H).minFac = 3) (hexact : ¬ 9 ∣ Fintype.card H)
    (P : Sylow p H) [P.Normal] [IsCyclic P]
    (hcontra : (85 / 301 : ℚ) < psiRatio H)
    (C : Sylow 3 H) (hCnn : ¬ (C : Subgroup H).Normal)
    (ih : ∀ {K : Type u} [Group K] [Fintype K], Fintype.card K < Fintype.card H →
      ¬ IsCyclic K → ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = 3 →
      ¬ 9 ∣ Fintype.card K → psiRatio K ≤ 85 / 301) :
    False := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  have hp3 : p ≠ 3 := by omega
  have hn1 : 1 < Fintype.card H := by
    have h3dvd : 3 ∣ Fintype.card H := by
      have hmf := Nat.minFac_dvd (Fintype.card H)
      rw [hqmin] at hmf
      exact hmf
    have hpos := Fintype.card_pos (α := H)
    omega
  -- p divides the cardinality
  have hpGF : p ∣ Fintype.card H := by
    have hpd : (Fintype.card H).maxPrimeFac ∣ Fintype.card H := Nat.maxPrimeFac_dvd
    rw [hpmax] at hpd
    exact hpd
  have hpG : p ∣ Nat.card H := by
    rwa [Nat.card_eq_fintype_card]
  -- the scaled strict comparison
  have hcontra' : (85 / 301 : ℚ) * (psiC (Fintype.card H) : ℚ) < psi H := by
    have hpsiCpos : (0 : ℚ) < psiC (Fintype.card H) := by
      exact_mod_cast psiC_pos Fintype.card_ne_zero
    have hratio : psiRatio H = (psi H : ℚ) / psiC (Fintype.card H) := rfl
    rw [hratio] at hcontra
    exact (lt_div_iff₀ hpsiCpos).mp hcontra
  -- the cyclic complement
  obtain ⟨F, hFcyc, hcomp⟩ := hlm_q3_quotient_cyclic hp hp3 hodd hqmin hexact P hpG hcontra' ih
  haveI : IsCyclic F := hFcyc
  haveI : IsCyclic (P : Subgroup H) := inferInstance
  -- cardinality decomposition
  set a : ℕ := (Nat.card H).factorization p with ha
  have hapos : 0 < a := hp.factorization_pos_of_dvd Nat.card_pos.ne' hpG
  have hcardP : Nat.card (P : Subgroup H) = p ^ a := P.card_eq_multiplicity
  have hcop : (Nat.card (P : Subgroup H)).Coprime (Nat.card F) := by
    have hcardFidx : Nat.card F = (P : Subgroup H).index := hcomp.card_right
    rw [hcardFidx]
    exact P.card_coprime_index
  -- 3 divides card F (through the quotient)
  have hF3 : 3 ∣ Fintype.card F := by
    obtain ⟨hoddQ, hqminQ, hexactQ, h3dvdQ⟩ := hlm_q3_quotient_shape hp hp3 P hodd hqmin hexact
    have hcardFQ : Nat.card F = Nat.card (H ⧸ (P : Subgroup H)) := by
      have h1 : Nat.card F = (P : Subgroup H).index := hcomp.card_right
      rw [h1, Subgroup.index_eq_card]
    have h3dvdQnat : 3 ∣ Nat.card (H ⧸ (P : Subgroup H)) := by
      rwa [Nat.card_eq_fintype_card]
    have h3dvdFnat : 3 ∣ Nat.card F := by
      rw [hcardFQ]
      exact h3dvdQnat
    rwa [Nat.card_eq_fintype_card] at h3dvdFnat
  -- the chain: no 3-torsion in the centralizer
  have h3dvdG : 3 ∣ Fintype.card H := by
    have hmf := Nat.minFac_dvd (Fintype.card H)
    rw [hqmin] at hmf
    exact hmf
  have hcent : ¬ 3 ∣ Fintype.card (centralizerIn (P : Subgroup H) F) :=
    sylow_minFac_nonnormal_forces_coprime_action hcomp h3dvdG hexact C hCnn
  -- the modular deduction
  have h3pred : 3 ∣ p - 1 :=
    hlm_modular_deduction hp hp3 hapos hcardP hF3 hcent
  -- p ≥ 7
  have hp7 : 7 ≤ p := by
    omega
  -- Lemma 2.5
  have hqminF : ∀ r : ℕ, r.Prime → r ∣ Fintype.card F → 3 ≤ r := by
    intro r hr hrdvd
    have hrH : r ∣ Fintype.card H := by
      have hdvd : Nat.card F ∣ Nat.card H := Subgroup.card_subgroup_dvd_card _
      repeat rw [Nat.card_eq_fintype_card] at hdvd
      exact hrdvd.trans hdvd
    have hge : (Fintype.card H).minFac ≤ r := Nat.minFac_le_of_dvd hr.two_le hrH
    rw [hqmin] at hge
    exact hge
  have hle25 : psiRatio H ≤ hlmGQ 3 p :=
    (hlm_lemma25 hp (by norm_num : 3 ≤ 3) (P : Subgroup H) F hapos hcardP hcomp hcop hqminF hnc).1
  have hgq : hlmGQ 3 p ≤ hlmGQ 3 7 := gq3_antitone hp7
  have hgq7 : hlmGQ 3 7 = 85 / 301 := gq3_at_seven
  rw [hgq7] at hgq
  exact absurd (hle25.trans hgq) (not_le_of_gt hcontra)


/-- **D3.1 — the direct-product exclusion.**  In the Burnside decomposition
`G = M ⋊ C` at exact division by `3`, if the order-3 factor `C` were normal,
the coprime-action commutator argument would make the semidirect product
direct; then `M` is non-cyclic of odd order with primes at least `5`, and
brief-02's `f`-bound forces the ratio below `85/301` — contradiction. -/
theorem hlm_q3_complement_nonnormal {G : Type u} [Group G] [Fintype G]
    (hnc : ¬ IsCyclic G) (hodd : ¬ 2 ∣ Fintype.card G)
    (hqmin : (Fintype.card G).minFac = 3) (hexact : ¬ 9 ∣ Fintype.card G)
    (hcontra : (85 / 301 : ℚ) < psiRatio G)
    (M : Subgroup G) (hMnorm : M.Normal) (C : Sylow 3 G)
    (hcardC : Nat.card (C : Subgroup G) = 3)
    (hcomp : Subgroup.IsComplement' M (C : Subgroup G)) :
    ¬ (C : Subgroup G).Normal := by
  classical
  haveI := hMnorm
  have h3prime : Nat.Prime 3 := Nat.prime_three
  haveI : Fact (Nat.Prime 3) := ⟨h3prime⟩
  intro hCnorm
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
  -- the chain closes
  have hchain : psiRatio ↥M < 85 / 301 :=
    lt_of_le_of_lt (hMbound.trans (hlmF_le_121_521 hmf5)) hlmF_five_lt_85_301
  rw [← hratioG] at hchain
  exact (not_lt_of_gt hcontra) hchain


/-- **D3.4 — the prime-index branch.**  When the small-index element has index
exactly `p` (the largest prime divisor), the T4 trichotomy applies: the cyclic
case closes through the Sylow endgame, the nilpotent case forces the Sylow-3
normal, and the exceptional case is machine-checked through
`psiRatio_lt_of_primeIndexCase3_param`. -/
theorem hlm_q3_prime_index_branch {G : Type u} [Group G] [Fintype G]
    (hnc : ¬ IsCyclic G) (hodd : ¬ 2 ∣ Fintype.card G)
    (hqmin : (Fintype.card G).minFac = 3) (hexact : ¬ 9 ∣ Fintype.card G)
    (hcontra : (85 / 301 : ℚ) < psiRatio G)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hpmax : (Fintype.card G).maxPrimeFac = p)
    (x : G) (hidx : (Subgroup.zpowers x).index = p)
    (C : Sylow 3 G) (hCnn : ¬ (C : Subgroup G).Normal)
    (ih : ∀ {K : Type u} [Group K] [Fintype K], Fintype.card K < Fintype.card G →
      ¬ IsCyclic K → ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = 3 →
      ¬ 9 ∣ Fintype.card K → psiRatio K ≤ 85 / 301) :
    False := by
  classical
  have h3prime : Nat.Prime 3 := Nat.prime_three
  haveI : Fact (Nat.Prime 3) := ⟨h3prime⟩
  -- the T4 trichotomy
  obtain ⟨P, F, hPnorm, hcomp, hFcyc, hcases⟩ := thm31Statement_proved hpmax x hidx
  rcases hcases with hPcyc | hnilp | hcase3
  · -- case (i): P cyclic — the Sylow endgame closes
    haveI := hPnorm
    haveI := hPcyc
    exact hlm_q3_sylow_endgame hp hp5 hpmax hnc hodd hqmin hexact P hcontra C hCnn ih
  · -- case (ii): nilpotent — the Sylow 3-subgroup is normal, contradiction
    haveI := hnilp
    exact hCnn inferInstance
  · -- case (iii): the exceptional configuration — machine-checked ratio bound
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
    exact absurd hplt (not_lt_of_gt hcontra)

/-- The induction kernel of Proposition D at `q = 3`: strong induction on the
cardinality within the exact-division class. -/
theorem hlm_propD_q3_aux : ∀ bound : ℕ,
    ∀ {H : Type u} [Group H] [Fintype H], Fintype.card H ≤ bound →
      ¬ IsCyclic H → ¬ 2 ∣ Fintype.card H →
      (Fintype.card H).minFac = 3 → ¬ 9 ∣ Fintype.card H →
      psiRatio H ≤ 85 / 301 := by
  intro bound
  induction bound using Nat.strong_induction_on with
  | _ bound ihstrong =>
    intro H hGrp hFin hcardle hnc hodd hqmin hexact
    by_contra hnot
    have hcontra : (85 / 301 : ℚ) < psiRatio H := not_le.mp hnot
    -- the induction hypothesis in endgame form
    have ih : ∀ {K : Type u} [Group K] [Fintype K], Fintype.card K < Fintype.card H →
        ¬ IsCyclic K → ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = 3 →
        ¬ 9 ∣ Fintype.card K → psiRatio K ≤ 85 / 301 := by
      intro K hKGrp hKFin hKlt hKnc hKodd hKmin hKexact
      exact ihstrong (Fintype.card K) (by omega) (le_refl _) hKnc hKodd hKmin hKexact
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
    -- D3.1: the order-3 factor is not normal
    have hCnn : ¬ (C : Subgroup H).Normal :=
      hlm_q3_complement_nonnormal hnc hodd hqmin hexact hcontra M hMnorm C hcardC hcomp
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
      -- every prime divisor is 3, so the cardinality is a power of 3
      have hpp : IsPrimePow (Fintype.card H) := by
        apply isPrimePow_of_minFac_eq_maxPrimeFac (by omega)
        rw [hqmin, hpdef]
        exact hp3.symm
      obtain ⟨pp, kk2, hppprime, hkpos, hcard⟩ := hpp
      -- the power is exactly 3^1 by exact division, so card H = 3 and H cyclic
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
      -- exact division forces kk2 = 1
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
    -- D3.2: the small-index element
    obtain ⟨x, hxidx⟩ := hlm_q3_averaging rfl hqmin hpdef hn1 hp5 hcontra
    -- the branch split
    by_cases hpdvd : p ∣ (Subgroup.zpowers x).index
    · -- D3.4: the index is exactly p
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
      exact hlm_q3_prime_index_branch hnc hodd hqmin hexact hcontra hpprime hp5 hpdef
        x hidxeq C hCnn ih
    · -- D3.3: the small-index normal-Sylow branch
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
      exact hlm_q3_sylow_endgame hpprime hp5 hpdef hnc hodd hqmin hexact P hcontra C hCnn ih

/-- **Proposition D at `q = 3`** — the inequality half of Theorem A part (1)
of Herzog–Longobardi–Maj (arXiv:1905.12291): every non-cyclic group `H` of
odd order with `3` exactly dividing `|H|` satisfies `psiRatio H ≤ 85/301`. -/
theorem hlm_propD_q3 {H : Type u} [Group H] [Fintype H]
    (hnc : ¬ IsCyclic H) (hodd : ¬ 2 ∣ Fintype.card H)
    (hqmin : (Fintype.card H).minFac = 3) (hexact : ¬ 9 ∣ Fintype.card H) :
    psiRatio H ≤ 85 / 301 :=
  hlm_propD_q3_aux (Fintype.card H) (le_refl _) hnc hodd hqmin hexact

end PsiQ2
