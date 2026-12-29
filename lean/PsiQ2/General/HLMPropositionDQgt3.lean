import PsiQ2.General.HLMStructuralGlueQ
import PsiQ2.General.HLMVariableArithmetic

/-!
# Proposition D at variable `q > 3` (gt-brief-05, WS4)

The inequality half of Theorem A part (2) of Herzog–Longobardi–Maj
(arXiv:1905.12291) at variable smallest prime `q ≥ 5`: the
strict-contradiction strong induction on the cardinality within the
exact-division class, architecturally parallel to brief-03's
`HLMPropositionD.lean` with `hlmF (nextPrime q)` in the numeral's place.

The step correspondence of the extraction:

* **Dq.1** `hlm_qgt3_complement_nonnormal` — the direct-product exclusion,
  closing through `thm9StatementOdd_proved` and the genuinely variable
  `f`-monotonicity (at `q = 3` this step collapsed onto numerals);
* **Dq.2** `hlm_qgt3_averaging` — T1 averaging with the paper's harmless
  weakening, the strong-Bertrand-fed index chain `[G : ⟨x⟩] < 2p₂`
  through `hlm_p5_add_one_lt` / `hlm_one_lt_hlmF_mul`;
* **Dq.3** `hlm_qgt3_sylow_endgame` — the normal-Sylow branch: descent,
  induction, the complement-normalisation chain and modular deduction
  forcing `p₂ ≡ 1 (mod q)`, parity forcing `p₂ ≥ 2q + 1`, Lemma 2.5 and
  the Proposition-2.2 chain `prop22_chain` closing;
* **Dq.4** `hlm_qgt3_prime_index_branch` — the T4 trichotomy with the
  exceptional case-(iii) closing through the strict `f`-monotonicity
  conversion `q < r ⇒ r ≥ nextPrime q`.
-/

namespace PsiQ2

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

/-- The polynomial step of the Dq.2 index chain in multiplicative form:
`p⁵ + 1 < p·(p⁴+p³−p²+1)` at `2 ≤ p` — equivalently `1 < f(p)·p`, since the
difference is `p⁴ − p³ + p − 1 = (p³+1)(p−1)`. -/
theorem hlm_p5_add_one_lt {p : ℚ} (hp : 2 ≤ p) :
    p ^ 5 + 1 < p * (p ^ 4 + p ^ 3 - p ^ 2 + 1) := by
  have hfact : p * (p ^ 4 + p ^ 3 - p ^ 2 + 1) - (p ^ 5 + 1) =
      (p ^ 3 + 1) * (p - 1) := by ring
  have hpos : (0:ℚ) < (p ^ 3 + 1) * (p - 1) := by
    have h1 : (0:ℚ) < p ^ 3 + 1 := by positivity
    have h2 : (0:ℚ) < p - 1 := by linarith
    exact mul_pos h1 h2
  linarith

/-- `1 < f(p)·p` at `2 ≤ p` — the multiplicative form of the polynomial
step, with `f` the HLM function. -/
theorem hlm_one_lt_hlmF_mul {p : ℚ} (hp : 2 ≤ p) : 1 < hlmF p * p := by
  unfold hlmF
  have hDpos : (0:ℚ) < p ^ 5 + 1 := by positivity
  rw [div_mul_eq_mul_div, lt_div_iff₀ hDpos]
  have hp5 := hlm_p5_add_one_lt hp
  linarith

/-- **Dq.2 — the small-index element at variable `q`.**  Under the strict
comparison `f(p) < psiRatio G` with `q` the smallest prime divisor, `p` the
smallest prime above `q`, and `p₂` the largest prime divisor, T1-averaging
produces an element whose cyclic subgroup has index below `2p₂`.  The chain
is the paper's: the harmless weakening `q/(p₂+1) ≥ (q−1)/p₂`, then
`q − 1 ≥ p/2` off the strong Bertrand bound, then `1 < f(p)·p`. -/
theorem hlm_qgt3_averaging {G : Type*} [Group G] [Fintype G] {n q p₂ : ℕ}
    (hcard : Fintype.card G = n) (hq : q.Prime) (hqmin : n.minFac = q)
    (hq5 : 5 ≤ q)
    (hp2max : n.maxPrimeFac = p₂) (hn1 : 1 < n) (hq2le : q ≤ p₂)
    (hcontra : hlmF ((q.nextPrime : ℕ) : ℚ) < psiRatio G) :
    ∃ x : G, (Subgroup.zpowers x).index < 2 * p₂ := by
  classical
  set p : ℕ := q.nextPrime with hpdef
  have hpprime : p.Prime := Nat.nextPrime_prime q
  have hp2pos : 0 < p₂ := by
    have hp2prime : n.maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt hn1
    omega
  have hnpos : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn0 : n ≠ 0 := by omega
  have hpsiCpos : (0 : ℚ) < psiC n := by exact_mod_cast psiC_pos hn0
  -- unpack the strict comparison
  have hcontra' : hlmF ((p : ℕ) : ℚ) * psiC n < psi G := by
    have hratio : psiRatio G = (psi G : ℚ) / psiC n := by
      dsimp [psiRatio]
      rw [hcard]
    rw [hratio] at hcontra
    exact (lt_div_iff₀ hpsiCpos).mp hcontra
  -- T1 input at smallest prime q, largest prime p₂
  have hT1 : (q : ℚ) * (n : ℚ) ^ 2 / (p₂ + 1) ≤ psiC n := by
    have h := psiC_lower hn1
    rw [hqmin, hp2max] at h
    exact h
  -- the harmless weakening: (q−1)/p₂ ≤ q/(p₂+1)
  have hp2posQ : (0:ℚ) < p₂ := by exact_mod_cast hp2pos
  have hqposQ : (0:ℚ) < q := by exact_mod_cast hq.pos
  have hq2leQ : (q:ℚ) ≤ p₂ := by exact_mod_cast hq2le
  have hweaken : (q - 1 : ℚ) / p₂ ≤ q / (p₂ + 1) := by
    rw [div_le_div_iff₀ hp2posQ (by positivity)]
    nlinarith
  -- assemble: psi G > f(p)·(q−1)/p₂·n²
  have hfppos : (0:ℚ) < hlmF (p : ℚ) := by
    unfold hlmF
    have hppQ : (2:ℚ) ≤ p := by exact_mod_cast hpprime.two_le
    have hnumpos : (0:ℚ) < (p:ℚ) ^ 4 + (p:ℚ) ^ 3 - (p:ℚ) ^ 2 + 1 := by
      nlinarith [sq_nonneg ((p:ℚ) ^ 2), sq_nonneg ((p:ℚ) - 1)]
    have hdenpos : (0:ℚ) < (p:ℚ) ^ 5 + 1 := by positivity
    exact div_pos hnumpos hdenpos
  have hq1pos : (0:ℚ) < q - 1 := by
    have : (5:ℚ) ≤ q := by exact_mod_cast hq5
    linarith
  have hT1w : hlmF (p : ℚ) * ((q - 1 : ℚ) / p₂) * (n : ℚ) ^ 2 < psi G := by
    have h1 : hlmF (p : ℚ) * ((q - 1 : ℚ) / p₂) * (n : ℚ) ^ 2 ≤
        hlmF (p : ℚ) * ((q : ℚ) / (p₂ + 1)) * (n : ℚ) ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_left hweaken hfppos.le
    have h2 : hlmF (p : ℚ) * ((q : ℚ) / (p₂ + 1)) * (n : ℚ) ^ 2 =
        hlmF (p : ℚ) * ((q : ℚ) * (n : ℚ) ^ 2 / (p₂ + 1)) := by ring
    have h3 : hlmF (p : ℚ) * ((q : ℚ) * (n : ℚ) ^ 2 / (p₂ + 1)) ≤
        hlmF (p : ℚ) * psiC n :=
      mul_le_mul_of_nonneg_left hT1 hfppos.le
    calc hlmF (p : ℚ) * ((q - 1 : ℚ) / p₂) * (n : ℚ) ^ 2
        ≤ hlmF (p : ℚ) * ((q : ℚ) / (p₂ + 1)) * (n : ℚ) ^ 2 := h1
      _ = hlmF (p : ℚ) * ((q : ℚ) * (n : ℚ) ^ 2 / (p₂ + 1)) := h2
      _ ≤ hlmF (p : ℚ) * psiC n := h3
      _ < psi G := hcontra'
  -- the averaging constant
  set C : ℚ := hlmF (p : ℚ) * (q - 1) / p₂ with hC
  have hCeq : hlmF (p : ℚ) * ((q - 1 : ℚ) / p₂) * (n : ℚ) ^ 2 = C * (n : ℚ) ^ 2 := by
    rw [hC]
    ring
  rw [hCeq] at hT1w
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
    exact hT1w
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
  -- index < 1/C
  have hone : ((Subgroup.zpowers x).index : ℚ) < 1 / C := by
    rw [← mul_lt_mul_iff_of_pos_left hCpos, mul_div_cancel₀ 1 (ne_of_gt hCpos)]
    exact hindexlt
  -- 1/C = p₂/(f(p)(q−1)) and the Bertrand-fed comparison
  have hCp2 : (1 : ℚ) / C = p₂ / (hlmF (p : ℚ) * (q - 1)) := by
    rw [hC]
    field_simp
  rw [hCp2] at hone
  -- the key comparison: p₂/(f(p)(q−1)) < 2p₂ — through q−1 ≥ p/2 and 1 < f(p)·p
  have hbert : (p:ℚ) ≤ 2 * q - 2 := by
    have hb := Nat.nextPrime_add_two_le q (by omega : 3 < q)
    have : (p:ℕ) + 2 ≤ 2 * q := hb
    have hcast : ((p:ℕ):ℚ) + 2 ≤ 2 * (q:ℚ) := by exact_mod_cast this
    linarith
  have hq1ge : (p:ℚ) / 2 ≤ q - 1 := by linarith
  have hfpgt : (1:ℚ) < hlmF (p : ℚ) * p :=
    hlm_one_lt_hlmF_mul (by exact_mod_cast hpprime.two_le)
  have hpposQ : (0:ℚ) < p := by exact_mod_cast hpprime.pos
  have hfpp : (0:ℚ) < hlmF (p : ℚ) * (q - 1) := by positivity
  have hkey : (p₂:ℚ) / (hlmF (p : ℚ) * (q - 1)) < 2 * p₂ := by
    rw [div_lt_iff₀ hfpp]
    -- p₂ < 2p₂·f(p)(q−1) ⟺ 1 < 2f(p)(q−1) since p₂ > 0
    have hsuff : (1:ℚ) < 2 * (hlmF (p : ℚ) * (q - 1)) := by
      have step1 : hlmF (p : ℚ) * p ≤ hlmF (p : ℚ) * (2 * (q - 1)) := by
        have : (p:ℚ) ≤ 2 * (q - 1) := by linarith
        exact mul_le_mul_of_nonneg_left this hfppos.le
      have step2 : hlmF (p : ℚ) * (2 * (q - 1)) = 2 * (hlmF (p : ℚ) * (q - 1)) := by ring
      linarith
    have hp2pos' : (0:ℚ) < (p₂:ℚ) := hp2posQ
    nlinarith
  exact_mod_cast lt_trans hone hkey

/-- **Dq.1 — the direct-product exclusion at variable `q`.**  In the Burnside
decomposition `G = M ⋊ C` at exact division by `q`, if the order-`q` factor
`C` were normal, the coprime-action commutator argument would make the
semidirect product direct; then `M` is non-cyclic of odd order, its smallest
prime `q₂` satisfies `q₂ ≥ p` (the smallest prime above `q`, since `q` does
not divide `|M|` at all), and Theorem 9 with the `f`-monotonicity forces the
ratio below `f(p)` — contradiction.  At `q = 3` this step collapsed onto
numerals; here the monotonicity is genuinely variable and load-bearing. -/
theorem hlm_qgt3_complement_nonnormal {G : Type u} [Group G] [Fintype G]
    (hnc : ¬ IsCyclic G) (hodd : ¬ 2 ∣ Fintype.card G)
    {q : ℕ} (hq : q.Prime) (hqmin : (Fintype.card G).minFac = q)
    (hexact : ¬ q ^ 2 ∣ Fintype.card G)
    (hcontra : hlmF ((q.nextPrime : ℕ) : ℚ) < psiRatio G)
    (M : Subgroup G) (hMnorm : M.Normal) (C : Sylow q G)
    (hcardC : Nat.card (C : Subgroup G) = q)
    (hcomp : Subgroup.IsComplement' M (C : Subgroup G)) :
    ¬ (C : Subgroup G).Normal := by
  classical
  haveI := hMnorm
  haveI : Fact q.Prime := ⟨hq⟩
  intro hCnorm
  -- cardinality decomposition: card G = card M * q, so q does not divide card M
  have hcardMq : ¬ q ∣ Nat.card M := by
    intro hqM
    have hidx : Nat.card (C : Subgroup G) = M.index := hcomp.card_right
    have hmul : Nat.card M * q = Nat.card G := by
      have h := M.card_mul_index
      rw [← hidx, hcardC] at h
      exact h
    have hq2dvd : q ^ 2 ∣ Nat.card G := by
      rw [← hmul]
      obtain ⟨k, hk⟩ := hqM
      exact ⟨k, by rw [hk]; ring⟩
    rw [Nat.card_eq_fintype_card] at hq2dvd
    exact hexact hq2dvd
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
  have hcop : (Nat.card M).Coprime (Nat.card ↥(C : Subgroup G)) := by
    rw [hcardC]
    rw [Nat.coprime_comm]
    exact (hq.coprime_iff_not_dvd).mpr hcardMq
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
  -- the smallest prime divisor of M is at least the next prime above q
  set q₂ := (Fintype.card ↥M).minFac with hq2def
  have hq2prime : q₂.Prime := Nat.minFac_prime hMne1
  have hq2ge : q.nextPrime ≤ q₂ := by
    have hdvd := Nat.minFac_dvd (Fintype.card ↥M)
    have hdvdG : q₂ ∣ Fintype.card G := by
      have hdvdM : Fintype.card ↥M ∣ Fintype.card G := by
        have h := Subgroup.card_subgroup_dvd_card M
        repeat rw [Nat.card_eq_fintype_card] at h
        exact h
      exact hdvd.trans hdvdM
    have hge : q ≤ q₂ := by
      have := Nat.minFac_le_of_dvd hq2prime.two_le hdvdG
      rw [hqmin] at this
      exact this
    have hne : q₂ ≠ q := by
      intro heq
      rw [← hq2def, heq] at hdvd
      rw [← Nat.card_eq_fintype_card] at hdvd
      exact hcardMq hdvd
    have hgt : q < q₂ := lt_of_le_of_ne hge (Ne.symm hne)
    exact Nat.nextPrime_le_of_prime_lt hq2prime hgt
  -- the chain closes through the f-monotonicity
  have hq2ge2 : 2 ≤ q.nextPrime := (Nat.nextPrime_prime q).two_le
  have hmono : hlmF ((q₂ : ℕ) : ℚ) ≤ hlmF ((q.nextPrime : ℕ) : ℚ) :=
    hlmF_le_of_le hq2ge2 hq2ge
  have hchain : psiRatio ↥M ≤ hlmF ((q.nextPrime : ℕ) : ℚ) := hMbound.trans hmono
  rw [← hratioG] at hchain
  exact (not_le_of_gt hcontra) hchain

/-- The quotient-cyclic extraction at variable `q`: the cyclic complement
through descent, induction, and Schur–Zassenhaus. -/
theorem hlm_qgt3_quotient_cyclic {H : Type u} [Group H] [Fintype H] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hodd : ¬ 2 ∣ Fintype.card H)
    (hqmin : (Fintype.card H).minFac = q) (hexact : ¬ q ^ 2 ∣ Fintype.card H)
    (P : Sylow p H) [P.Normal] [IsCyclic P]
    (hpG : p ∣ Nat.card H)
    (hcontra : hlmF ((q.nextPrime : ℕ) : ℚ) * (psiC (Fintype.card H) : ℚ) < psi H)
    (ih : ∀ {K : Type u} [Group K] [Fintype K], Fintype.card K < Fintype.card H →
      ¬ IsCyclic K → ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = q →
      ¬ q ^ 2 ∣ Fintype.card K → psiRatio K ≤ hlmF ((q.nextPrime : ℕ) : ℚ)) :
    ∃ F : Subgroup H, IsCyclic F ∧ Subgroup.IsComplement' (P : Subgroup H) F := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  set Q := H ⧸ (P : Subgroup H) with hQ
  -- descent of the strict comparison
  have hdescent : hlmF ((q.nextPrime : ℕ) : ℚ) * (psiC (Fintype.card Q) : ℚ) < psi Q :=
    hlm_quotient_inherits_const hp hpG P hcontra
  -- the quotient is cyclic: shape inheritance plus induction
  have hQcyc : IsCyclic Q := by
    by_contra hnotcyc
    obtain ⟨hoddQ, hqminQ, hexactQ, hqdvdQ⟩ :=
      hlm_quotient_shape_q hp hq hpq P hodd hqmin hexact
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
    have hle : (psi Q : ℚ) ≤ hlmF ((q.nextPrime : ℕ) : ℚ) * psiC (Fintype.card Q) := by
      have hratio : psiRatio Q = (psi Q : ℚ) / psiC (Fintype.card Q) := rfl
      rw [hratio] at hIH
      exact (div_le_iff₀ hpsiCQpos).mp hIH
    exact absurd hle (not_le_of_gt hdescent)
  -- Schur–Zassenhaus
  obtain ⟨F, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime (P.card_coprime_index)
  let e : Q ≃* F := hcomp.symm.QuotientMulEquiv
  have hFcyc : IsCyclic F := (MulEquiv.isCyclic e).mp hQcyc
  exact ⟨F, hFcyc, hcomp⟩

/-- **The variable-`q` Sylow endgame** — the reusable contradiction machine
of Proposition D at `q > 3`: given a normal cyclic Sylow `p`-subgroup at the
largest prime and the non-normal Sylow-`q` witness, the descent closes
through the quotient-cyclic extraction, the complement-normalisation chain,
the modular deduction `q ∣ p − 1` forcing `p ≥ 2q + 1`, Lemma 2.5, and the
Proposition-2.2 chain `g_q(p₂) < f(p)`. -/
theorem hlm_qgt3_sylow_endgame {H : Type u} [Group H] [Fintype H] {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hq5 : 5 ≤ q) (hpq : p ≠ q) (hqodd : q % 2 = 1)
    (hpmax : (Fintype.card H).maxPrimeFac = p)
    (hnc : ¬ IsCyclic H) (hodd : ¬ 2 ∣ Fintype.card H)
    (hqmin : (Fintype.card H).minFac = q) (hexact : ¬ q ^ 2 ∣ Fintype.card H)
    (P : Sylow p H) [P.Normal] [IsCyclic P]
    (hcontra : hlmF ((q.nextPrime : ℕ) : ℚ) < psiRatio H)
    (C : Sylow q H) (hCnn : ¬ (C : Subgroup H).Normal)
    (ih : ∀ {K : Type u} [Group K] [Fintype K], Fintype.card K < Fintype.card H →
      ¬ IsCyclic K → ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = q →
      ¬ q ^ 2 ∣ Fintype.card K → psiRatio K ≤ hlmF ((q.nextPrime : ℕ) : ℚ)) :
    False := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : Fact q.Prime := ⟨hq⟩
  have hn1 : 1 < Fintype.card H := by
    have hqdvd : q ∣ Fintype.card H := by
      have hmf := Nat.minFac_dvd (Fintype.card H)
      rw [hqmin] at hmf
      exact hmf
    have hqle : q ≤ Fintype.card H := Nat.le_of_dvd Fintype.card_pos hqdvd
    have hq2 := hq.two_le
    omega
  -- p divides the cardinality
  have hpGF : p ∣ Fintype.card H := by
    have hpd : (Fintype.card H).maxPrimeFac ∣ Fintype.card H := Nat.maxPrimeFac_dvd
    rw [hpmax] at hpd
    exact hpd
  have hpG : p ∣ Nat.card H := by
    rwa [Nat.card_eq_fintype_card]
  -- the scaled strict comparison
  have hcontra' : hlmF ((q.nextPrime : ℕ) : ℚ) * (psiC (Fintype.card H) : ℚ) < psi H := by
    have hpsiCpos : (0 : ℚ) < psiC (Fintype.card H) := by
      exact_mod_cast psiC_pos Fintype.card_ne_zero
    have hratio : psiRatio H = (psi H : ℚ) / psiC (Fintype.card H) := rfl
    rw [hratio] at hcontra
    exact (lt_div_iff₀ hpsiCpos).mp hcontra
  -- the cyclic complement
  obtain ⟨F, hFcyc, hcomp⟩ :=
    hlm_qgt3_quotient_cyclic hp hq hpq hodd hqmin hexact P hpG hcontra' ih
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
  -- q divides card F (through the quotient)
  have hFq : q ∣ Fintype.card F := by
    obtain ⟨hoddQ, hqminQ, hexactQ, hqdvdQ⟩ :=
      hlm_quotient_shape_q hp hq hpq P hodd hqmin hexact
    have hcardFQ : Nat.card F = Nat.card (H ⧸ (P : Subgroup H)) := by
      have h1 : Nat.card F = (P : Subgroup H).index := hcomp.card_right
      rw [h1, Subgroup.index_eq_card]
    have hqdvdQnat : q ∣ Nat.card (H ⧸ (P : Subgroup H)) := by
      rwa [Nat.card_eq_fintype_card]
    have hqdvdFnat : q ∣ Nat.card F := by
      rw [hcardFQ]
      exact hqdvdQnat
    rwa [Nat.card_eq_fintype_card] at hqdvdFnat
  -- the chain: no q-torsion in the centralizer
  have hqdvdG : q ∣ Fintype.card H := by
    have hmf := Nat.minFac_dvd (Fintype.card H)
    rw [hqmin] at hmf
    exact hmf
  have hcent : ¬ q ∣ Fintype.card (centralizerIn (P : Subgroup H) F) :=
    sylow_genPrime_nonnormal_forces_coprime_action hcomp hq hqdvdG hexact C hCnn
  -- the modular deduction
  have hqpred : q ∣ p - 1 :=
    hlm_modular_deduction_q hp hq hpq hapos hcardP hFq hcent
  -- p ≥ 2q + 1: p ≡ 1 (mod q) with p − 1 even and q odd makes (p−1)/q even
  have hp2q1 : 2 * q + 1 ≤ p := by
    obtain ⟨k, hk⟩ := hqpred
    -- p − 1 = qk; p odd prime, q odd → qk even → k even; k ≠ 0 since p > 1
    have hpodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h2 | hodd'
      · exfalso
        rw [h2] at hpmax
        have hp2dvd : 2 ∣ Fintype.card H := by
          have hpd : (Fintype.card H).maxPrimeFac ∣ Fintype.card H := Nat.maxPrimeFac_dvd
          rw [hpmax] at hpd
          exact hpd
        exact hodd hp2dvd
      · exact hodd'
    have hkeven : 2 ∣ k := by
      by_contra h2
      have hkodd : k % 2 = 1 := by omega
      have hqkodd : (q * k) % 2 = 1 := by
        rw [Nat.mul_mod, hqodd, hkodd]
      omega
    have hp2 := hp.one_lt
    have hkpos : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · exfalso
        rw [h0, mul_zero] at hk
        omega
      · exact hpos
    have hk2 : 2 ≤ k := by
      rcases hkeven with ⟨j, hj⟩
      omega
    have hqk : q * 2 ≤ q * k := Nat.mul_le_mul_left q hk2
    omega
  -- Lemma 2.5
  have hqminF : ∀ r : ℕ, r.Prime → r ∣ Fintype.card F → q ≤ r := by
    intro r hr hrdvd
    have hrH : r ∣ Fintype.card H := by
      have hdvd : Nat.card F ∣ Nat.card H := Subgroup.card_subgroup_dvd_card _
      repeat rw [Nat.card_eq_fintype_card] at hdvd
      exact hrdvd.trans hdvd
    have hge : (Fintype.card H).minFac ≤ r := Nat.minFac_le_of_dvd hr.two_le hrH
    rw [hqmin] at hge
    exact hge
  have hle25 : psiRatio H ≤ hlmGQ q p :=
    (hlm_lemma25 hp (by omega : 3 ≤ q) (P : Subgroup H) F hapos hcardP hcomp hcop hqminF hnc).1
  -- the Proposition-2.2 chain closes
  have hchain : hlmGQ q p < hlmF ((q.nextPrime : ℕ) : ℚ) :=
    prop22_chain hq5 hqodd hp2q1
  exact absurd (hle25.trans hchain.le) (not_le_of_gt hcontra)

/-- **Dq.4 — the prime-index branch at variable `q`.**  When the small-index
element has index exactly `p` (the largest prime divisor), the T4 trichotomy
applies: the cyclic case feeds the Sylow endgame, nilpotence contradicts the
non-normal Sylow `q`-subgroup, and the exceptional case-(iii) configuration
closes through the machine-checked ratio bound — the strict monotonicity of
`f` converts `q < r` into `r ≥ nextPrime q` and `f(r) ≤ f(p)`. -/
theorem hlm_qgt3_prime_index_branch {G : Type u} [Group G] [Fintype G]
    (hnc : ¬ IsCyclic G) (hodd : ¬ 2 ∣ Fintype.card G)
    {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) (hqodd : q % 2 = 1)
    (hqmin : (Fintype.card G).minFac = q) (hexact : ¬ q ^ 2 ∣ Fintype.card G)
    (hcontra : hlmF ((q.nextPrime : ℕ) : ℚ) < psiRatio G)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hpmax : (Fintype.card G).maxPrimeFac = p)
    (hpq : q < p)
    (x : G) (hidx : (Subgroup.zpowers x).index = p)
    (C : Sylow q G) (hCnn : ¬ (C : Subgroup G).Normal)
    (ih : ∀ {K : Type u} [Group K] [Fintype K], Fintype.card K < Fintype.card G →
      ¬ IsCyclic K → ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = q →
      ¬ q ^ 2 ∣ Fintype.card K → psiRatio K ≤ hlmF ((q.nextPrime : ℕ) : ℚ)) :
    False := by
  classical
  haveI : Fact q.Prime := ⟨hq⟩
  -- the T4 trichotomy
  obtain ⟨P, F, hPnorm, hcomp, hFcyc, hcases⟩ := thm31Statement_proved hpmax x hidx
  rcases hcases with hPcyc | hnilp | hcase3
  · -- case (i): P cyclic — the Sylow endgame closes
    haveI := hPnorm
    haveI := hPcyc
    have hpne : p ≠ q := by omega
    exact hlm_qgt3_sylow_endgame hp hq hq5 hpne hqodd hpmax hnc hodd hqmin hexact P
      hcontra C hCnn ih
  · -- case (ii): nilpotent — the Sylow q-subgroup is normal, contradiction
    haveI := hnilp
    exact hCnn inferInstance
  · -- case (iii): the exceptional configuration — machine-checked ratio bound
    have Hcase3 : ∀ r : ℕ, r.Prime → q < r →
        hlmF (r : ℚ) ≤ hlmF ((q.nextPrime : ℕ) : ℚ) := by
      intro r hr hqr
      have hrge : q.nextPrime ≤ r := Nat.nextPrime_le_of_prime_lt hr hqr
      exact hlmF_le_of_le (Nat.nextPrime_prime q).two_le hrge
    have hplt : psiRatio G < hlmF ((q.nextPrime : ℕ) : ℚ) :=
      psiRatio_lt_of_primeIndexCase3_param Hcase3 hp hpq hp5 P F hcase3
    exact absurd hplt (not_lt_of_gt hcontra)

/-- The induction kernel of Proposition D at variable `q > 3`: strong
induction on the cardinality within the exact-division class, architecturally
parallel to `hlm_propD_q3_aux` with `f(nextPrime q)` in the constant's
place. -/
theorem hlm_propD_qgt3_aux {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q) :
    ∀ bound : ℕ,
    ∀ {H : Type u} [Group H] [Fintype H], Fintype.card H ≤ bound →
      ¬ IsCyclic H → ¬ 2 ∣ Fintype.card H →
      (Fintype.card H).minFac = q → ¬ q ^ 2 ∣ Fintype.card H →
      psiRatio H ≤ hlmF ((q.nextPrime : ℕ) : ℚ) := by
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  intro bound
  induction bound using Nat.strong_induction_on with
  | _ bound ihstrong =>
    intro H hGrp hFin hcardle hnc hodd hqmin hexact
    by_contra hnot
    have hcontra : hlmF ((q.nextPrime : ℕ) : ℚ) < psiRatio H := not_le.mp hnot
    -- the induction hypothesis in endgame form
    have ih : ∀ {K : Type u} [Group K] [Fintype K], Fintype.card K < Fintype.card H →
        ¬ IsCyclic K → ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = q →
        ¬ q ^ 2 ∣ Fintype.card K → psiRatio K ≤ hlmF ((q.nextPrime : ℕ) : ℚ) := by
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
    haveI : Fact q.Prime := ⟨hq⟩
    -- the opening Burnside decomposition
    have hqminN : (Nat.card H).minFac = q := by
      rw [Nat.card_eq_fintype_card]
      exact hqmin
    have hexactN : ¬ q ^ 2 ∣ Nat.card H := by
      rw [Nat.card_eq_fintype_card]
      exact hexact
    obtain ⟨M, hMnorm, C, hcardC, hcomp⟩ :=
      burnside_smallest_prime_exact hq hqminN hexactN
    -- Dq.1: the order-q factor is not normal
    have hCnn : ¬ (C : Subgroup H).Normal :=
      hlm_qgt3_complement_nonnormal hnc hodd hq hqmin hexact hcontra M hMnorm C hcardC hcomp
    -- the largest prime divisor exceeds q
    set p : ℕ := (Fintype.card H).maxPrimeFac with ← hpdef
    have hpprime : p.Prime := Nat.prime_maxPrimeFac_of_one_lt hn1
    have hpq : q < p := by
      have hpdvd : p ∣ Fintype.card H := by
        have h : (Fintype.card H).maxPrimeFac ∣ Fintype.card H := Nat.maxPrimeFac_dvd
        rwa [hpdef] at h
      have hge : q ≤ p := by
        have := Nat.minFac_le_of_dvd hpprime.two_le hpdvd
        rwa [hqmin] at this
      rcases eq_or_lt_of_le hge with heq | hlt
      · -- if the largest prime equals q the cardinality is a power of q,
        -- exact division forces card H = q and H cyclic
        exfalso
        have hpp : IsPrimePow (Fintype.card H) := by
          apply isPrimePow_of_minFac_eq_maxPrimeFac (by omega)
          rw [hqmin, hpdef]
          exact heq
        obtain ⟨pp, kk2, hppprime, hkpos, hcard⟩ := hpp
        have hppq : pp = q := by
          have hppdvd : pp ∣ Fintype.card H := by
            rw [← hcard]
            exact dvd_pow_self pp (by omega)
          have hpprime' := hppprime.nat_prime
          have hge' : (Fintype.card H).minFac ≤ pp :=
            Nat.minFac_le_of_dvd hpprime'.two_le hppdvd
          rw [hqmin] at hge'
          have hle' : pp ≤ (Fintype.card H).maxPrimeFac :=
            Nat.le_maxPrimeFac (by omega) hpprime' hppdvd
          have hmaxq : (Fintype.card H).maxPrimeFac = q := hpdef.trans heq.symm
          rw [hmaxq] at hle'
          omega
        rw [hppq] at hcard
        have hk1 : kk2 = 1 := by
          by_contra hkne
          have hk2 : 2 ≤ kk2 := by omega
          have hq2dvd : q ^ 2 ∣ Fintype.card H := by
            rw [← hcard]
            have hrewrite : q ^ kk2 = q ^ 2 * q ^ (kk2 - 2) := by
              rw [← pow_add]
              congr 1
              omega
            rw [hrewrite]
            exact dvd_mul_right _ _
          exact hexact hq2dvd
        rw [hk1, pow_one] at hcard
        have hcardHq : Nat.card H = q := by
          rw [Nat.card_eq_fintype_card]
          exact hcard.symm
        exact hnc (isCyclic_of_prime_card hcardHq)
      · exact hlt
    have hp5 : 5 ≤ p := by omega
    have hpne : p ≠ q := by omega
    -- Dq.2: the small-index element
    have hq2le : q ≤ p := hpq.le
    obtain ⟨x, hxidx⟩ :=
      hlm_qgt3_averaging rfl hq hqmin hq5 hpdef hn1 hq2le hcontra
    -- the branch split
    by_cases hpdvd : p ∣ (Subgroup.zpowers x).index
    · -- Dq.4: the index is exactly p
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
      exact hlm_qgt3_prime_index_branch hnc hodd hq hq5 hqodd hqmin hexact hcontra
        hpprime hp5 hpdef hpq x hidxeq C hCnn ih
    · -- Dq.3: the small-index normal-Sylow branch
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
      exact hlm_qgt3_sylow_endgame hpprime hq hq5 hpne hqodd hpdef hnc hodd hqmin
        hexact P hcontra C hCnn ih

/-- **Proposition D at `q > 3`** — the inequality half of Theorem A part (2)
of Herzog–Longobardi–Maj (arXiv:1905.12291) at variable smallest prime
`q ≥ 5`: every non-cyclic group `H` of odd order with `q` exactly dividing
`|H|` satisfies `psiRatio H ≤ f(p)`, where `p` is the smallest prime above
`q`.  The `q = 3` companion is `hlm_propD_q3` with its numeral `85/301`. -/
theorem hlm_propD_qgt3 {q : ℕ} (hq : q.Prime) (hq5 : 5 ≤ q)
    {H : Type u} [Group H] [Fintype H]
    (hnc : ¬ IsCyclic H) (hodd : ¬ 2 ∣ Fintype.card H)
    (hqmin : (Fintype.card H).minFac = q) (hexact : ¬ q ^ 2 ∣ Fintype.card H) :
    psiRatio H ≤ hlmF ((q.nextPrime : ℕ) : ℚ) :=
  hlm_propD_qgt3_aux hq hq5 (Fintype.card H) (le_refl _) hnc hodd hqmin hexact

end PsiQ2
