import PsiQ2.General.HLMOddDescent
import PsiQ2.General.HLMTheoremAArithmetic

/-!
# Lemma 2.5 of Herzog–Longobardi–Maj — the quantitative semidirect bound

The machine-checked Lemma 2.5 of [5] §2: for `G = P ⋊ F` non-cyclic with `P`
a cyclic `p`-subgroup and `F` a cyclic coprime complement whose prime divisors
are bounded below by `q`, the ratio `psiRatio G` is at most `g_q(p)`, with
attainment of the endpoint forcing `|P| = p`.  This is the quantitative engine
of both Proposition D and Proposition E at `q = 3`.
-/

open Finset

namespace PsiQ2

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

/-- The `orderOf` sum over the centralizing subgroup of the cyclic complement,
as a sum over the ambient complement type, is the subgroup's own `psi`. -/
theorem hlm_sum_centralizing_eq_psi {G : Type*} [Group G] [Fintype G]
    {P F : Subgroup G} :
    ∑ f ∈ (Finset.univ : Finset F).filter (· ∈ centralizerIn P F), orderOf (f : F) =
      psi (centralizerIn P F) := by
  classical
  have hiff : ∀ f : F, f ∈ (Finset.univ : Finset F).filter (· ∈ centralizerIn P F) ↔
      f ∈ centralizerIn P F := by
    intro f
    simp
  rw [Finset.sum_subtype _ hiff]
  dsimp [psi]
  apply Finset.sum_congr rfl
  intro g _
  exact Subgroup.orderOf_coe g

/-- The non-centralizing `orderOf` sum plus the centralizing `psi` is the full
`psi` of the complement: the centralizing subgroup partitions the cyclic
complement. -/
theorem hlm_sum_noncentralizing_add {G : Type*} [Group G] [Fintype G]
    {P F : Subgroup G} :
    ∑ f ∈ (Finset.univ : Finset F).filter (fun f => ¬ f ∈ centralizerIn P F), orderOf (f : F) +
      psi (centralizerIn P F) = psi F := by
  classical
  have hsplit : (Finset.univ : Finset F) =
      (Finset.univ : Finset F).filter (fun f => ¬ f ∈ centralizerIn P F) ∪
        (Finset.univ : Finset F).filter (· ∈ centralizerIn P F) := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, iff_true]
    exact ⟨fun _ => Or.symm (Classical.em _), fun _ => trivial⟩
  have hdisj : Disjoint ((Finset.univ : Finset F).filter (fun f => ¬ f ∈ centralizerIn P F))
      ((Finset.univ : Finset F).filter (· ∈ centralizerIn P F)) := by
    rw [Finset.disjoint_filter]
    intro x _ h1 h2
    exact h1 h2
  have hsum := Finset.sum_union hdisj (f := fun f => orderOf (f : F))
  rw [← hsplit] at hsum
  have hparts : ∑ f ∈ (Finset.univ : Finset F), orderOf (f : F) =
      (∑ f ∈ (Finset.univ : Finset F).filter (fun f => ¬ f ∈ centralizerIn P F), orderOf (f : F)) +
        ∑ f ∈ (Finset.univ : Finset F).filter (· ∈ centralizerIn P F), orderOf (f : F) := hsum
  rw [hlm_sum_centralizing_eq_psi (P := P) (F := F)] at hparts
  have hpsiF : psi F = ∑ f ∈ (Finset.univ : Finset F), orderOf (f : F) := rfl
  rw [← hpsiF] at hparts
  omega

/-- The exact semidirect identity in the form [5] Lemma 2.5 consumes it:
`ψ(G) = ψ(P)ψ(Z) + |P|(ψ(F) − ψ(Z))` as a rational equality. -/
theorem hlm_lemma25_exact {G : Type*} [Group G] [Fintype G]
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hcardP : Nat.card P = p ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F)) :
    (psi G : ℚ) = (psi P : ℚ) * psi (centralizerIn P F) +
      Fintype.card P * ((psi F : ℚ) - psi (centralizerIn P F)) := by
  have hid := psi_eq_of_prime_power_complement hp ha hcardP hcomp hcop
  have hsum := hlm_sum_noncentralizing_add (P := P) (F := F)
  have hcast : ((∑ f ∈ (Finset.univ : Finset F).filter (fun f => ¬ f ∈ centralizerIn P F),
      orderOf (f : F)) : ℚ) + (psi (centralizerIn P F) : ℚ) = (psi F : ℚ) := by
    exact_mod_cast hsum
  have hS : ((∑ f ∈ (Finset.univ : Finset F).filter (fun f => ¬ f ∈ centralizerIn P F),
      orderOf (f : F)) : ℚ) = (psi F : ℚ) - psi (centralizerIn P F) := by
    linarith [hcast]
  rw [hid]
  push_cast
  rw [hS]

/-- Recognition of the direct product in the fully centralizing case, at the
subgroup level (no Sylow wrapper). -/
theorem hlm_isCyclic_of_centralizing_complement_subgroup {H : Type u} [Group H] [Fintype H]
    {P F : Subgroup H} [IsCyclic P] [IsCyclic F]
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hcent : ∀ f : F, f ∈ centralizerIn P F) :
    IsCyclic H := by
  classical
  let eprod : (↥P × ↥F) ≃* H :=
    mulEquivProdOfCentralisingComplement (G := H) hcomp hcent
  have hcycprod : IsCyclic (↥P × ↥F) := by
    rw [Group.isCyclic_prod_iff]
    exact ⟨‹_›, ‹_›, hcop⟩
  exact (MulEquiv.isCyclic eprod).mp hcycprod

/-- **[5] Lemma 2.5**, the quantitative semidirect bound with equality
propagation: for `G = P ⋊ F` non-cyclic with `P` a nontrivial cyclic
`p`-subgroup of order `p^a`, `F` a cyclic coprime complement, and `q` a lower
bound (`≥ 3`) on the prime divisors of `|F|`,

`psiRatio G ≤ g_q(p)`,

and attaining the endpoint forces `a = 1`, i.e. `|P| = p`.  The proof is the
exact centralizer decomposition of [5] §2.4, the ratio monotonicity
`λ(p) ≤ λ(p^a)`, and the cyclic divisor drop. -/
theorem hlm_lemma25 {G : Type u} [Group G] [Fintype G]
    {p q : ℕ} (hp : p.Prime) (hq3 : 3 ≤ q)
    (P F : Subgroup G) [P.Normal] [IsCyclic P] [IsCyclic F]
    {a : ℕ} (ha : 0 < a) (hcardP : Nat.card P = p ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hqmin : ∀ r : ℕ, r.Prime → r ∣ Fintype.card F → q ≤ r)
    (hnc : ¬ IsCyclic G) :
    psiRatio G ≤ hlmGQ q p ∧
      (psiRatio G = hlmGQ q p → Fintype.card P = p) := by
  classical
  set Z : Subgroup F := centralizerIn P F with hZ
  -- cardinality conversions
  have hcardPFT : Fintype.card P = p ^ a := by
    rw [← Nat.card_eq_fintype_card]
    exact hcardP
  have hcardPpos : 0 < Fintype.card P := Fintype.card_pos
  have hcardFpos : 0 < Fintype.card F := Fintype.card_pos
  -- the ambient cardinality is the product
  have hcardG : Fintype.card G = Fintype.card P * Fintype.card F := by
    have h2 : Fintype.card P * P.index = Fintype.card G := by
      have h := Subgroup.card_mul_index P
      repeat rw [Nat.card_eq_fintype_card] at h
      exact h
    have h1 : Fintype.card F = P.index := by
      have h := hcomp.card_right
      rw [Nat.card_eq_fintype_card] at h
      exact h
    rw [← h2, h1]
  -- coprimality in Fintype form
  have hcopFT : (Fintype.card P).Coprime (Fintype.card F) := by
    simpa [Nat.card_eq_fintype_card] using hcop
  -- psi of cyclics is psiC of the cardinality
  have hpsiP : psi P = psiC (Fintype.card P) := psi_of_cyclic P
  have hpsiF : psi F = psiC (Fintype.card F) := psi_of_cyclic F
  have : IsCyclic Z := inferInstance
  have hpsiZ : psi Z = psiC (Fintype.card Z) := psi_of_cyclic Z
  have hcardZpos : 0 < Fintype.card Z := Fintype.card_pos
  -- Z is proper, else G cyclic
  have hZproper : Z ≠ ⊤ := by
    intro htop
    apply hnc
    apply hlm_isCyclic_of_centralizing_complement_subgroup hcomp hcop
    intro f
    have hfmem : f ∈ (⊤ : Subgroup F) := Subgroup.mem_top f
    rw [← htop] at hfmem
    exact hfmem
  -- rational abbreviations
  set cP : ℚ := (psiC (Fintype.card P) : ℚ) with hcP
  set cF : ℚ := (psiC (Fintype.card F) : ℚ) with hcF
  set cZ : ℚ := (psiC (Fintype.card Z) : ℚ) with hcZ
  set nP : ℚ := (Fintype.card P : ℚ) with hnP
  have hcPpos : 0 < cP := by
    rw [hcP]
    exact_mod_cast psiC_pos (Nat.ne_of_gt hcardPpos)
  have hcFpos : 0 < cF := by
    rw [hcF]
    exact_mod_cast psiC_pos (Nat.ne_of_gt hcardFpos)
  have hcZpos : 0 < cZ := by
    rw [hcZ]
    exact_mod_cast psiC_pos (Nat.ne_of_gt hcardZpos)
  have hnPpos : 0 < nP := by
    rw [hnP]
    exact_mod_cast hcardPpos
  -- the exact identity in rational form
  have hexact := hlm_lemma25_exact hp ha hcardP hcomp hcop
  rw [hpsiP, hpsiF, hpsiZ] at hexact
  have hexact2 : (psi G : ℚ) = cP * cZ + nP * (cF - cZ) := hexact
  -- the denominator factorization
  have hdenom : (psiC (Fintype.card G) : ℚ) = cP * cF := by
    rw [hcardG]
    have h := psiC_mul_coprime hcopFT
    have hcast : ((psiC (Fintype.card P * Fintype.card F) : ℕ) : ℚ) =
        ((psiC (Fintype.card P) * psiC (Fintype.card F) : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at hcast
    exact hcast
  -- the ratio expansion: exact algebra
  have hratio : psiRatio G = cZ / cF + (nP / cP) * (1 - cZ / cF) := by
    unfold psiRatio
    rw [hdenom, hexact2]
    have hcPne : cP ≠ 0 := ne_of_gt hcPpos
    have hcFne : cF ≠ 0 := ne_of_gt hcFpos
    field_simp [hcPne, hcFne]
  -- the two ratios and their bounds
  set t : ℚ := cZ / cF with ht
  set s : ℚ := nP / cP with hs
  -- concrete form of s
  have hsconv : s = (p : ℚ) ^ a / psiC (p ^ a) := by
    rw [hs, hnP, hcP, hcardPFT]
    push_cast
    ring_nf
  -- the inverse-lambda comparison
  have hubd : s ≤ (p : ℚ) / psiC p := by
    rw [hsconv]
    exact hlm_inv_lambda_le hp (by omega : 1 ≤ a)
  -- the divisor drop
  have htbd : t ≤ 1 / ((q : ℚ) ^ 2 - q + 1) := by
    exact hlm_step10_ratio Z hZproper hq3 hqmin
  -- positivity facts
  have hvpos : (0 : ℚ) < (q : ℚ) ^ 2 - q + 1 := hlm_quad_pos hq3
  have hvinvlt : 1 / ((q : ℚ) ^ 2 - q + 1) < 1 := by
    rw [div_lt_one hvpos]
    have hq : (3 : ℚ) ≤ q := by exact_mod_cast hq3
    nlinarith [sq_nonneg ((q : ℚ) - 1)]
  have htlt : t < 1 := lt_of_le_of_lt htbd hvinvlt
  have ht1pos : 0 < 1 - t := by linarith
  have hu1pos : 0 < 1 - (p : ℚ) / psiC p := by
    rw [hlm_psiC_prime_form hp]
    have hp2pos : (0 : ℚ) < (p : ℚ) ^ 2 - p + 1 := by
      nlinarith [sq_nonneg ((p : ℚ) - 1)]
    have hlt : (p : ℚ) / ((p : ℚ) ^ 2 - p + 1) < 1 := by
      rw [div_lt_one hp2pos]
      have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
      nlinarith [sq_nonneg ((p : ℚ) - 1), hp2]
    linarith
  set u : ℚ := (p : ℚ) / psiC p with hu
  set v : ℚ := (q : ℚ) ^ 2 - q + 1 with hv
  -- assembly chain
  have chain1 : t + s * (1 - t) ≤ t + u * (1 - t) := by
    have hmul : s * (1 - t) ≤ u * (1 - t) := mul_le_mul_of_nonneg_right hubd ht1pos.le
    linarith
  have chain2 : t + u * (1 - t) = u + t * (1 - u) := by ring
  have chain3 : u + t * (1 - u) ≤ u + (1 / v) * (1 - u) := by
    have hmul : t * (1 - u) ≤ (1 / v) * (1 - u) := mul_le_mul_of_nonneg_right htbd hu1pos.le
    linarith
  have chain4 : u + (1 / v) * (1 - u) = hlmGQ q p := by
    have hpsiCp : (psiC p : ℚ) = (p : ℚ) ^ 2 - p + 1 := hlm_psiC_prime_form hp
    have huform : u = (p : ℚ) / ((p : ℚ) ^ 2 - p + 1) := by
      rw [hu, hpsiCp]
    rw [huform]
    have hvform : v = (q : ℚ) ^ 2 - q + 1 := hv
    rw [hvform]
    exact hlm_lemma25_terminal_algebra hp hq3
  constructor
  · rw [hratio]
    calc cZ / cF + (nP / cP) * (1 - cZ / cF)
        = t + s * (1 - t) := by rw [ht, hs]
      _ ≤ t + u * (1 - t) := chain1
      _ = u + t * (1 - u) := chain2
      _ ≤ u + (1 / v) * (1 - u) := chain3
      _ = hlmGQ q p := chain4
  · intro heq
    rw [hratio] at heq
    have hA : t + s * (1 - t) = hlmGQ q p := by
      have hconv : cZ / cF + (nP / cP) * (1 - cZ / cF) = t + s * (1 - t) := by rw [ht, hs]
      rw [hconv] at heq
      exact heq
    have hAB : t + s * (1 - t) = t + u * (1 - t) := by
      have hle1 : t + s * (1 - t) ≤ t + u * (1 - t) := chain1
      have hle2 : t + u * (1 - t) ≤ t + s * (1 - t) := by
        calc t + u * (1 - t) = u + t * (1 - u) := chain2
          _ ≤ u + (1 / v) * (1 - u) := chain3
          _ = hlmGQ q p := chain4
          _ = t + s * (1 - t) := hA.symm
      exact le_antisymm hle1 hle2
    have hsu : s = u := by
      have h1 : s * (1 - t) = u * (1 - t) := by linarith
      exact (mul_right_cancel₀ (ne_of_gt ht1pos)) h1
    have ha1 : a = 1 := by
      by_contra hne
      have ha2 : 2 ≤ a := by omega
      have hstrict : (p : ℚ) ^ a / psiC (p ^ a) < (p : ℚ) / psiC p :=
        hlm_inv_lambda_lt hp ha2
      rw [← hsconv] at hstrict
      rw [hsu, hu] at hstrict
      exact lt_irrefl ((p : ℚ) / psiC p) hstrict
    rw [hcardPFT, ha1, pow_one]


end PsiQ2
