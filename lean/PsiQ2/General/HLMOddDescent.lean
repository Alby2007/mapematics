import PsiQ2.General.HLMPrimePower
import PsiQ2.General.Statements
import PsiQ2.General.CyclicMaximality
import PsiQ2.General.CyclicPrimeDrop
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Data.Nat.MaxPrimeFac

/-!
# The descent assembly of the HLM second-maximal bound, odd order

Steps 2 and 4–11 of Herzog–Longobardi–Maj [4] (arXiv:1901.09662),
Proposition 6, scoped to odd order (`docs/gt_dependencies.md` §2.4).  The
proof is the paper's contradiction architecture: assuming
`hlmF q < psiRatio G` for `q` the least prime divisor, T1-averaging produces
an element whose cyclic subgroup has small index (Step 2).  In the
prime-power case `q = p` the comparison closes directly (Step 3, proved in
`HLMPrimePower`).  In the large-prime case `q + 2 ≤ p` the index is below
`p` (Step 4), yielding a normal cyclic Sylow `p`-subgroup `P` (Step 5) whose
quotient inherits the strict comparison, so the strong-induction hypothesis
on `p` forces `G/P` cyclic (Step 6); Schur–Zassenhaus then gives a cyclic
coprime complement `F` (Step 7).  The exact semidirect element-order
identity yields the strict `(∗∗)` ratio estimate (Step 8), the Step-9 and
Step-10 bounds control the two ratio pieces, and the final Step-11
comparison contradicts the assumed violation.  The spine is strong induction
on a bound for the largest prime divisor.
-/


attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

open Finset

variable {G : Type*} [Group G] [Fintype G]

/-- Step 2 of [4] Proposition 6, the averaging argument: under the contradiction
hypothesis `hlmF q < psiRatio G`, some element generates a cyclic subgroup whose
index is below the HLM constant. -/
theorem hlm_step2_averaging {G : Type*} [Group G] [Fintype G] {n q p : ℕ}
    (hcard : Fintype.card G = n) (hq : n.minFac = q) (hp : n.maxPrimeFac = p)
    (hn1 : 1 < n) (hq3 : 3 ≤ q) (hqp : q ≤ p)
    (hcontra : hlmF (q : ℚ) < psiRatio G) :
    ∃ x : G, ((Subgroup.zpowers x).index : ℚ) <
      ((p : ℚ) + 1) * (q ^ 5 + 1) / ((q ^ 3 - q + 1) * (q + 1) * q) := by
  have hqposN : 0 < q := by omega
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hqposN
  have hpposN : 0 < p := by
    have : p = n.maxPrimeFac := hp.symm
    have hpprime : n.maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt hn1
    omega
  have hppos : (0 : ℚ) < p := by exact_mod_cast hpposN
  have hnpos : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  -- positivity of psiC n
  have hn0 : n ≠ 0 := by omega
  have hpsiCpos : (0 : ℚ) < psiC n := by exact_mod_cast psiC_pos hn0
  -- the contradiction hypothesis unpacks to psi > hlmF q · psiC n
  have hcontra' : hlmF (q:ℚ) * psiC n < psi G := by
    have hratio : psiRatio G = (psi G : ℚ) / psiC n := by
      dsimp [psiRatio]
      rw [hcard]
    rw [hratio] at hcontra
    exact (lt_div_iff₀ hpsiCpos).mp hcontra
  -- T1 input
  have hT1 : (q : ℚ) * (n : ℚ) ^ 2 / (p + 1) ≤ psiC n := by
    have h := psiC_lower hn1
    rw [hq, hp] at h
    exact h
  -- multiplying: psi > hlmF q · q·n²/(p+1)
  have hp1pos : (0 : ℚ) < p + 1 := by positivity
  have hq3Q : (3 : ℚ) ≤ q := by exact_mod_cast hq3
  have hq3q : (0:ℚ) < q ^ 3 - q + 1 := by
    have hq1 : (1:ℚ) < q := by linarith
    have hfac : (q:ℚ) ^ 3 - q + 1 = (q - 1) * q * (q + 1) + 1 := by ring
    rw [hfac]
    have h1 : (0:ℚ) < q - 1 := by linarith
    have h2 : (0:ℚ) < (q - 1) * q * (q + 1) := by
      apply mul_pos
      apply mul_pos h1 hqpos
      linarith
    linarith
  have hkey : hlmF (q:ℚ) * ((q:ℚ) * (n:ℚ) ^ 2 / (p + 1)) < psi G := by
    have hnn : 0 ≤ hlmF (q:ℚ) := by
      rw [hlmF_factor]
      apply div_nonneg
      · apply mul_nonneg hq3q.le (by linarith)
      · positivity
    calc hlmF (q:ℚ) * ((q:ℚ) * (n:ℚ) ^ 2 / (p + 1))
        ≤ hlmF (q:ℚ) * psiC n := by
          apply mul_le_mul_of_nonneg_left hT1 hnn
      _ < psi G := hcontra'
  -- hlmF q · q/(p+1) as a single coefficient C
  have hflm : hlmF (q:ℚ) = ((q:ℚ) ^ 3 - q + 1) * (q + 1) / (q ^ 5 + 1) := hlmF_factor q
  set C : ℚ := (q ^ 3 - q + 1) * (q + 1) * q / ((q ^ 5 + 1) * (p + 1)) with hC
  have hCeq : hlmF (q:ℚ) * ((q:ℚ) * (n:ℚ) ^ 2 / (p + 1)) = C * (n:ℚ) ^ 2 := by
    rw [hflm, hC]
    field_simp
  rw [hCeq] at hkey
  -- positivity of C
  have hnumpos : (0 : ℚ) < (q ^ 3 - q + 1) * (q + 1) * q := by
    apply mul_pos
    apply mul_pos hq3q (by linarith)
    exact hqpos
  have hCpos : (0 : ℚ) < C := by
    rw [hC]
    positivity
  -- averaging: some element order exceeds C·n
  have hsumcast : (psi G : ℚ) = ∑ x : G, (orderOf x : ℚ) := by
    dsimp [psi]
    exact_mod_cast rfl
  have hsumlt : ∑ _x : G, C * (n:ℚ) < ∑ x : G, (orderOf x : ℚ) := by
    have hsumconst : ∑ _x : G, C * (n:ℚ) = C * (n:ℚ) ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, hcard]
      simp [nsmul_eq_mul]
      ring
    rw [hsumconst, ← hsumcast]
    exact hkey
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_of_sum_lt hsumlt
  refine ⟨x, ?_⟩
  -- index arithmetic: orderOf x · index = n, orderOf x > C·n ⟹ index < 1/C
  have hordx : (C * (n:ℚ)) < orderOf x := hx
  have hmul : orderOf x * (Subgroup.zpowers x).index = n := by
    have hnat := Subgroup.card_mul_index (Subgroup.zpowers x)
    repeat rw [Nat.card_eq_fintype_card] at hnat
    rw [Fintype.card_zpowers] at hnat
    rw [hcard] at hnat
    exact hnat
  have hmulQ : (orderOf x : ℚ) * ((Subgroup.zpowers x).index : ℚ) = n := by
    exact_mod_cast hmul
  have hordpos : (0 : ℚ) < orderOf x := by exact_mod_cast orderOf_pos x
  -- from orderOf x > C·n and order·index = n: index = n/order < 1/C
  have hlt1 : C * ((orderOf x : ℚ) * ((Subgroup.zpowers x).index : ℚ)) < orderOf x := by
    rw [hmulQ]
    exact hordx
  have hindexlt : C * ((Subgroup.zpowers x).index : ℚ) < 1 := by
    have h1 : C * ((orderOf x : ℚ) * ((Subgroup.zpowers x).index : ℚ)) =
        (orderOf x : ℚ) * (C * ((Subgroup.zpowers x).index : ℚ)) := by ring
    rw [h1] at hlt1
    exact (mul_lt_mul_iff_of_pos_left hordpos).mp (by simpa using hlt1)
  have hone : (1:ℚ) / C = ((p:ℚ) + 1) * (q ^ 5 + 1) / ((q ^ 3 - q + 1) * (q + 1) * q) := by
    rw [hC]
    field_simp
  have hfin : ((Subgroup.zpowers x).index : ℚ) < 1 / C := by
    rw [← mul_lt_mul_iff_of_pos_left hCpos, mul_div_cancel₀ 1 (ne_of_gt hCpos)]
    exact hindexlt
  rw [hone] at hfin
  exact hfin


/-- The noncentralizing coset order-sum is strictly below `psi F`: the
identity always centralizes, so at least one positive term is missing. -/
lemma hlm_sum_noncentralizing_lt {P F : Subgroup G} [P.Normal] :
    (∑ f ∈ (Finset.univ : Finset F) with f ∉ centralizerIn P F, orderOf f) < psi F := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset F))
    (p := fun f => f ∈ centralizerIn P F) (f := fun f => orderOf f)
  have hone : (1 : F) ∈ (Finset.univ : Finset F).filter (· ∈ centralizerIn P F) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [mem_centralizerIn]
    intro x
    simp
  have hTpos : 0 < ∑ f ∈ (Finset.univ : Finset F) with f ∈ centralizerIn P F, orderOf f := by
    apply Finset.sum_pos
    · intro f _
      exact orderOf_pos f
    · exact ⟨1, hone⟩
  have hpsiF : psi F = ∑ f : F, orderOf f := rfl
  omega

/-- Step 8 of [4] Proposition 6, the strict semidirect estimate `(∗∗)` in ratio
form: for a cyclic prime-power normal subgroup with coprime cyclic complement,
`psiRatio G` is strictly below `psiC|Z|/psiC|F| + |P|/psiC|P|` where
`Z = centralizerIn P F`.  This is the exact identity
`psi_eq_of_prime_power_complement` plus the strictness of the noncentralizing
coset sum, divided through by `psiC |G| = psiC|P| · psiC|F|`. -/
theorem hlm_strict_ratio_prime_power_complement {P F : Subgroup G} [P.Normal] [IsCyclic P]
    [IsCyclic F] {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hcardP : Nat.card P = p ^ a)
    (hcomp : Subgroup.IsComplement' P F) (hcop : (Nat.card P).Coprime (Nat.card F)) :
    psiRatio G < (psiC (Fintype.card (centralizerIn P F)) : ℚ) / psiC (Fintype.card F) +
      (Fintype.card P : ℚ) / psiC (Fintype.card P) := by
  classical
  set Z : Subgroup F := centralizerIn P F with hZ
  -- the exact identity
  have hid := psi_eq_of_prime_power_complement (P := P) (F := F) hp ha hcardP hcomp hcop
  -- the strict sum
  have hSlt := hlm_sum_noncentralizing_lt (P := P) (F := F)
  -- cyclic psi conversions
  have hpsiP : psi P = psiC (Fintype.card P) := psi_of_cyclic P
  have hpsiF : psi F = psiC (Fintype.card F) := psi_of_cyclic F
  have hpsiZ : psi Z = psiC (Fintype.card Z) := psi_of_cyclic Z
  -- cardinalities
  have hcardmul : Nat.card P * Nat.card F = Nat.card G := hcomp.card_mul_card
  have hcardG : Fintype.card G = Fintype.card P * Fintype.card F := by
    repeat rw [← Nat.card_eq_fintype_card]
    exact hcardmul.symm
  have hcopFT : (Fintype.card P).Coprime (Fintype.card F) := by
    simpa [Nat.card_eq_fintype_card] using hcop
  have hpsiCG : psiC (Fintype.card G) = psiC (Fintype.card P) * psiC (Fintype.card F) := by
    rw [hcardG]
    exact psiC_mul_coprime hcopFT
  -- the nat strict inequality
  have hcardPpos : 0 < Fintype.card P := Fintype.card_pos
  have hmulstrict : Fintype.card P * (∑ f ∈ (Finset.univ : Finset F) with f ∉ centralizerIn P F,
      orderOf f) < Fintype.card P * psi F :=
    mul_lt_mul_of_pos_left hSlt hcardPpos
  have hnatstrict : psi G <
      psiC (Fintype.card P) * psiC (Fintype.card Z) + Fintype.card P * psiC (Fintype.card F) := by
    rw [hid, hpsiP, hpsiZ]
    rw [hpsiF] at hmulstrict
    omega
  -- cast and divide
  have hpsiCPpos : (0 : ℚ) < psiC (Fintype.card P) := by
    exact_mod_cast psiC_pos Fintype.card_ne_zero
  have hpsiCFpos : (0 : ℚ) < psiC (Fintype.card F) := by
    exact_mod_cast psiC_pos Fintype.card_ne_zero
  have hpsiCGpos : (0 : ℚ) < psiC (Fintype.card G) := by
    exact_mod_cast psiC_pos Fintype.card_ne_zero
  have hstrictQ : (psi G : ℚ) <
      psiC (Fintype.card P) * psiC (Fintype.card Z) + Fintype.card P * psiC (Fintype.card F) := by
    exact_mod_cast hnatstrict
  -- the division algebra
  have hdivid : ((psiC (Fintype.card P) : ℚ) * psiC (Fintype.card Z) +
        (Fintype.card P : ℚ) * psiC (Fintype.card F)) /
      ((psiC (Fintype.card P) : ℚ) * psiC (Fintype.card F)) =
      (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) +
        (Fintype.card P : ℚ) / psiC (Fintype.card P) := by
    have hne1 : (psiC (Fintype.card P) : ℚ) ≠ 0 := ne_of_gt hpsiCPpos
    have hne2 : (psiC (Fintype.card F) : ℚ) ≠ 0 := ne_of_gt hpsiCFpos
    field_simp
  -- psiRatio assembly
  have hratio : psiRatio G = (psi G : ℚ) / psiC (Fintype.card G) := rfl
  rw [hratio, hpsiCG, Nat.cast_mul]
  have hdivlt : (psi G : ℚ) / ((psiC (Fintype.card P) : ℚ) * psiC (Fintype.card F)) <
      ((psiC (Fintype.card P) : ℚ) * psiC (Fintype.card Z) +
        (Fintype.card P : ℚ) * psiC (Fintype.card F)) /
        ((psiC (Fintype.card P) : ℚ) * psiC (Fintype.card F)) := by
    apply div_lt_div_of_pos_right hstrictQ
    positivity
  rw [hdivid] at hdivlt
  exact hdivlt


/-- Step 9 of [4] Proposition 6, assembled: for `P` cyclic of order `p^a` with
`1 ≤ a` and `q + 2 ≤ p`, `|P|/ψ(P) ≤ (q+3)/(q+2)²`.  The cross-multiplied core
is the nat inequality `p^(a+2) ≤ p^(2a+1) + 1` since `a + 2 ≤ 2a + 1`. -/
lemma hlm_step9_ratio {p a q : ℕ} (hp : p.Prime) (ha : 1 ≤ a) (hq3 : 3 ≤ q)
    (hqp : q + 2 ≤ p) :
    ((p ^ a : ℕ) : ℚ) / psiC (p ^ a) ≤ ((q : ℚ) + 3) / (q + 2) ^ 2 := by
  have hpposN : 0 < p := hp.pos
  have hppos : (0 : ℚ) < p := by exact_mod_cast hpposN
  have hqpos : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  -- the cross-multiplied nat core
  have hcoreN : p ^ a * p ^ 2 ≤ (p + 1) * psiC (p ^ a) := by
    rw [psiC_prime_pow hp a]
    have hexp : a + 2 ≤ 2 * a + 1 := by omega
    have hpow : p ^ (a + 2) ≤ p ^ (2 * a + 1) := Nat.pow_le_pow_right hpposN hexp
    have hfac : p ^ a * p ^ 2 = p ^ (a + 2) := by
      rw [← pow_add]
    rw [hfac]
    omega
  -- positivity for division
  have hpsiCposN : 0 < psiC (p ^ a) := psiC_pos (Nat.ne_of_gt (Nat.pow_pos hpposN))
  have hpsiCpos : (0 : ℚ) < psiC (p ^ a) := by exact_mod_cast hpsiCposN
  have hp2pos : (0 : ℚ) < p ^ 2 := by positivity
  -- the first ratio comparison
  have hfirst : ((p ^ a : ℕ) : ℚ) / psiC (p ^ a) ≤ (p + 1) / p ^ 2 := by
    rw [div_le_div_iff₀ hpsiCpos hp2pos]
    have hcast : ((p ^ a : ℕ) : ℚ) * p ^ 2 ≤ (p + 1) * (psiC (p ^ a) : ℚ) := by
      exact_mod_cast hcoreN
    have hcom : (↑p + 1) * ((psiC (p ^ a) : ℕ) : ℚ) = ((psiC (p ^ a) : ℕ) : ℚ) * (↑p + 1) :=
      mul_comm _ _
    linarith [hcast, hcom]
  -- trans with the machine-checked monotonicity certificate
  have hsecond := hlm_step9_comparison (p := (p:ℚ)) (q := (q:ℚ))
    (by exact_mod_cast hq3) (by exact_mod_cast hqp)
  calc ((p ^ a : ℕ) : ℚ) / psiC (p ^ a) ≤ (p + 1) / p ^ 2 := hfirst
    _ ≤ ((q : ℚ) + 3) / (q + 2) ^ 2 := hsecond


/-- Step 10 of [4] Proposition 6: for a proper subgroup `Z` of a cyclic group
`F` whose prime divisors are all at least the odd prime `q`,
`psiC|Z|/psiC|F| ≤ 1/(q²−q+1)`. -/
theorem hlm_step10_ratio {F : Type*} [Group F] [Fintype F]
    (Z : Subgroup F) (hproper : Z ≠ ⊤) {q : ℕ} (hq3 : 3 ≤ q)
    (hqdiv : ∀ r : ℕ, r.Prime → r ∣ Fintype.card F → q ≤ r) :
    (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) ≤ 1 / ((q:ℚ) ^ 2 - q + 1) := by
  classical
  -- Lagrange, in Fintype.card form
  have hdvdN : Fintype.card Z ∣ Fintype.card F := by
    have h := Subgroup.card_subgroup_dvd_card Z
    repeat rw [Nat.card_eq_fintype_card] at h
    exact h
  -- the index is nontrivial
  have hidx1 : Z.index ≠ 1 := by
    intro h1
    exact hproper (Subgroup.index_eq_one.mp h1)
  have hcardmul : Fintype.card Z * Z.index = Fintype.card F := by
    have h := Subgroup.card_mul_index Z
    repeat rw [Nat.card_eq_fintype_card] at h
    exact h
  have hdpos : 0 < Fintype.card Z := Fintype.card_pos
  have hcm := hcardmul.symm
  have hidxeq : Fintype.card F / Fintype.card Z = Z.index := by
    rw [hcm]
    exact Nat.mul_div_cancel_left Z.index hdpos
  have hidxgt : 1 < Z.index := by
    have hpos : 0 < Z.index := by
      have hidxdvd : Z.index ∣ Fintype.card F := by
        use Fintype.card Z
        rw [mul_comm]
        exact hcardmul.symm
      exact Nat.pos_of_dvd_of_pos hidxdvd Fintype.card_pos
    omega
  -- the dropping prime
  set ℓ : ℕ := Z.index.minFac with hℓ
  have hℓprime' : ℓ.Prime := Nat.minFac_prime (by omega : Z.index ≠ 1)
  have hℓdvdidx : ℓ ∣ Z.index := Nat.minFac_dvd Z.index
  have hℓdvdsd : ℓ ∣ Fintype.card F / Fintype.card Z := by
    rw [hidxeq]
    exact hℓdvdidx
  -- ℓ divides card F hence is at least q
  have hℓdvds : ℓ ∣ Fintype.card F := by
    have hdiv : Fintype.card F / Fintype.card Z ∣ Fintype.card F := Nat.div_dvd_of_dvd hdvdN
    exact hℓdvdsd.trans hdiv
  have hℓge : q ≤ ℓ := hqdiv ℓ hℓprime' hℓdvds
  -- the machine-checked cyclic drop
  have hdrop := psiC_div_le_inv_quad_of_prime_dvd_div (s := Fintype.card F) (d := Fintype.card Z)
    (ℓ := ℓ) (by exact Fintype.card_ne_zero) hdvdN hℓprime' hℓdvdsd
  -- the monotonicity comparison
  have hanti : (1:ℚ) / ((ℓ:ℚ) ^ 2 - ℓ + 1) ≤ 1 / ((q:ℚ) ^ 2 - q + 1) :=
    hlm_inv_quad_antitone (q := (q:ℚ)) (r := (ℓ:ℚ))
      (by exact_mod_cast hq3) (by exact_mod_cast hℓge)
  exact hdrop.trans hanti


/-- Step 6 of [4] Proposition 6, the descent inequality: the strict comparison
`hlmF q · psiC|G| < psi G` passes to the quotient by a normal cyclic Sylow
`p`-subgroup.  This is the AAI factor bound `psi G ≤ psi P · psi(G/P)` combined
with the coprime multiplicativity `psiC|G| = psiC|P| · psiC|G/P|` and
cancellation of the positive cyclic factor `psi P = psiC|P|`. -/
theorem hlm_quotient_inherits {p : ℕ} (hp : p.Prime) (hpG : p ∣ Nat.card G)
    (P : Sylow p G) [P.Normal] [IsCyclic P]
    {q : ℚ} (hcontra : hlmF q * (psiC (Fintype.card G) : ℚ) < psi G) :
    hlmF q * (psiC (Fintype.card (G ⧸ (P : Subgroup G))) : ℚ) <
      psi (G ⧸ (P : Subgroup G)) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  -- cardinality factorizations
  have hcardfact : Nat.card G = Nat.card (G ⧸ (P : Subgroup G)) * Nat.card (P : Subgroup G) :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup (P : Subgroup G)
  have hcopQP : (Nat.card (G ⧸ (P : Subgroup G))).Coprime (Nat.card (P : Subgroup G)) := by
    have hidxeq : (P : Subgroup G).index = Nat.card (G ⧸ (P : Subgroup G)) := by
      rw [Subgroup.index_eq_card]
    have hcopidx : (Nat.card (P : Subgroup G)).Coprime (Nat.card (G ⧸ (P : Subgroup G))) := by
      rw [← hidxeq]
      exact P.card_coprime_index
    exact hcopidx.symm
  -- convert to Fintype form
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
  -- the AAI factor bound
  have hbound := (psi_sylow_factor_bound hp hpG P).1
  have hpsiP : psi (P : Subgroup G) = psiC (Fintype.card (P : Subgroup G)) :=
    psi_of_cyclic (P : Subgroup G)
  -- chain in ℚ
  have hcontraQ : hlmF q * ((psiC (Fintype.card (G ⧸ (P : Subgroup G))) : ℚ) *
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
  -- cancellation
  have hposP : (0 : ℚ) < psiC (Fintype.card (P : Subgroup G)) := by
    exact_mod_cast psiC_pos Fintype.card_ne_zero
  have hchain : hlmF q * ((psiC (Fintype.card (G ⧸ (P : Subgroup G))) : ℚ) *
      psiC (Fintype.card (P : Subgroup G))) <
      psiC (Fintype.card (P : Subgroup G)) * psi (G ⧸ (P : Subgroup G)) :=
    lt_of_lt_of_le hcontraQ hboundQ
  have hcom : hlmF q * ((psiC (Fintype.card (G ⧸ (P : Subgroup G))) : ℚ) *
      psiC (Fintype.card (P : Subgroup G))) =
      psiC (Fintype.card (P : Subgroup G)) *
        (hlmF q * psiC (Fintype.card (G ⧸ (P : Subgroup G)))) := by ring
  rw [hcom] at hchain
  exact (mul_lt_mul_iff_of_pos_left hposP).mp hchain


/-- Step 3 of [4] Proposition 6, assembled: in the prime-power case, the
averaged index bound forces the index to be exactly `q`, and the coset count
of `HLMPrimePower` yields the second-maximal bound directly. -/
theorem hlm_primepower_case {H : Type*} [Group H] [Fintype H] {q : ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) (hnc : ¬ IsCyclic H) (hn1 : 1 < Fintype.card H)
    (hqmin : (Fintype.card H).minFac = q)
    (hpp : ∀ r : ℕ, r.Prime → r ∣ Fintype.card H → r = q)
    (x : H) (hxidx : ((Subgroup.zpowers x).index : ℚ) <
      ((q:ℚ) + 1) * (q ^ 5 + 1) / ((q ^ 3 - q + 1) * (q + 1) * q)) :
    psiRatio H ≤ hlmF (q : ℚ) := by
  classical
  have hqposN : 0 < q := hq.pos
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hqposN
  have hq1pos : (0 : ℚ) < q + 1 := by positivity
  have hq3q : (0 : ℚ) < (q:ℚ) ^ 3 - q + 1 := by
    have hq1q : (1:ℚ) < q := by exact_mod_cast hq.one_lt
    have hfac : (q:ℚ) ^ 3 - q + 1 = (q - 1) * q * (q + 1) + 1 := by ring
    rw [hfac]
    have h1 : (0:ℚ) < q - 1 := by linarith
    have h2 : (0:ℚ) < (q - 1) * q * (q + 1) := by positivity
    linarith
  set n : ℕ := Fintype.card H with hn
  -- `n` is a power of `q`
  have hn0 : n ≠ 0 := by omega
  have hn1' : n ≠ 1 := by omega
  have huniq : ∃! r : ℕ, r.Prime ∧ r ∣ n := by
    refine ⟨q, ⟨hq, ?_⟩, ?_⟩
    · rw [← hqmin]
      exact Nat.minFac_dvd n
    · intro r hr
      exact hpp r hr.1 hr.2
  have hppow : IsPrimePow n := isPrimePow_iff_unique_prime_dvd.mpr huniq
  have hpoweq := (isPrimePow_iff_minFac_pow_factorization_eq hn1').mp hppow
  rw [hqmin] at hpoweq
  set a : ℕ := n.factorization q with ha
  have hcardqa : n = q ^ a := hpoweq.symm
  have hapos : 0 < a := by
    rcases eq_zero_or_pos a with h0 | hpos
    · rw [h0] at hcardqa
      simp at hcardqa
      omega
    · exact hpos
  -- `2 ≤ a` since smaller would force cyclicity
  have ha2 : 2 ≤ a := by
    have ha1ne : a ≠ 1 := by
      intro ha1
      rw [ha1, pow_one] at hcardqa
      haveI : Fact q.Prime := ⟨hq⟩
      have hnatcard : Nat.card H = q := by
        rw [Nat.card_eq_fintype_card]
        exact hcardqa
      exact hnc (isCyclic_of_prime_card hnatcard)
    omega
  -- the index is a power of `q`
  have hidxdvd : (Subgroup.zpowers x).index ∣ n := by
    have h := Subgroup.index_dvd_card (Subgroup.zpowers x)
    repeat rw [Nat.card_eq_fintype_card] at h
    exact h
  rw [hcardqa] at hidxdvd
  obtain ⟨b, hb_le, hb⟩ := (Nat.dvd_prime_pow hq).mp hidxdvd
  -- the arithmetic chain: the averaged constant is below `q²`
  have hcancel : ((q:ℚ) + 1) * (q ^ 5 + 1) / ((q ^ 3 - q + 1) * (q + 1) * q) =
      (q ^ 5 + 1) / ((q ^ 3 - q + 1) * q) := by
    have hne : (q:ℚ) + 1 ≠ 0 := ne_of_gt hq1pos
    field_simp
  have hcert := hlm_step3_index_bound (q := (q:ℚ)) (by exact_mod_cast hq3)
  have hboundq2 : (q ^ 5 + 1 : ℚ) / ((q ^ 3 - q + 1) * q) ≤ (q:ℚ) ^ 2 := by
    have hdenompos : (0:ℚ) < ((q:ℚ) ^ 3 - q + 1) * q := by positivity
    rw [div_le_iff₀ hdenompos]
    have hcert' : (q:ℚ) ^ 5 + 1 ≤ (q:ℚ) ^ 3 * ((q:ℚ) ^ 3 - q + 1) := hcert
    calc (q:ℚ) ^ 5 + 1 ≤ (q:ℚ) ^ 3 * ((q:ℚ) ^ 3 - q + 1) := hcert'
      _ = (q:ℚ) ^ 2 * (((q:ℚ) ^ 3 - q + 1) * q) := by ring
  rw [hcancel] at hxidx
  have hidxltQ : ((Subgroup.zpowers x).index : ℚ) < (q:ℚ) ^ 2 := lt_of_lt_of_le hxidx hboundq2
  have hidxltN : (Subgroup.zpowers x).index < q ^ 2 := by exact_mod_cast hidxltQ
  -- hence the index is exactly `q`
  have hb2 : b < 2 := by
    rw [hb] at hidxltN
    by_contra hb2ge
    have hle : q ^ 2 ≤ q ^ b := Nat.pow_le_pow_right hqposN (by omega)
    omega
  have hb0 : b ≠ 0 := by
    intro hb0val
    rw [hb0val, pow_zero] at hb
    have hidx1 : (Subgroup.zpowers x).index = 1 := hb
    have htop : Subgroup.zpowers x = ⊤ := Subgroup.index_eq_one.mp hidx1
    exact hnc ((isCyclic_iff_exists_zpowers_eq_top).mpr ⟨x, htop⟩)
  have hb1 : b = 1 := by omega
  have hidxq : (Subgroup.zpowers x).index = q := by
    rw [hb, hb1, pow_one]
  -- the WS3 coset count applies
  have hcardout : Fintype.card H = q ^ a := hcardqa
  exact psiRatio_le_hlmF_of_primepow_index_eq hq hq3 hcardout hnc ha2 x hidxq


/-- The parity input of Step 4: odd primes with `q < p` satisfy `q + 2 ≤ p`. -/
lemma hlm_odd_primes_gap {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hq3 : 3 ≤ q)
    (hpodd : Odd p) (hqp : q < p) : q + 2 ≤ p := by
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  obtain ⟨k1, hk1⟩ := hqodd
  obtain ⟨k2, hk2⟩ := hpodd
  omega

/-- The index arithmetic of Step 4: the averaged constant is below `p` when
`q + 2 ≤ p`. -/
lemma hlm_step4_index_lt {q p : ℕ} (hq3 : 3 ≤ q) (hp2 : q + 2 ≤ p)
    {idx : ℕ} (hxidx : (idx : ℚ) <
      ((p:ℚ) + 1) * (q ^ 5 + 1) / ((q ^ 3 - q + 1) * (q + 1) * q)) :
    idx < p := by
  have hqpos : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  have hppos : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  have hq3q : (0 : ℚ) < (q:ℚ) ^ 3 - q + 1 := by
    have hq1q : (1:ℚ) < q := by exact_mod_cast (by omega : 1 < q)
    have hfac : (q:ℚ) ^ 3 - q + 1 = (q - 1) * q * (q + 1) + 1 := by ring
    rw [hfac]
    have h1 : (0:ℚ) < q - 1 := by linarith
    have h2 : (0:ℚ) < (q - 1) * q * (q + 1) := by positivity
    linarith
  have hcert := hlm_step4_comparison (p := (p:ℚ)) (q := (q:ℚ))
    (by exact_mod_cast hq3) (by exact_mod_cast hp2)
  have hdenompos : (0:ℚ) < ((q:ℚ) ^ 3 - q + 1) * (q + 1) * q := by positivity
  have hconstlt : ((p:ℚ) + 1) * (q ^ 5 + 1) / ((q ^ 3 - q + 1) * (q + 1) * q) < p := by
    rw [div_lt_iff₀ hdenompos]
    have hcom : (p:ℚ) * (((q:ℚ) ^ 3 - q + 1) * (q + 1) * q) =
        p * q * (q + 1) * (q ^ 3 - q + 1) := by ring
    rw [hcom]
    exact hcert
  have hchain : (idx : ℚ) < p := lt_trans hxidx hconstlt
  exact_mod_cast hchain

/-- Steps 5–6 of [4] Proposition 6 in the large-prime case: the averaged element
yields a normal cyclic Sylow `p`-subgroup with a coprime cyclic complement —
the quotient inheriting the strict comparison and contradicting the induction
hypothesis otherwise. -/
theorem hlm_quotient_cyclic_of_large_prime {H : Type u} [Group H] [Fintype H] {q p : ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) (hp : p.Prime)
    (hnc : ¬ IsCyclic H) (hn1 : 1 < Fintype.card H) (hodd : ¬ 2 ∣ Fintype.card H)
    (hqmin : (Fintype.card H).minFac = q) (hpmax : (Fintype.card H).maxPrimeFac = p)
    (hp2 : q + 2 ≤ p)
    (hcontra : hlmF (q:ℚ) * (psiC (Fintype.card H) : ℚ) < psi H)
    (ih : ∀ {K : Type u} [Group K] [Fintype K], ¬ IsCyclic K → ¬ 2 ∣ Fintype.card K →
      (∀ r : ℕ, r.Prime → r ∣ Fintype.card K → r ≤ p - 1) →
      psiRatio K ≤ hlmF ((Fintype.card K).minFac : ℚ))
    (x : H) (hxidx : ((Subgroup.zpowers x).index : ℚ) <
      ((p:ℚ) + 1) * (q ^ 5 + 1) / ((q ^ 3 - q + 1) * (q + 1) * q)) :
    ∃ P : Sylow p H, ∃ F : Subgroup H, P.Normal ∧ IsCyclic P ∧ IsCyclic F ∧
      Subgroup.IsComplement' (P : Subgroup H) F := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  -- index below `p`, not divisible by `p`
  have hidxlt : (Subgroup.zpowers x).index < p :=
    hlm_step4_index_lt hq3 hp2 hxidx
  have hidxpos : 0 < (Subgroup.zpowers x).index := by
    have h := Subgroup.index_dvd_card (Subgroup.zpowers x)
    exact Nat.pos_of_dvd_of_pos h (Nat.card_pos)
  have hpnotdvd : ¬ p ∣ (Subgroup.zpowers x).index := by
    intro hdiv
    have hle := Nat.le_of_dvd hidxpos hdiv
    omega
  -- the normal cyclic Sylow subgroup
  have hpG : p ∣ Nat.card H := by
    have hpd : (Fintype.card H).maxPrimeFac ∣ Fintype.card H := Nat.maxPrimeFac_dvd
    rw [hpmax] at hpd
    repeat rw [Nat.card_eq_fintype_card]
    exact hpd
  have hoddN : ¬ 2 ∣ Nat.card H := by
    repeat rw [Nat.card_eq_fintype_card]
    exact hodd
  obtain ⟨P, hPnorm, hPcyc⟩ := exists_normal_cyclic_sylow_of_small_index hp hpG hoddN x
    (by omega : (Subgroup.zpowers x).index < 2 * p) hpnotdvd
  haveI := hPnorm
  haveI := hPcyc
  set Q := H ⧸ (P : Subgroup H) with hQ
  -- the quotient is cyclic: it inherits the strict comparison, which the
  -- induction hypothesis forbids for any non-cyclic quotient
  have hQcyc : IsCyclic Q := by
    have hdescent : hlmF (q:ℚ) * (psiC (Fintype.card Q) : ℚ) < psi Q := by
      have h := hlm_quotient_inherits hp hpG P hcontra
      exact h
    by_contra hnotcyc
    have hcardQdvd : Fintype.card Q ∣ Fintype.card H := by
      have h := Subgroup.card_quotient_dvd_card (P : Subgroup H)
      repeat rw [Nat.card_eq_fintype_card] at h
      exact h
    have hoddQ : ¬ 2 ∣ Fintype.card Q := by
      intro h2
      exact hodd (h2.trans hcardQdvd)
    have hcardPform : Nat.card (P : Subgroup H) = p ^ ((Nat.card H).factorization p) :=
      P.card_eq_multiplicity
    -- `p` does not divide the quotient cardinality
    have hpnondvdQ : ¬ p ∣ Fintype.card Q := by
      intro hpQ
      have hcop : (Nat.card (P : Subgroup H)).Coprime (Nat.card Q) := by
        have hidxeq : (P : Subgroup H).index = Nat.card Q := by
          rw [Subgroup.index_eq_card]
        rw [← hidxeq]
        exact P.card_coprime_index
      have hap : 0 < (Nat.card H).factorization p :=
        hp.factorization_pos_of_dvd Nat.card_pos.ne' hpG
      have hpvdP : p ∣ Nat.card (P : Subgroup H) := by
        rw [hcardPform]
        exact dvd_pow_self p (by omega)
      have hpcopQ : p.Coprime (Nat.card Q) :=
        Nat.Coprime.coprime_dvd_left hpvdP hcop
      have hpQnat : p ∣ Nat.card Q := by
        repeat rw [Nat.card_eq_fintype_card]
        exact hpQ
      exact (Nat.Prime.coprime_iff_not_dvd hp).mp hpcopQ hpQnat
    -- every prime divisor of the quotient is at most `p - 1`
    have hprimesQ : ∀ r : ℕ, r.Prime → r ∣ Fintype.card Q → r ≤ p - 1 := by
      intro r hr hrdvd
      have hrH : r ∣ Fintype.card H := hrdvd.trans hcardQdvd
      have hrle : r ≤ p := by
        have h := Nat.le_maxPrimeFac (by omega : Fintype.card H ≠ 0) hr hrH
        rw [hpmax] at h
        exact h
      have hrne : r ≠ p := by
        intro hreq
        subst hreq
        exact hpnondvdQ hrdvd
      omega
    -- `q` divides the quotient cardinality
    have hqdvdQ : q ∣ Fintype.card Q := by
      have hqdvdH : q ∣ Fintype.card H := by
        rw [← hqmin]
        exact Nat.minFac_dvd _
      have hcopqP : q.Coprime (Nat.card (P : Subgroup H)) := by
        rw [hcardPform]
        have hqpne : q ≠ p := by
          intro hqpval
          subst hqpval
          omega
        have hqcop : q.Coprime p := (Nat.coprime_primes hq hp).mpr hqpne
        exact Nat.Coprime.pow_right _ hqcop
      have hcardfact : Nat.card H = Nat.card Q * Nat.card (P : Subgroup H) := by
        have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (P : Subgroup H)
        exact h
      have hqdvdHnat : q ∣ Nat.card H := by
        repeat rw [Nat.card_eq_fintype_card]
        exact hqdvdH
      rw [hcardfact] at hqdvdHnat
      have hqQnat : q ∣ Nat.card Q :=
        Nat.Coprime.dvd_of_dvd_mul_right hcopqP hqdvdHnat
      repeat rw [Nat.card_eq_fintype_card] at hqQnat
      exact hqQnat
    -- the quotient cardinality is nontrivial
    have hcardQ1 : Fintype.card Q ≠ 1 := by
      intro h1
      rw [h1] at hqdvdQ
      exact hq.not_dvd_one hqdvdQ
    -- `minFac` of the quotient is `q`
    have hminfacQ : (Fintype.card Q).minFac = q := by
      have hupper : (Fintype.card Q).minFac ≤ q :=
        Nat.minFac_le_of_dvd hq.two_le hqdvdQ
      have hmfprime : (Fintype.card Q).minFac.Prime := Nat.minFac_prime hcardQ1
      have hmfdvd : (Fintype.card Q).minFac ∣ Fintype.card Q := Nat.minFac_dvd _
      have hmfH : (Fintype.card Q).minFac ∣ Fintype.card H := hmfdvd.trans hcardQdvd
      have hlower : (Fintype.card H).minFac ≤ (Fintype.card Q).minFac :=
        Nat.minFac_le_of_dvd hmfprime.two_le hmfH
      rw [hqmin] at hlower
      exact le_antisymm hupper hlower
    -- the induction hypothesis contradicts the descent inequality
    have hIH := ih hnotcyc hoddQ hprimesQ
    rw [hminfacQ] at hIH
    have hpsiCQpos : (0 : ℚ) < psiC (Fintype.card Q) := by
      exact_mod_cast psiC_pos Fintype.card_ne_zero
    have hle : (psi Q : ℚ) ≤ hlmF (q:ℚ) * psiC (Fintype.card Q) := by
      have hratio : psiRatio Q = (psi Q : ℚ) / psiC (Fintype.card Q) := rfl
      rw [hratio] at hIH
      exact (div_le_iff₀ hpsiCQpos).mp hIH
    exact absurd hle (not_le_of_gt hdescent)
  -- the Schur–Zassenhaus complement inherits cyclicity through the quotient
  obtain ⟨F, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime (P.card_coprime_index)
  let e : Q ≃* F := hcomp.symm.QuotientMulEquiv
  have hFcyc : IsCyclic F := (MulEquiv.isCyclic e).mp hQcyc
  exact ⟨P, F, hPnorm, hPcyc, hFcyc, hcomp⟩

/-- The centralizing alternative of Step 8: if the complement centralizes the
normal cyclic Sylow subgroup, the group is cyclic. -/
theorem hlm_isCyclic_of_centralizing_complement {H : Type u} [Group H] [Fintype H] {p : ℕ}
    (hp : p.Prime) (P : Sylow p H) [P.Normal] [IsCyclic P] (F : Subgroup H) [IsCyclic F]
    (hcomp : Subgroup.IsComplement' (P : Subgroup H) F)
    (hcent : ∀ f : F, f ∈ centralizerIn (P : Subgroup H) F) :
    IsCyclic H := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  let eprod : (↥(P : Subgroup H) × ↥F) ≃* H :=
    mulEquivProdOfCentralisingComplement (G := H) hcomp hcent
  have hcardFidx : Nat.card F = (P : Subgroup H).index := hcomp.card_right
  have hcopPFnat : (Nat.card (P : Subgroup H)).Coprime (Nat.card F) := by
    rw [hcardFidx]
    exact P.card_coprime_index
  have hcycprod : IsCyclic (↥(P : Subgroup H) × ↥F) := by
    rw [Group.isCyclic_prod_iff]
    exact ⟨‹_›, ‹_›, hcopPFnat⟩
  exact (MulEquiv.isCyclic eprod).mp hcycprod

/-- Steps 8–11 of [4] Proposition 6, assembled: in the large-prime case, the
strict semidirect estimate combined with the Step-9 and Step-10 ratio bounds
and the Step-11 final comparison contradicts the strict inequality hypothesis. -/
theorem hlm_semidirect_case_false {H : Type u} [Group H] [Fintype H] {q p : ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) (hp : p.Prime)
    (hnc : ¬ IsCyclic H) (hn1 : 1 < Fintype.card H)
    (hqmin : (Fintype.card H).minFac = q)
    (hp2 : q + 2 ≤ p) (hpG : p ∣ Nat.card H)
    (hcontra : hlmF (q:ℚ) < psiRatio H)
    (P : Sylow p H) [P.Normal] [IsCyclic P] (F : Subgroup H) [IsCyclic F]
    (hcomp : Subgroup.IsComplement' (P : Subgroup H) F) :
    False := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  -- the Sylow cardinality data
  set a : ℕ := (Nat.card H).factorization p with ha
  have hap : 0 < a := hp.factorization_pos_of_dvd Nat.card_pos.ne' hpG
  have hcardPnat : Nat.card (P : Subgroup H) = p ^ a := P.card_eq_multiplicity
  have hcardPFT : Fintype.card (P : Subgroup H) = p ^ a := by
    rw [← Nat.card_eq_fintype_card]
    exact hcardPnat
  have hcardFidx : Nat.card F = (P : Subgroup H).index := hcomp.card_right
  have hcop : (Nat.card (P : Subgroup H)).Coprime (Nat.card F) := by
    rw [hcardFidx]
    exact P.card_coprime_index
  -- the centralizing dichotomy
  by_cases htop : centralizerIn (P : Subgroup H) F = ⊤
  · -- centralizing: the group is cyclic, contradiction
    have hcent : ∀ f : F, f ∈ centralizerIn (P : Subgroup H) F :=
      (Subgroup.eq_top_iff' _).mp htop
    exact hnc (hlm_isCyclic_of_centralizing_complement hp P F hcomp hcent)
  · -- proper: assemble the strict chain
    -- Step 8, the strict ratio estimate
    have hstrict := hlm_strict_ratio_prime_power_complement (G := H)
      (P := (P : Subgroup H)) (F := F) hp hap hcardPnat hcomp hcop
    -- Step 9, the `|P|/ψ(P)` bound
    have hstep9 := hlm_step9_ratio (p := p) (a := a) (q := q) hp
      (by omega) hq3 hp2
    have hstep9' : ((Fintype.card (P : Subgroup H) : ℕ) : ℚ) /
        psiC (Fintype.card (P : Subgroup H)) ≤ ((q : ℚ) + 3) / (q + 2) ^ 2 := by
      rw [hcardPFT]
      exact hstep9
    -- Step 10, the `ψ(Z)/ψ(F)` bound
    have hqdivF : ∀ r : ℕ, r.Prime → r ∣ Fintype.card F → q ≤ r := by
      intro r hr hrdvd
      have hcardmulF : Nat.card (P : Subgroup H) * Nat.card F = Nat.card H := hcomp.card_mul_card
      have hFdvdHnat : Nat.card F ∣ Nat.card H :=
        ⟨Nat.card (P : Subgroup H), by rw [mul_comm]; exact hcardmulF.symm⟩
      have hFdvdH : r ∣ Fintype.card H := by
        have hrdvdnat : r ∣ Nat.card F := by
          repeat rw [Nat.card_eq_fintype_card]
          exact hrdvd
        have htrans : r ∣ Nat.card H := hrdvdnat.trans hFdvdHnat
        repeat rw [Nat.card_eq_fintype_card] at htrans
        exact htrans
      have hqle : (Fintype.card H).minFac ≤ r := Nat.minFac_le_of_dvd hr.two_le hFdvdH
      rw [hqmin] at hqle
      exact hqle
    have hstep10 := hlm_step10_ratio (F := F) (centralizerIn (P : Subgroup H) F) htop hq3 hqdivF
    -- the final comparison
    have hstep11 := hlm_step11_comparison (q := (q:ℚ)) (by exact_mod_cast hq3)
    -- assemble
    have hsum : (psiC (Fintype.card (centralizerIn (P : Subgroup H) F)) : ℚ) /
          psiC (Fintype.card F) + (Fintype.card (P : Subgroup H) : ℚ) /
          psiC (Fintype.card (P : Subgroup H)) ≤
        1 / ((q:ℚ) ^ 2 - q + 1) + (q + 3) / (q + 2) ^ 2 := by
      have h1 := hstep10
      have h2 := hstep9'
      linarith
    have hfinal : psiRatio H < hlmF (q:ℚ) :=
      lt_trans (lt_of_lt_of_le hstrict hsum) hstep11
    exact absurd hfinal (not_lt_of_gt hcontra)


/-- The induction spine of [4] Proposition 6, scoped to odd order: strong
induction on a bound for the largest prime divisor. -/
theorem hlm_thm9odd_aux : ∀ bound : ℕ,
    ∀ {H : Type u} [Group H] [Fintype H], ¬ IsCyclic H → ¬ 2 ∣ Fintype.card H →
    (∀ r : ℕ, r.Prime → r ∣ Fintype.card H → r ≤ bound) →
    psiRatio H ≤ hlmF ((Fintype.card H).minFac : ℚ) := by
  intro bound
  induction bound using Nat.strong_induction_on with
  | _ bound ihstrong =>
    intro H hGrp hFin hnc hodd hbound
    by_contra hnot
    have hcontra : hlmF ((Fintype.card H).minFac : ℚ) < psiRatio H := not_le.mp hnot
    -- cardinality data
    have hn1 : 1 < Fintype.card H := by
      have hpos : 0 < Fintype.card H := Fintype.card_pos
      have hne1 : Fintype.card H ≠ 1 := by
        intro h1
        obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp h1
        haveI : Subsingleton H := ⟨fun a b => by rw [hu a, hu b]⟩
        exact hnc (@isCyclic_of_subsingleton H _ _)
      omega
    set q : ℕ := (Fintype.card H).minFac with hqdef
    set p : ℕ := (Fintype.card H).maxPrimeFac with hpdef
    have hqprime : q.Prime := Nat.minFac_prime (by omega)
    have hpprime : p.Prime := Nat.prime_maxPrimeFac_of_one_lt hn1
    have hqodd : 3 ≤ q := by
      have hq2ne : q ≠ 2 := by
        intro hq2
        have hqdvd : q ∣ Fintype.card H := Nat.minFac_dvd _
        rw [hq2] at hqdvd
        exact hodd hqdvd
      have hq2le : 2 ≤ q := hqprime.two_le
      omega
    have hpG : p ∣ Nat.card H := by
      have h : (Fintype.card H).maxPrimeFac ∣ Fintype.card H := Nat.maxPrimeFac_dvd
      repeat rw [Nat.card_eq_fintype_card]
      exact h
    have hpGF : p ∣ Fintype.card H := by
      repeat rw [Nat.card_eq_fintype_card] at hpG
      exact hpG
    have hpodd : Odd p := hpprime.odd_of_ne_two (by
      intro hp2val
      rw [hp2val] at hpGF
      exact hodd hpGF)
    have hqlep : q ≤ p := by
      have hqdvd : q ∣ Fintype.card H := Nat.minFac_dvd _
      exact Nat.le_maxPrimeFac (by omega : Fintype.card H ≠ 0) hqprime hqdvd
    -- the strict comparison in product form
    have hpsiCpos : (0 : ℚ) < psiC (Fintype.card H) := by
      exact_mod_cast psiC_pos Fintype.card_ne_zero
    have hcontraprod : hlmF (q:ℚ) * (psiC (Fintype.card H) : ℚ) < psi H := by
      have hratio : psiRatio H = (psi H : ℚ) / psiC (Fintype.card H) := rfl
      rw [hratio] at hcontra
      have hcontra' : hlmF (q:ℚ) < (psi H : ℚ) / psiC (Fintype.card H) := hcontra
      exact (lt_div_iff₀ hpsiCpos).mp hcontra'
    -- averaging
    obtain ⟨x, hxidx⟩ := hlm_step2_averaging (G := H) (n := Fintype.card H) (q := q) (p := p) rfl rfl rfl hn1 hqodd hqlep hcontra
    by_cases hcase : p = q
    · -- prime power case
      have hpp : ∀ r : ℕ, r.Prime → r ∣ Fintype.card H → r = q := by
        intro r hr hrdvd
        have hle : r ≤ p := Nat.le_maxPrimeFac (by omega : Fintype.card H ≠ 0) hr hrdvd
        have hge : q ≤ r := by
          have := Nat.minFac_le_of_dvd hr.two_le hrdvd
          exact this
        omega
      rw [hcase] at hxidx
      exact hnot (hlm_primepower_case hqprime hqodd hnc hn1 rfl hpp x hxidx)
    · -- large prime case
      have hqp : q < p := by
        have hqlep' := hqlep
        omega
      have hp2 : q + 2 ≤ p := hlm_odd_primes_gap hqprime hpprime hqodd hpodd hqp
      have hpbound : p - 1 < bound := by
        have hpbd : p ≤ bound := hbound p hpprime hpGF
        omega
      have iharg : ∀ {K : Type u} [Group K] [Fintype K], ¬ IsCyclic K → ¬ 2 ∣ Fintype.card K →
          (∀ r : ℕ, r.Prime → r ∣ Fintype.card K → r ≤ p - 1) →
          psiRatio K ≤ hlmF ((Fintype.card K).minFac : ℚ) := by
        intro K hGK hFK hncK hoddK hbK
        exact ihstrong (p - 1) hpbound hncK hoddK hbK
      obtain ⟨P, F, hPnorm, hPcyc, hFcyc, hcomp⟩ := hlm_quotient_cyclic_of_large_prime
        hqprime hqodd hpprime hnc hn1 hodd rfl rfl hp2 hcontraprod iharg x hxidx
      haveI := hPnorm
      haveI := hPcyc
      haveI := hFcyc
      exact hlm_semidirect_case_false hqprime hqodd hpprime hnc hn1 rfl hp2 hpG hcontra P F hcomp

/-- The odd-order Herzog–Longobardi–Maj second-maximal inequality
(`Thm9StatementOdd`), proved: for every non-cyclic group `H` of odd order,
`psiRatio H ≤ hlmF q` where `q` is the least prime divisor of `|H|`.

This is Herzog–Longobardi–Maj [4] (arXiv:1901.09662), Theorem 4 — the
inequality half, restated in [5] as Theorem 9 — scoped to odd-order groups;
the `q = 2` case passes through the unformalized `7/11` theorem of the 2018
paper and is not part of this statement, and neither is the equality
classification (Proposition 7 of [4]).  The theorem is **unconditional**: it
has no premises beyond those displayed in `Thm9StatementOdd`, and its proof
uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`,
assembled by strong induction on a bound for the largest prime divisor (the
cardinality itself). -/
theorem thm9StatementOdd_proved : Thm9StatementOdd := by
  intro H hGrp hFin hnc hodd
  exact hlm_thm9odd_aux (Fintype.card H) hnc hodd (fun r hr hrdvd => by
    exact Nat.le_of_dvd Fintype.card_pos hrdvd)


end PsiQ2
