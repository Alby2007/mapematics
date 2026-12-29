import PsiQ2.General.HLMArithmetic
import PsiQ2.General.SylowSmallIndex
import Mathlib.Tactic.FieldSimp

/-!
# The prime-power case of the HLM second-maximal bound

Step 3 of Herzog–Longobardi–Maj [4] (arXiv:1901.09662), Proposition 6, scoped
to odd `q`: a non-cyclic `q`-group possessing a cyclic subgroup of index
exactly `q` satisfies `psiRatio G ≤ hlmF q`.  The proof is the paper's coset
count (`docs/gt_dependencies.md` §2.4, Step 3): inside `zpowers x` the orders
sum to `psi (zpowers x) = psiC (q^(a−1))`, outside every element has order at
most `q^(a−1)` since the group is non-cyclic, and the comparison with
`hlmF q · psiC (q^a)` is the exact rational identity verified against the
Step-3 certificate of `HLMArithmetic`.  The contradiction architecture that
produces the index-`q` element is upstream, in the descent assembly.
-/

namespace PsiQ2

open Finset

/-- The `zpowers x` part of the `psi` sum is exactly the `psi` of the cyclic
subgroup itself. -/
lemma sum_filter_zpowers_eq_psi {G : Type*} [Group G] [Fintype G] (x : G) :
    ∑ g ∈ (Finset.univ : Finset G).filter (· ∈ Subgroup.zpowers x), orderOf g =
      psi (Subgroup.zpowers x) := by
  classical
  have hiff : ∀ g : G, g ∈ (Finset.univ : Finset G).filter (· ∈ Subgroup.zpowers x) ↔
      g ∈ Subgroup.zpowers x := by
    intro g
    simp
  rw [Finset.sum_subtype _ hiff]
  dsimp [psi]
  apply Finset.sum_congr rfl
  intro g _
  exact Subgroup.orderOf_coe g

/-- The `zpowers x` fiber of the ambient group has cardinality `orderOf x`. -/
lemma card_filter_zpowers {G : Type*} [Group G] [Fintype G] (x : G) :
    ((Finset.univ : Finset G).filter (· ∈ Subgroup.zpowers x)).card = orderOf x := by
  classical
  rw [← Finset.card_subtype]
  have : Finset.subtype (· ∈ Subgroup.zpowers x) Finset.univ =
      (Finset.univ : Finset (Subgroup.zpowers x)) := by
    ext y
    simp
  rw [this, Finset.card_univ, Fintype.card_zpowers]

/-- In a non-cyclic `q`-group of order `q^a`, no element attains the maximal
order `q^a`, so every order is at most `q^(a−1)`. -/
lemma orderOf_le_primepow_pred_of_not_isCyclic {G : Type*} [Group G] [Fintype G]
    {q a : ℕ} (hq : q.Prime) (hcard : Fintype.card G = q ^ a) (hnc : ¬ IsCyclic G)
    (g : G) : orderOf g ≤ q ^ (a - 1) := by
  classical
  have hdvd : orderOf g ∣ q ^ a := hcard ▸ orderOf_dvd_card
  obtain ⟨b, hb_le, hb⟩ := (Nat.dvd_prime_pow hq).mp hdvd
  rw [hb]
  by_cases hba : b = a
  · have hgen : orderOf g = Fintype.card G := by rw [hb, hba, hcard]
    have hgen' : orderOf g = Nat.card G := by
      rw [Nat.card_eq_fintype_card]
      exact hgen
    exact absurd (isCyclic_of_orderOf_eq_card g hgen') hnc
  · have hbam1 : b ≤ a - 1 := by omega
    exact Nat.pow_le_pow_right hq.pos hbam1

/-- The coset-count bound of [4] Step 3: a non-cyclic `q`-group with a cyclic
subgroup of index exactly `q` has `psi` bounded by the exact cyclic part plus
the non-generators' contribution. -/
lemma psi_primepow_le_of_index_eq {G : Type*} [Group G] [Fintype G]
    {q a : ℕ} (hq : q.Prime) (hcard : Fintype.card G = q ^ a) (hnc : ¬ IsCyclic G)
    (x : G) (hx : (Subgroup.zpowers x).index = q) :
    psi G ≤ psiC (q ^ (a - 1)) + (q ^ a - q ^ (a - 1)) * q ^ (a - 1) := by
  classical
  -- orderOf x · index = card, so orderOf x = q^(a−1)
  have hmul : orderOf x * (Subgroup.zpowers x).index = Fintype.card G := by
    have hnat := Subgroup.card_mul_index (Subgroup.zpowers x)
    repeat rw [Nat.card_eq_fintype_card] at hnat
    rw [Fintype.card_zpowers] at hnat
    exact hnat
  rw [hx, hcard] at hmul
  have hqpos : 0 < q := hq.pos
  have ha1 : 1 ≤ a := by
    by_contra ha0
    have : a = 0 := by omega
    subst this
    simp at hmul
    linarith [hq.two_le]
  have hordx : orderOf x = q ^ (a - 1) := by
    have h1 : q ^ (a - 1) * q = q ^ a := by
      rw [← pow_succ]
      congr 1
      omega
    have h2 : orderOf x * q = q ^ (a - 1) * q := hmul.trans h1.symm
    exact Nat.eq_of_mul_eq_mul_right hqpos h2
  -- the sum split
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G)
    (· ∈ Subgroup.zpowers x) (fun g => orderOf g)
  -- inside part exact
  have hinside : ∑ g ∈ univ.filter (· ∈ Subgroup.zpowers x), orderOf g = psiC (q ^ (a - 1)) := by
    rw [sum_filter_zpowers_eq_psi]
    have hcyc : psi (Subgroup.zpowers x) = psiC (Fintype.card (Subgroup.zpowers x)) :=
      psi_of_cyclic _
    rw [hcyc, Fintype.card_zpowers, hordx]
  -- outside part bounded
  have hbound : ∀ g : G, orderOf g ≤ q ^ (a - 1) :=
    fun g => orderOf_le_primepow_pred_of_not_isCyclic hq hcard hnc g
  have houtcard : (univ.filter (· ∉ Subgroup.zpowers x)).card = q ^ a - q ^ (a - 1) := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
      (· ∈ Subgroup.zpowers x)
    rw [Finset.card_univ, hcard, card_filter_zpowers, hordx] at hsum
    omega
  have houtle : ∑ g ∈ univ.filter (· ∉ Subgroup.zpowers x), orderOf g ≤
      (q ^ a - q ^ (a - 1)) * q ^ (a - 1) := by
    calc ∑ g ∈ univ.filter (· ∉ Subgroup.zpowers x), orderOf g
        ≤ ∑ g ∈ univ.filter (· ∉ Subgroup.zpowers x), q ^ (a - 1) := by
          apply Finset.sum_le_sum
          intro g _
          exact hbound g
      _ = (univ.filter (· ∉ Subgroup.zpowers x)).card * q ^ (a - 1) := by
          rw [Finset.sum_const]
          exact nsmul_eq_mul _ _
      _ = (q ^ a - q ^ (a - 1)) * q ^ (a - 1) := by rw [houtcard]
  dsimp [psi]
  rw [← hsplit, hinside]
  exact Nat.add_le_add_left houtle _


/-- The rational closed form of `psiC` at a prime power.  The same statement
exists as `psiC_prime_pow_rat` in `Parametric/SophieGermain.lean` (frozen at
Brief 23); this is the `General`-layer copy, since `General` cannot import the
parametric layer. -/
lemma psiC_prime_pow_rat_closed {q : ℕ} (hq : q.Prime) (k : ℕ) :
    (psiC (q ^ k) : ℚ) = ((q : ℚ) ^ (2 * k + 1) + 1) / (q + 1) := by
  have h := psiC_prime_pow hq k
  have hQ : ((q : ℚ) + 1) * (psiC (q ^ k) : ℚ) = (q : ℚ) ^ (2 * k + 1) + 1 := by
    have hcast : (((q + 1) * psiC (q ^ k) : ℕ) : ℚ) = ((q ^ (2 * k + 1) + 1 : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at hcast
    linarith [hcast]
  have hq1 : (q : ℚ) + 1 ≠ 0 := by
    have : (0 : ℚ) < q := by exact_mod_cast hq.pos
    positivity
  exact (eq_div_iff_mul_eq hq1).mpr (by linarith [hQ])

/-- The exact algebraic identity behind the prime-power coset count, in
rational form: the count equals the certificate's left-hand side. -/
lemma hlm_primepower_count_eq {q a : ℕ} (hq : q.Prime) (ha : 1 ≤ a) :
    (psiC (q ^ (a - 1)) : ℚ) + (((q ^ a - q ^ (a - 1)) * q ^ (a - 1) : ℕ) : ℚ) =
      (q ^ 2 + q - 1 : ℚ) / (q ^ 2 * (q + 1)) * ((q : ℚ) ^ a) ^ 2 + 1 / (q + 1) := by
  have hqposN : 0 < q := hq.pos
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hq1 : (q : ℚ) + 1 ≠ 0 := by positivity
  have hqa : (q:ℚ) ^ a = q * (q:ℚ) ^ (a - 1) := by
    have : (q:ℚ) ^ a = (q:ℚ) ^ ((a - 1) + 1) := by
      congr 1
      omega
    rw [this, pow_succ]
    ring
  -- psiC closed form
  have hf1 := psiC_prime_pow_rat_closed hq (a - 1)
  -- power identities
  have hp1 : (q:ℚ) ^ (2 * (a - 1) + 1) = ((q:ℚ) ^ a) ^ 2 / q := by
    have h2a : 2 * (a - 1) + 1 + 1 = 2 * a := by omega
    have hmul : (q:ℚ) ^ (2 * (a - 1) + 1) * q = ((q:ℚ) ^ a) ^ 2 := by
      have e1 : (q:ℚ) ^ (2 * (a - 1) + 1 + 1) = (q:ℚ) ^ (2 * (a - 1) + 1) * q := by
        rw [pow_add (q:ℚ) (2 * (a - 1) + 1) 1, pow_one]
      have e2 : (q:ℚ) ^ (2 * a) = ((q:ℚ) ^ a) ^ 2 := by
        have hpm := pow_mul (q:ℚ) a 2
        rw [mul_comm a 2] at hpm
        exact hpm
      rw [← e1, h2a, e2]
    rw [← hmul]
    field_simp
  -- the subtraction term cast
  have hle : q ^ (a - 1) ≤ q ^ a := Nat.pow_le_pow_right hqposN (by omega)
  have hsub : (((q ^ a - q ^ (a - 1)) * q ^ (a - 1) : ℕ) : ℚ) =
      (q - 1) / q ^ 2 * ((q:ℚ) ^ a) ^ 2 := by
    have hcast : (((q ^ a - q ^ (a - 1) : ℕ)) : ℚ) = (q:ℚ) ^ a - (q:ℚ) ^ (a - 1) := by
      rw [Nat.cast_sub hle]
      push_cast
      ring
    have hfac : (q:ℚ) ^ a - (q:ℚ) ^ (a - 1) = (q - 1) * (q:ℚ) ^ (a - 1) := by
      rw [hqa]
      ring
    have e0 : (((q ^ a - q ^ (a - 1)) * q ^ (a - 1) : ℕ) : ℚ) =
        (((q ^ a - q ^ (a - 1) : ℕ)) : ℚ) * (q:ℚ) ^ (a - 1) := by
      push_cast
      ring
    calc (((q ^ a - q ^ (a - 1)) * q ^ (a - 1) : ℕ) : ℚ)
        = ((q:ℚ) ^ a - (q:ℚ) ^ (a - 1)) * (q:ℚ) ^ (a - 1) := by
          rw [e0, hcast]
      _ = (q - 1) * (q:ℚ) ^ (a - 1) * (q:ℚ) ^ (a - 1) := by rw [hfac]
      _ = (q - 1) / q ^ 2 * ((q:ℚ) ^ a) ^ 2 := by
          rw [hqa]
          field_simp
  rw [hf1, hp1, hsub]
  field_simp
  ring


/-- The final `psiC` closed-form comparison at `n = q^a`: the certificate's
right-hand factor `(q·n²+1)/(q+1)` is exactly `psiC (q^a)`. -/
lemma hlm_primepower_psiC_eq {q a : ℕ} (hq : q.Prime) :
    (psiC (q ^ a) : ℚ) = ((q:ℚ) * ((q:ℚ) ^ a) ^ 2 + 1) / (q + 1) := by
  rw [psiC_prime_pow_rat_closed hq a]
  have hpow : (q:ℚ) ^ (2 * a + 1) = q * ((q:ℚ) ^ a) ^ 2 := by
    have e1 : (q:ℚ) ^ (2 * a + 1) = (q:ℚ) ^ (2 * a) * q := by
      rw [pow_add (q:ℚ) (2 * a) 1, pow_one]
    have e2 : (q:ℚ) ^ (2 * a) = ((q:ℚ) ^ a) ^ 2 := by
      have hpm := pow_mul (q:ℚ) a 2
      rw [mul_comm a 2] at hpm
      exact hpm
    rw [e1, e2]
    ring
  rw [hpow]

/-- Step 3 of [4] Proposition 6, assembled: a non-cyclic `q`-group (`q` prime,
`3 ≤ q`) possessing a cyclic subgroup of index exactly `q` satisfies the
second-maximal bound.  This is the direct inequality form; the paper's
contradiction architecture supplies the index-`q` element. -/
theorem psiRatio_le_hlmF_of_primepow_index_eq {G : Type*} [Group G] [Fintype G]
    {q a : ℕ} (hq : q.Prime) (hq3 : 3 ≤ q) (hcard : Fintype.card G = q ^ a)
    (hnc : ¬ IsCyclic G) (ha : 2 ≤ a) (x : G) (hx : (Subgroup.zpowers x).index = q) :
    psiRatio G ≤ hlmF (q : ℚ) := by
  have hqposN : 0 < q := hq.pos
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hq3Q : (3 : ℚ) ≤ q := by exact_mod_cast hq3
  -- the nat count bound, cast
  have hcount := psi_primepow_le_of_index_eq hq hcard hnc x hx
  have hcountQ : (psi G : ℚ) ≤
      (psiC (q ^ (a - 1)) : ℚ) + (((q ^ a - q ^ (a - 1)) * q ^ (a - 1) : ℕ) : ℚ) := by
    exact_mod_cast hcount
  -- the exact identity
  have ha1 : 1 ≤ a := by omega
  have heq := hlm_primepower_count_eq hq ha1
  -- exponent comparisons for the certificate
  have h4le2a : 4 ≤ 2 * a := by omega
  have hq4le : (q:ℚ) ^ 4 ≤ ((q:ℚ) ^ a) ^ 2 := by
    have e2 : (q:ℚ) ^ (2 * a) = ((q:ℚ) ^ a) ^ 2 := by
      have hpm := pow_mul (q:ℚ) a 2
      rw [mul_comm a 2] at hpm
      exact hpm
    have hle : (q:ℚ) ^ 4 ≤ (q:ℚ) ^ (2 * a) := by
      apply pow_le_pow_right₀ (by linarith) h4le2a
    rw [e2] at hle
    exact hle
  have hcert := hlm_step3_comparison hq3Q hq4le
  -- rewrite the certificate's right side as hlmF q · psiC (q^a)
  have hfactor : (psiC (q ^ a) : ℚ) = ((q:ℚ) * ((q:ℚ) ^ a) ^ 2 + 1) / (q + 1) :=
    hlm_primepower_psiC_eq hq
  have hflm : hlmF (q:ℚ) = ((q:ℚ) ^ 3 - q + 1) * (q + 1) / (q ^ 5 + 1) := hlmF_factor q
  have hchain : (psi G : ℚ) ≤ hlmF (q:ℚ) * psiC (q ^ a) := by
    rw [hflm, hfactor]
    calc (psi G : ℚ) ≤ (psiC (q ^ (a - 1)) : ℚ) +
            (((q ^ a - q ^ (a - 1)) * q ^ (a - 1) : ℕ) : ℚ) := hcountQ
      _ = (q ^ 2 + q - 1 : ℚ) / (q ^ 2 * (q + 1)) * ((q:ℚ) ^ a) ^ 2 + 1 / (q + 1) := heq
      _ ≤ ((q:ℚ) ^ 3 - q + 1) * (q + 1) / (q ^ 5 + 1) * ((q:ℚ) * ((q:ℚ) ^ a) ^ 2 + 1) / (q + 1) := hcert
      _ = ((q:ℚ) ^ 3 - q + 1) * (q + 1) / (q ^ 5 + 1) * (((q:ℚ) * ((q:ℚ) ^ a) ^ 2 + 1) / (q + 1)) := by ring
  -- convert to the ratio form
  have hcardpos : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  have hpsiCpos : (0 : ℚ) < psiC (Fintype.card G) := by
    exact_mod_cast psiC_pos hcardpos
  have hpsiCpos' : (0 : ℚ) < psiC (q ^ a) := by
    rw [← hcard]
    exact hpsiCpos
  have hchain' : (psi G : ℚ) ≤ hlmF (q:ℚ) * psiC (Fintype.card G) := by
    rw [hcard]
    exact hchain
  dsimp [psiRatio]
  rw [div_le_iff₀ hpsiCpos]
  exact hchain'

end PsiQ2
