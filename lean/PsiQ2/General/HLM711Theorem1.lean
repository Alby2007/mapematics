import PsiQ2.General.HLM711Theorem3
import PsiQ2.General.HLMPrimePower
import Mathlib.GroupTheory.NoncommCoprod

/-!
# Theorem 1 of Herzog–Longobardi–Maj (gt-brief-07, WS5)

The exact `7/11` upper bound: a non-cyclic finite group `G` satisfies
`psiRatio G ≤ 7/11`.  Contradiction induction on the cardinality, cases
on the largest prime divisor `p` of `n = |G|`, following the extraction
(docs/gt_711_extraction.md, section 3.3).  Parity-free throughout.
-/

open PsiQ2

namespace PsiQ2

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

variable {G : Type*} [Group G] [Fintype G]

lemma exists_orderOf_gt_const_mul {n : ℕ} {c : ℚ}
    (hn : Fintype.card G = n) (hgt : c * (n : ℚ) ^ 2 < psi G) :
    ∃ x : G, c * n < orderOf x := by
  by_contra hnot
  have hallq : ∀ x : G, (orderOf x : ℚ) ≤ c * n :=
    fun x => le_of_not_gt (fun h => hnot ⟨x, h⟩)
  have hpsiGsum : (psi G : ℚ) = ∑ x : G, (orderOf x : ℚ) := by
    unfold psi
    rw [Nat.cast_sum]
  have hsumq : (psi G : ℚ) ≤ ∑ _x : G, c * n := by
    rw [hpsiGsum]
    apply Finset.sum_le_sum
    intro x _
    exact hallq x
  have hsumval : ∑ _x : G, c * n = c * (n : ℚ) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : ((Fintype.card G : ℕ) : ℚ) = n := by exact_mod_cast hn
    rw [hc]
    ring
  rw [hsumval] at hsumq
  linarith

theorem hlm711_thm1_opening (hn1 : 1 < Fintype.card G)
    (hhyp : (7 / 11 : ℚ) < psiRatio G) :
    ∃ x : G, (14 / (11 * ((Fintype.card G).maxPrimeFac + 1 : ℚ))) *
      Fintype.card G < orderOf x := by
  classical
  set n := Fintype.card G with hndef
  set q := n.minFac with hqdef
  set p := n.maxPrimeFac with hpdef
  have hpprime : p.Prime := Nat.prime_maxPrimeFac_of_one_lt hn1
  have hppos : (0 : ℚ) < p := by exact_mod_cast hpprime.pos
  have hnpos : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpsiCpos : (0 : ℚ) < psiC n := by
    exact_mod_cast psiC_pos (by omega : n ≠ 0)
  -- step 1: `ψ(G) > (7/11)·ψ(C_n)` in multiplied form
  have hratio : psiRatio G = (psi G : ℚ) / psiC n := rfl
  rw [hratio] at hhyp
  have hmul : (7 / 11 : ℚ) * psiC n < psi G :=
    (lt_div_iff₀ hpsiCpos).mp hhyp
  -- step 2: Lemma 2.9(2) machine-checked — `minFac·n²/(p+1) ≤ ψ(C_n)`
  have hlower := psiC_lower hn1
  rw [← hqdef, ← hpdef] at hlower
  -- step 3: `minFac ≥ 2` uniform weakening
  have hq2 : (2 : ℚ) ≤ q := by
    have hqprime : q.Prime := Nat.minFac_prime (by omega)
    exact_mod_cast hqprime.two_le
  have hn2pos : (0 : ℚ) ≤ (n : ℚ) ^ 2 / (p + 1) := by positivity
  have hstep3 : (2 : ℚ) * ((n : ℚ) ^ 2 / (p + 1)) ≤ psiC n := by
    have hweak : (2 : ℚ) * ((n : ℚ) ^ 2 / (p + 1)) ≤
        q * ((n : ℚ) ^ 2 / (p + 1)) :=
      mul_le_mul_of_nonneg_right hq2 hn2pos
    have hrew : (q : ℚ) * (n : ℚ) ^ 2 / (p + 1) = q * ((n : ℚ) ^ 2 / (p + 1)) := by
      ring
    rw [hrew] at hlower
    linarith [hweak, hlower]
  -- step 4: composite — `ψ(G) > (7/11)·2n²/(p+1) = 14n²/(11(p+1))`
  have hcomp : (14 / (11 * ((p : ℚ) + 1))) * (n : ℚ) ^ 2 < psi G := by
    have h711 : (0 : ℚ) < 7 / 11 := by norm_num
    have h1 : (7 / 11 : ℚ) * ((2 : ℚ) * ((n : ℚ) ^ 2 / (p + 1))) ≤
        (7 / 11) * psiC n :=
      mul_le_mul_of_nonneg_left hstep3 (le_of_lt h711)
    have hrew : (7 / 11 : ℚ) * ((2 : ℚ) * ((n : ℚ) ^ 2 / (p + 1))) =
        (14 / (11 * ((p : ℚ) + 1))) * (n : ℚ) ^ 2 := by
      field_simp
      ring
    rw [hrew] at h1
    linarith [h1, hmul]
  -- step 5: the averaging
  have hnn : Fintype.card G = n := rfl
  obtain ⟨x, hx⟩ := exists_orderOf_gt_const_mul hnn hcomp
  exact ⟨x, hx⟩

lemma index_rat_lt_of_orderOf_gt {n : ℕ} {c : ℚ} (hc : 0 < c) (x : G)
    (hn : Fintype.card G = n)
    (h : c * n < orderOf x) :
    ((Subgroup.zpowers x).index : ℚ) < 1 / c := by
  classical
  have hcardz : Nat.card (Subgroup.zpowers x) = orderOf x := Nat.card_zpowers x
  have hidxmul : Nat.card (Subgroup.zpowers x) * (Subgroup.zpowers x).index = Nat.card G :=
    Subgroup.card_mul_index (Subgroup.zpowers x)
  have hfn : Nat.card G = n := by rw [Nat.card_eq_fintype_card]; exact hn
  rw [hcardz, hfn] at hidxmul
  have hoidx : (orderOf x : ℚ) * (Subgroup.zpowers x).index = n := by
    exact_mod_cast hidxmul
  have hopos : (0 : ℚ) < orderOf x := by exact_mod_cast orderOf_pos x
  have hidxpos : (0 : ℚ) < (Subgroup.zpowers x).index := by
    exact_mod_cast Subgroup.index_pos
  have hnpos : (0 : ℚ) < n := by
    have h2 : (0 : ℚ) < orderOf x * (Subgroup.zpowers x).index := mul_pos hopos hidxpos
    rw [hoidx] at h2
    exact h2
  -- `c·idx·o < o` from `c·n < o` and `n = idx·o`
  have hmul : c * ((Subgroup.zpowers x).index : ℚ) * orderOf x < 1 * orderOf x := by
    have hrew : c * ((Subgroup.zpowers x).index : ℚ) * orderOf x =
        c * (orderOf x * (Subgroup.zpowers x).index) := by ring
    rw [hrew, hoidx, one_mul]
    exact h
  have hcidx : c * (Subgroup.zpowers x).index < 1 :=
    lt_of_mul_lt_mul_right hmul (le_of_lt hopos)
  rw [lt_div_iff₀ hc]
  calc ((Subgroup.zpowers x).index : ℚ) * c = c * (Subgroup.zpowers x).index := by ring
    _ < 1 := hcidx

lemma index_le_two_of_rat_lt_thirtythree_fourteen {k : ℕ}
    (h : (k : ℚ) < 33 / 14) : k ≤ 2 := by
  by_contra hnot
  push Not at hnot
  have h3 : (3 : ℚ) ≤ k := by exact_mod_cast (by omega : 3 ≤ k)
  linarith [h, h3]

lemma index_le_three_of_rat_lt_twentytwo_seven {k : ℕ}
    (h : (k : ℚ) < 22 / 7) : k ≤ 3 := by
  by_contra hnot
  push Not at hnot
  have h4 : (4 : ℚ) ≤ k := by exact_mod_cast (by omega : 4 ≤ k)
  linarith [h, h4]

lemma eleven_mul_succ_div_fourteen_lt {p : ℕ} (hp : 5 ≤ p) :
    (11 : ℚ) * (p + 1) / 14 < p := by
  have hpq : (5 : ℚ) ≤ p := by exact_mod_cast hp
  linarith [hpq]

theorem hlm711_thm1_case_p2 {a : ℕ}
    (hcard : Fintype.card G = 2 ^ a) (hnc : ¬ IsCyclic G)
    (hhyp : (7 / 11 : ℚ) < psiRatio G) : False := by
  classical
  -- basic order facts
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0] at hcard
    simp at hcard
    obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp hcard
    have : Subsingleton G := ⟨fun b c => by rw [hu b, hu c]⟩
    exact hnc isCyclic_of_subsingleton
  have hn1 : 1 < Fintype.card G := by
    rw [hcard]
    exact one_lt_pow₀ (by norm_num : 1 < 2) (by omega)
  -- `maxPrimeFac = 2` for a nontrivial power of 2
  have hmaxp : (Fintype.card G).maxPrimeFac = 2 := by
    rw [hcard, Nat.maxPrimeFac_pow (by omega : a ≠ 0)]
    exact Nat.prime_two.maxPrimeFac_eq_self
  -- step 1: the opening element
  obtain ⟨x, hx⟩ := hlm711_thm1_opening hn1 hhyp
  rw [hmaxp] at hx
  -- step 2: the index bound — `index < 33/14` in the rationals
  have hc : (0 : ℚ) < 14 / (11 * (2 + 1 : ℚ)) := by norm_num
  have hidxrat : ((Subgroup.zpowers x).index : ℚ) < 33 / 14 := by
    have h := index_rat_lt_of_orderOf_gt hc x rfl hx
    have hrew : (1 : ℚ) / (14 / (11 * (2 + 1 : ℚ))) = 33 / 14 := by norm_num
    rw [hrew] at h
    exact h
  have hidxle : (Subgroup.zpowers x).index ≤ 2 :=
    index_le_two_of_rat_lt_thirtythree_fourteen hidxrat
  -- step 3: index `≠ 1` since non-cyclic, hence `= 2`
  have hidxne : (Subgroup.zpowers x).index ≠ 1 := by
    intro h1
    have htop : Subgroup.zpowers x = ⊤ := by
      have h := Subgroup.index_eq_one.mp h1
      exact h
    exact hnc ((isCyclic_iff_exists_zpowers_eq_top).mpr ⟨x, htop⟩)
  have hidxpos : 0 < (Subgroup.zpowers x).index := Subgroup.index_pos
  have hidx2 : (Subgroup.zpowers x).index = 2 := by omega
  -- step 4: the frozen coset-count bound at `q = 2`
  have hcount := psi_primepow_le_of_index_eq (q := 2) (a := a) Nat.prime_two hcard hnc x hidx2
  -- step 5: the opaque-`Y` certificate assembly with `Y = 2^{2a−2}` —
  -- the count evaluates exactly and the comparison reduces to `4 ≤ Y`.
  have hcountQ : (psi G : ℚ) ≤ (psiC (2 ^ (a - 1)) : ℚ) +
      (((2 ^ a - 2 ^ (a - 1)) * 2 ^ (a - 1) : ℕ) : ℚ) := by
    exact_mod_cast hcount
  -- the exponent-alignment facts in the rationals
  have hf1 := psiC_prime_pow_rat_closed Nat.prime_two (a - 1)
  have hf2 := psiC_prime_pow_rat_closed Nat.prime_two a
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have habad : a = 1 := by omega
    rw [habad] at hcard
    have hord2 : Fintype.card G = 2 := by
      rw [hcard]
      norm_num
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact hnc (isCyclic_of_prime_card (α := G) (p := 2) (by
      rw [Nat.card_eq_fintype_card]
      exact hord2))
  -- the key exponent identities: `2(a−1)+1 = 2a−1`, `2a+1 = (2a−2)+3`
  have hpsi1 : (psiC (2 ^ (a - 1)) : ℚ) = ((2 : ℚ) ^ (2 * a - 1) + 1) / 3 := by
    have heq : 2 * (a - 1) + 1 = 2 * a - 1 := by omega
    rw [hf1, heq]
    ring
  have hcount_eval : (((2 ^ a - 2 ^ (a - 1)) * 2 ^ (a - 1) : ℕ) : ℚ) =
      (2 : ℚ) ^ (2 * a - 2) := by
    have hnat : (2 ^ a - 2 ^ (a - 1)) * 2 ^ (a - 1) = 2 ^ (2 * a - 2) := by
      have h1 : 2 ^ a - 2 ^ (a - 1) = 2 ^ (a - 1) := by
        have h2 : 2 ^ a = 2 ^ (a - 1) * 2 := by
          have haeq : a = (a - 1) + 1 := by omega
          conv_lhs => rw [haeq]
          rw [pow_succ]
        omega
      rw [h1, ← pow_add]
      congr 1
      omega
    exact_mod_cast hnat
  have hpsi2 : (psiC (2 ^ a) : ℚ) = ((2 : ℚ) ^ (2 * a + 1) + 1) / 3 := by
    rw [hf2]
    ring
  -- the opaque comparison: set `Y = 2^{2a−2}`, all pieces linear in `Y`
  have hexp1 : (2 : ℚ) ^ (2 * a - 1) = 2 * (2 : ℚ) ^ (2 * a - 2) := by
    have h : 2 * a - 1 = (2 * a - 2) + 1 := by omega
    rw [h, pow_succ]
    ring
  have hexp2 : (2 : ℚ) ^ (2 * a + 1) = 8 * (2 : ℚ) ^ (2 * a - 2) := by
    have h : 2 * a + 1 = (2 * a - 2) + 3 := by omega
    rw [h, pow_add]
    ring
  have hY4 : (4 : ℚ) ≤ (2 : ℚ) ^ (2 * a - 2) := by
    have h1 : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ (2 * a - 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℚ) ^ 2 = 4 := by norm_num
    linarith
  have hcontra : (psi G : ℚ) ≤ (7 / 11 : ℚ) * psiC (2 ^ a) := by
    have hposY : (0 : ℚ) ≤ (2 : ℚ) ^ (2 * a - 2) := by positivity
    rw [hpsi1, hcount_eval] at hcountQ
    rw [hpsi2]
    rw [hexp1] at hcountQ
    rw [hexp2]
    linarith [hcountQ, hY4, hposY]
  -- the multiplied hypothesis form
  have hpsiCpos : (0 : ℚ) < psiC (Fintype.card G) := by
    exact_mod_cast psiC_pos Fintype.card_ne_zero
  have hratio : psiRatio G = (psi G : ℚ) / psiC (Fintype.card G) := rfl
  rw [hratio] at hhyp
  have hmul : (7 / 11 : ℚ) * psiC (Fintype.card G) < psi G :=
    (lt_div_iff₀ hpsiCpos).mp hhyp
  rw [hcard] at hmul
  linarith [hcontra, hmul]

-- P3a.1: the order shape `n = 2^a·3^b` from maxPrimeFac = 3
lemma exists_two_three_pow_of_maxPrimeFac_eq_three {n : ℕ} (hn : 1 < n)
    (hmax : n.maxPrimeFac = 3) (h2 : 2 ∣ n) :
    ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ n = 2 ^ a * 3 ^ b := by
  have hn0 : n ≠ 0 := by omega
  have hsupp : n.primeFactors = {2, 3} := by
    apply le_antisymm
    · intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hle : p ≤ n.maxPrimeFac := Nat.le_maxPrimeFac (by omega) hpp hpd
      rw [hmax] at hle
      have hp2 : 2 ≤ p := hpp.two_le
      interval_cases p
      · exact Finset.mem_insert_self 2 {3}
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self 3))
    · intro p hp
      simp at hp
      rcases hp with rfl | rfl
      · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, by omega⟩
      · have h3d : 3 ∣ n := by
          rw [← hmax]
          exact Nat.maxPrimeFac_dvd
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3d, by omega⟩
  have hprod : n.factorization.prod (· ^ ·) = n :=
    Nat.prod_factorization_pow_eq_self hn0
  have hsupp2 : n.factorization.support = {2, 3} := by
    rw [Nat.support_factorization]
    exact hsupp
  unfold Finsupp.prod at hprod
  rw [hsupp2] at hprod
  rw [Finset.prod_pair (by norm_num : (2:ℕ) ≠ 3)] at hprod
  have h3d : 3 ∣ n := by
    rw [← hmax]
    exact Nat.maxPrimeFac_dvd
  exact ⟨n.factorization 2, n.factorization 3,
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 h2,
    Nat.Prime.factorization_pos_of_dvd Nat.prime_three hn0 h3d,
    hprod.symm⟩

-- P3a.2: proper divisors other than n/2 are at most n/3
lemma div_le_third_of_dvd_ne {n d : ℕ} (hd : d ∣ n) (hdn : d < n)
    (hne : d ≠ n / 2) : d ≤ n / 3 := by
  obtain ⟨k, hk⟩ := hd
  have hn0 : 0 < n := by omega
  have hk2 : 2 ≤ k := by
    by_contra hlt
    interval_cases k
    · simp at hk
      omega
    · rw [mul_one] at hk
      omega
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk2e : k = 2 := by omega
    rw [hk2e] at hk
    have hhalf : n / 2 = d := by omega
    exact hne hhalf.symm
  have h3d : d * 3 ≤ n := by
    rw [hk]
    exact Nat.mul_le_mul_left d hk3
  exact (Nat.le_div_iff_mul_le (by norm_num)).mpr h3d

-- generalized coset-count: inside Subgroup.zpowers x exact, outside bounded
lemma psi_le_psiC_add_cosets {n m B : ℕ} (hcard : Fintype.card G = n)
    (x : G) (hordx : orderOf x = m)
    (hbnd : ∀ g : G, g ∉ Subgroup.zpowers x → orderOf g ≤ B) :
    psi G ≤ psiC m + (n - m) * B := by
  classical
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G)
    (· ∈ Subgroup.zpowers x) (fun g => orderOf g)
  have hinside : ∑ g ∈ Finset.univ.filter (· ∈ Subgroup.zpowers x), orderOf g = psiC m := by
    rw [sum_filter_zpowers_eq_psi]
    have hcyc : psi (Subgroup.zpowers x) = psiC (Fintype.card (Subgroup.zpowers x)) :=
      psi_of_cyclic _
    rw [hcyc, Fintype.card_zpowers, hordx]
  have houtcard : (Finset.univ.filter (· ∉ Subgroup.zpowers x)).card = n - m := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
      (· ∈ Subgroup.zpowers x)
    rw [Finset.card_univ, hcard, card_filter_zpowers, hordx] at hsum
    omega
  have houtle : ∑ g ∈ Finset.univ.filter (· ∉ Subgroup.zpowers x), orderOf g ≤ (n - m) * B := by
    calc ∑ g ∈ Finset.univ.filter (· ∉ Subgroup.zpowers x), orderOf g
        ≤ ∑ _g ∈ Finset.univ.filter (· ∉ Subgroup.zpowers x), B := by
          apply Finset.sum_le_sum
          intro g hg
          exact hbnd g (Finset.mem_filter.mp hg).2
      _ = (Finset.univ.filter (· ∉ Subgroup.zpowers x)).card * B := by
          rw [Finset.sum_const]
          exact nsmul_eq_mul _ _
      _ = (n - m) * B := by rw [houtcard]
  unfold psi
  linarith [hsplit, hinside, houtle]

-- the exponent arithmetic: factorization of 2^a·3^b at 3 is b
lemma factorization_two_pow_mul_three_pow_at_three {a b : ℕ} :
    (2 ^ a * 3 ^ b).factorization 3 = b := by
  have h2a : (2 ^ a) ≠ 0 := by positivity
  have h3b : (3 ^ b) ≠ 0 := by positivity
  rw [Nat.factorization_mul h2a h3b]
  simp only [Finsupp.coe_add, Pi.add_apply]
  have hzero : (2 ^ a).factorization 3 = 0 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply]
    have h23 : (2 : ℕ).factorization 3 = 0 := by
      have h2prime : (2 : ℕ).Prime := Nat.prime_two
      rw [h2prime.factorization]
      exact Finsupp.single_eq_of_ne (by norm_num)
    rw [h23]
    simp
  have hone : (3 ^ b).factorization 3 = b := by
    rw [Nat.factorization_pow, Finsupp.smul_apply]
    have h33 : (3 : ℕ).factorization 3 = 1 := by
      have h3prime : (3 : ℕ).Prime := Nat.prime_three
      rw [h3prime.factorization]
      exact Finsupp.single_eq_same
    rw [h33]
    simp
  rw [hzero, hone]
  simp

-- P3b: the cyclic Sylow-3 inside an index-2 cyclic subgroup
lemma exists_cyclic_sylow_three_le_zpowers {a b : ℕ}
    (hcard : Fintype.card G = 2 ^ a * 3 ^ b) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (x : G) (hord : orderOf x = 2 ^ (a - 1) * 3 ^ b) :
    ∃ P : Sylow 3 G, IsCyclic (P : Subgroup G) ∧ (P : Subgroup G) ≤ Subgroup.zpowers x := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hfinite : Finite G := Fintype.finite inferInstance
  -- the element y = x^(2^(a−1)) has order 3^b
  set y := x ^ (2 ^ (a - 1)) with hydef
  have hordy : orderOf y = 3 ^ b := by
    rw [hydef, orderOf_pow, hord]
    have hgcd : (2 ^ (a - 1) * 3 ^ b).gcd (2 ^ (a - 1)) = 2 ^ (a - 1) := by
      rw [Nat.gcd_comm]
      exact Nat.gcd_eq_left (dvd_mul_right _ _)
    rw [hgcd]
    exact Nat.mul_div_cancel_left (3 ^ b) (pow_pos (by norm_num) _)
  -- H = Subgroup.zpowers y is a 3-subgroup of cardinality 3^b
  have hcardH : Nat.card (Subgroup.zpowers y) = 3 ^ b := by
    rw [Nat.card_zpowers]
    exact hordy
  have hfact3 : (Nat.card G).factorization 3 = b := by
    rw [Nat.card_eq_fintype_card, hcard]
    exact factorization_two_pow_mul_three_pow_at_three
  have hcardHsylow : Nat.card (Subgroup.zpowers y) = 3 ^ (Nat.card G).factorization 3 := by
    rw [hcardH, hfact3]
  exact ⟨Sylow.ofCard (Subgroup.zpowers y) hcardHsylow, by
    rw [Sylow.coe_ofCard]
    exact Subgroup.isCyclic_zpowers y, by
    rw [Sylow.coe_ofCard]
    exact Subgroup.zpowers_le.mpr (pow_mem (Subgroup.mem_zpowers x) _)⟩

-- exact division facts for n = 2^a·3^b
lemma two_pow_three_pow_div_two {a b : ℕ} (ha : 1 ≤ a) :
    (2 ^ a * 3 ^ b) / 2 = 2 ^ (a - 1) * 3 ^ b := by
  have h1 : 2 ^ a = 2 * 2 ^ (a - 1) := by
    have haeq : a = (a - 1) + 1 := by omega
    conv_lhs => rw [haeq]
    rw [pow_succ]
    ring
  calc (2 ^ a * 3 ^ b) / 2 = (2 * (2 ^ (a - 1) * 3 ^ b)) / 2 := by
        rw [h1]
        ring_nf
    _ = 2 ^ (a - 1) * 3 ^ b := Nat.mul_div_cancel_left _ (by norm_num)

lemma two_pow_three_pow_div_three {a b : ℕ} (hb : 1 ≤ b) :
    (2 ^ a * 3 ^ b) / 3 = 2 ^ a * 3 ^ (b - 1) := by
  have h1 : 3 ^ b = 3 * 3 ^ (b - 1) := by
    have hbeq : b = (b - 1) + 1 := by omega
    conv_lhs => rw [hbeq]
    rw [pow_succ]
    ring
  calc (2 ^ a * 3 ^ b) / 3 = (3 * (2 ^ a * 3 ^ (b - 1))) / 3 := by
        rw [h1]
        ring_nf
    _ = 2 ^ a * 3 ^ (b - 1) := Nat.mul_div_cancel_left _ (by norm_num)

-- helper: the subtraction half-identity
lemma two_pow_three_pow_sub_half {a b : ℕ} (ha : 1 ≤ a) :
    2 ^ a * 3 ^ b - 2 ^ (a - 1) * 3 ^ b = 2 ^ (a - 1) * 3 ^ b := by
  have h1 : 2 ^ a * 3 ^ b = 2 * (2 ^ (a - 1) * 3 ^ b) := by
    have haeq : a = (a - 1) + 1 := by omega
    conv_lhs => rw [haeq]
    rw [pow_succ]
    ring
  omega

-- coprimality of the two prime powers
lemma coprime_two_pow_three_pow (a b : ℕ) : (2 ^ a).Coprime (3 ^ b) := by
  have h23 : (2 : ℕ).Coprime 3 := by norm_num
  exact (h23.pow_left a).pow_right b

-- the count-product exponent identity
lemma count_prod_two_three {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (2 ^ (a - 1) * 3 ^ b) * (2 ^ a * 3 ^ (b - 1)) =
      2 ^ (2 * a - 1) * 3 ^ (2 * b - 1) := by
  have e1 : (a - 1) + a = 2 * a - 1 := by omega
  have e2 : b + (b - 1) = 2 * b - 1 := by omega
  calc (2 ^ (a - 1) * 3 ^ b) * (2 ^ a * 3 ^ (b - 1))
      = (2 ^ (a - 1) * 2 ^ a) * (3 ^ b * 3 ^ (b - 1)) := by ring
    _ = 2 ^ ((a - 1) + a) * 3 ^ (b + (b - 1)) := by
        rw [← pow_add 2 (a - 1) a, ← pow_add 3 b (b - 1)]
    _ = 2 ^ (2 * a - 1) * 3 ^ (2 * b - 1) := by rw [e1, e2]

-- the master index-2 arithmetic: the coset-count output is bounded by (7/11)ψC(n)
lemma coset_bound_le_index2 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((psiC ((2 ^ a * 3 ^ b) / 2) + ((2 ^ a * 3 ^ b) - (2 ^ a * 3 ^ b) / 2) *
      ((2 ^ a * 3 ^ b) / 3) : ℕ) : ℚ) ≤ (7 / 11) * (psiC (2 ^ a * 3 ^ b) : ℚ) := by
  have hdiv2 : (2 ^ a * 3 ^ b) / 2 = 2 ^ (a - 1) * 3 ^ b :=
    two_pow_three_pow_div_two ha
  have hdiv3 : (2 ^ a * 3 ^ b) / 3 = 2 ^ a * 3 ^ (b - 1) :=
    two_pow_three_pow_div_three hb
  rw [hdiv2, hdiv3]
  rw [two_pow_three_pow_sub_half ha]
  rw [count_prod_two_three ha hb]
  -- split psiC multiplicatively on both sides
  have hcop1 : (2 ^ (a - 1)).Coprime (3 ^ b) := coprime_two_pow_three_pow _ _
  have hcop2 : (2 ^ a).Coprime (3 ^ b) := coprime_two_pow_three_pow _ _
  rw [psiC_mul_coprime hcop1, psiC_mul_coprime hcop2]
  -- push the casts through
  push_cast
  -- closed forms
  rw [psiC_prime_pow_rat_closed Nat.prime_two (a - 1)]
  rw [psiC_prime_pow_rat_closed Nat.prime_two a]
  rw [psiC_prime_pow_rat_closed Nat.prime_three b]
  push_cast
  -- the X, Y opaque parametrization
  set X := (2 : ℚ) ^ (2 * a) with hXdef
  set Y := (3 : ℚ) ^ (2 * b) with hYdef
  -- exponent conversions into X, Y
  have hexp1 : (2 : ℚ) ^ (2 * (a - 1) + 1) = X / 2 := by
    have h1 : 2 * (a - 1) + 1 = 2 * a - 1 := by omega
    rw [h1]
    have h2 : X / 2 = (2 : ℚ) ^ (2 * a - 1) := by
      rw [hXdef]
      have h3 : 2 * a = (2 * a - 1) + 1 := by omega
      conv_lhs => rw [h3]
      rw [pow_succ]
      ring
    rw [h2]
  have hexp2 : (2 : ℚ) ^ (2 * a + 1) = 2 * X := by
    rw [pow_succ, hXdef]
    ring
  have hexp3 : (3 : ℚ) ^ (2 * b + 1) = 3 * Y := by
    rw [pow_succ, hYdef]
    ring
  have hexp4 : (2 : ℚ) ^ (2 * a - 1) * (3 : ℚ) ^ (2 * b - 1) = X * Y / 6 := by
    have h1 : (2 : ℚ) ^ (2 * a - 1) = X / 2 := by
      rw [← hexp1]
      congr 1
      omega
    have h2 : (3 : ℚ) ^ (2 * b - 1) = Y / 3 := by
      have h3 : Y / 3 = (3 : ℚ) ^ (2 * b - 1) := by
        rw [hYdef]
        have h4 : 2 * b = (2 * b - 1) + 1 := by omega
        conv_lhs => rw [h4]
        rw [pow_succ]
        ring
      rw [h3]
    rw [h1, h2]
    ring
  -- the bounds on X, Y for the certificate
  have hX4 : (4 : ℚ) ≤ X := by
    rw [hXdef]
    have h1 : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ (2 * a) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℚ) ^ 2 = 4 := by norm_num
    linarith
  have hY9 : (9 : ℚ) ≤ Y := by
    rw [hYdef]
    have h1 : (3 : ℚ) ^ 2 ≤ (3 : ℚ) ^ (2 * b) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (3 : ℚ) ^ 2 = 9 := by norm_num
    linarith
  -- assemble: rewrite everything in X, Y and finish with the certificate
  have hcert := cert_p3_index2 hX4 hY9
  rw [hexp1, hexp2, hexp3, hexp4]
  linarith [hcert]

-- n − n/3 for n = 2^a·3^b
lemma two_pow_three_pow_sub_third {a b : ℕ} (hb : 1 ≤ b) :
    2 ^ a * 3 ^ b - 2 ^ a * 3 ^ (b - 1) = 2 * (2 ^ a * 3 ^ (b - 1)) := by
  have h1 : 2 ^ a * 3 ^ b = 3 * (2 ^ a * 3 ^ (b - 1)) := by
    have hbeq : b = (b - 1) + 1 := by omega
    conv_lhs => rw [hbeq]
    rw [pow_succ]
    ring
  omega

-- the count product for subcase B
lemma count_prod_B {a b : ℕ} (hb : 1 ≤ b) :
    (2 * (2 ^ a * 3 ^ (b - 1))) * (2 ^ a * 3 ^ (b - 1)) =
      2 * (2 ^ (2 * a) * 3 ^ (2 * b - 2)) := by
  have e1 : a + a = 2 * a := by omega
  have e2 : (b - 1) + (b - 1) = 2 * b - 2 := by omega
  calc (2 * (2 ^ a * 3 ^ (b - 1))) * (2 ^ a * 3 ^ (b - 1))
      = 2 * ((2 ^ a * 2 ^ a) * (3 ^ (b - 1) * 3 ^ (b - 1))) := by ring
    _ = 2 * (2 ^ (a + a) * 3 ^ ((b - 1) + (b - 1))) := by
        rw [← pow_add 2 a a, ← pow_add 3 (b - 1) (b - 1)]
    _ = 2 * (2 ^ (2 * a) * 3 ^ (2 * b - 2)) := by rw [e1, e2]

-- the master index-3 arithmetic
lemma coset_bound_le_index3 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ((psiC ((2 ^ a * 3 ^ b) / 3) + ((2 ^ a * 3 ^ b) - (2 ^ a * 3 ^ b) / 3) *
      ((2 ^ a * 3 ^ b) / 3) : ℕ) : ℚ) ≤ (7 / 11) * (psiC (2 ^ a * 3 ^ b) : ℚ) := by
  have hdiv3 : (2 ^ a * 3 ^ b) / 3 = 2 ^ a * 3 ^ (b - 1) :=
    two_pow_three_pow_div_three hb
  rw [hdiv3]
  rw [two_pow_three_pow_sub_third hb]
  rw [count_prod_B hb]
  have hcop1 : (2 ^ a).Coprime (3 ^ (b - 1)) := coprime_two_pow_three_pow _ _
  have hcop2 : (2 ^ a).Coprime (3 ^ b) := coprime_two_pow_three_pow _ _
  rw [psiC_mul_coprime hcop1, psiC_mul_coprime hcop2]
  push_cast
  rw [psiC_prime_pow_rat_closed Nat.prime_two a]
  rw [psiC_prime_pow_rat_closed Nat.prime_three (b - 1)]
  rw [psiC_prime_pow_rat_closed Nat.prime_three b]
  push_cast
  set X := (2 : ℚ) ^ (2 * a) with hXdef
  set Y := (3 : ℚ) ^ (2 * b) with hYdef
  have hexp2 : (2 : ℚ) ^ (2 * a + 1) = 2 * X := by
    rw [pow_succ, hXdef]
    ring
  have hexp3 : (3 : ℚ) ^ (2 * b + 1) = 3 * Y := by
    rw [pow_succ, hYdef]
    ring
  have hexp5 : (3 : ℚ) ^ (2 * (b - 1) + 1) = Y / 3 := by
    have h1 : 2 * (b - 1) + 1 = 2 * b - 1 := by omega
    rw [h1]
    have h2 : Y / 3 = (3 : ℚ) ^ (2 * b - 1) := by
      rw [hYdef]
      have h3 : 2 * b = (2 * b - 1) + 1 := by omega
      conv_lhs => rw [h3]
      rw [pow_succ]
      ring
    rw [h2]
  have hexp4 : (2 : ℚ) ^ (2 * a) * (3 : ℚ) ^ (2 * b - 2) = X * Y / 9 := by
    have h2 : (3 : ℚ) ^ (2 * b - 2) = Y / 9 := by
      have h2' : Y / 9 = (3 : ℚ) ^ (2 * b - 2) := by
        rw [hYdef]
        have h3 : 2 * b = (2 * b - 2) + 2 := by omega
        conv_lhs => rw [h3]
        rw [pow_add]
        ring
      rw [h2']
    rw [← hXdef, h2]
    ring
  have hX4 : (4 : ℚ) ≤ X := by
    rw [hXdef]
    have h1 : (2 : ℚ) ^ 2 ≤ (2 : ℚ) ^ (2 * a) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℚ) ^ 2 = 4 := by norm_num
    linarith
  have hY9 : (9 : ℚ) ≤ Y := by
    rw [hYdef]
    have h1 : (3 : ℚ) ^ 2 ≤ (3 : ℚ) ^ (2 * b) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (3 : ℚ) ^ 2 = 9 := by norm_num
    linarith
  have hcert := cert_p3_index3 hX4 hY9
  rw [hexp2, hexp3, hexp5, hexp4]
  linarith [hcert]

-- the psiRatio opening conversion, packaged
lemma seven_elevenths_mul_psiC_lt_psi (hhyp : (7 / 11 : ℚ) < psiRatio G)
    (hn1 : 1 < Fintype.card G) :
    (7 / 11 : ℚ) * psiC (Fintype.card G) < psi G := by
  have hpsiCpos : (0 : ℚ) < psiC (Fintype.card G) := by
    exact_mod_cast psiC_pos (by omega : Fintype.card G ≠ 0)
  have hratio : psiRatio G = (psi G : ℚ) / psiC (Fintype.card G) := rfl
  rw [hratio] at hhyp
  exact (lt_div_iff₀ hpsiCpos).mp hhyp

-- placeholder test of the chain shape: count → cast → certificate → contradiction
theorem thm1_p3_subcaseA2 {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcard : Fintype.card G = 2 ^ a * 3 ^ b) (hnc : ¬ IsCyclic G)
    (x : G) (hordx : orderOf x = (2 ^ a * 3 ^ b) / 2)
    (hout : ∀ g : G, g ∉ Subgroup.zpowers x → orderOf g ≤ (2 ^ a * 3 ^ b) / 3)
    (hhyp : (7 / 11 : ℚ) < psiRatio G) : False := by
  have hn1 : 1 < Fintype.card G := by
    rw [hcard]
    have : 2 ^ 1 * 3 ^ 1 ≤ 2 ^ a * 3 ^ b := by
      apply Nat.mul_le_mul
      · exact Nat.pow_le_pow_right (by norm_num) ha
      · exact Nat.pow_le_pow_right (by norm_num) hb
    norm_num at this
    linarith
  have hmul : (7 / 11 : ℚ) * psiC (Fintype.card G) < psi G :=
    seven_elevenths_mul_psiC_lt_psi hhyp hn1
  have hcount := psi_le_psiC_add_cosets hcard x hordx hout
  have hcast : (psi G : ℚ) ≤
      ((psiC ((2 ^ a * 3 ^ b) / 2) + ((2 ^ a * 3 ^ b) - (2 ^ a * 3 ^ b) / 2) *
        ((2 ^ a * 3 ^ b) / 3) : ℕ) : ℚ) := by
    exact_mod_cast hcount
  have hcert := coset_bound_le_index2 ha hb
  rw [hcard] at hmul
  linarith [hcast, hcert, hmul]

theorem thm1_p3_subcaseB {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcard : Fintype.card G = 2 ^ a * 3 ^ b) (hnc : ¬ IsCyclic G)
    (x : G) (hordx : orderOf x = (2 ^ a * 3 ^ b) / 3)
    (hout : ∀ g : G, g ∉ Subgroup.zpowers x → orderOf g ≤ (2 ^ a * 3 ^ b) / 3)
    (hhyp : (7 / 11 : ℚ) < psiRatio G) : False := by
  have hn1 : 1 < Fintype.card G := by
    rw [hcard]
    have : 2 ^ 1 * 3 ^ 1 ≤ 2 ^ a * 3 ^ b := by
      apply Nat.mul_le_mul
      · exact Nat.pow_le_pow_right (by norm_num) ha
      · exact Nat.pow_le_pow_right (by norm_num) hb
    norm_num at this
    linarith
  have hmul : (7 / 11 : ℚ) * psiC (Fintype.card G) < psi G :=
    seven_elevenths_mul_psiC_lt_psi hhyp hn1
  have hcount := psi_le_psiC_add_cosets hcard x hordx hout
  have hcast : (psi G : ℚ) ≤
      ((psiC ((2 ^ a * 3 ^ b) / 3) + ((2 ^ a * 3 ^ b) - (2 ^ a * 3 ^ b) / 3) *
        ((2 ^ a * 3 ^ b) / 3) : ℕ) : ℚ) := by
    exact_mod_cast hcount
  have hcert := coset_bound_le_index3 ha hb
  rw [hcard] at hmul
  linarith [hcast, hcert, hmul]


/-- Elements of `zpowers x` commute with `x` — the elementary input to the
product-branch centrality argument. -/
lemma zpowers_commute_self (x : G) {p : G} (hp : p ∈ Subgroup.zpowers x) :
    Commute p x := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hp
  exact Commute.zpow_self x k

/-- If `orderOf x = n/2` where `n = |G|` is even, the cyclic subgroup has
index exactly `2`. -/
lemma zpowers_index_eq_two_of_orderOf_half (x : G) {n : ℕ}
    (hcard : Fintype.card G = n) (hn2 : 2 ∣ n)
    (hord : orderOf x = n / 2) : (Subgroup.zpowers x).index = 2 := by
  have hcm := Subgroup.card_mul_index (Subgroup.zpowers x)
  rw [Nat.card_zpowers, hord, Nat.card_eq_fintype_card (α := G), hcard] at hcm
  have h2n : 2 * (n / 2) = n := Nat.mul_div_cancel' hn2
  have hpos : 0 < n / 2 := by
    have hnpos : 0 < n := by
      rw [← hcard]
      exact Fintype.card_pos
    omega
  have key : (n / 2) * (Subgroup.zpowers x).index = (n / 2) * 2 :=
    (hcm.trans h2n.symm).trans (mul_comm 2 (n / 2))
  exact mul_left_cancel₀ (ne_of_gt hpos) key

/-- An index-2 cyclic subgroup is maximal: adjoining any outside element
generates the whole group. -/
lemma zpowers_sup_eq_top_of_index_two (x y : G)
    (hidx : (Subgroup.zpowers x).index = 2) (hyx : y ∉ Subgroup.zpowers x) :
    Subgroup.zpowers x ⊔ Subgroup.zpowers y = ⊤ := by
  have hymem : y ∈ Subgroup.zpowers x ⊔ Subgroup.zpowers y :=
    Subgroup.mem_sup_right (Subgroup.mem_zpowers y)
  have hlt : Subgroup.zpowers x < Subgroup.zpowers x ⊔ Subgroup.zpowers y := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro h
    exact hyx (h.ge hymem)
  have hstrict : (Subgroup.zpowers x ⊔ Subgroup.zpowers y).index < (Subgroup.zpowers x).index :=
    Subgroup.index_strictAnti hlt
  rw [hidx] at hstrict
  have hpos : 0 < (Subgroup.zpowers x ⊔ Subgroup.zpowers y).index := Subgroup.index_pos
  have h1 : (Subgroup.zpowers x ⊔ Subgroup.zpowers y).index = 1 := by omega
  exact Subgroup.index_eq_one.mp h1

/-- If `p` commutes with both `x` and `y`, and `x, y` generate `G`, then `p`
commutes with every element of `G` — via the centralizer subgroup, avoiding
explicit closure induction. -/
lemma commute_all_of_commute_gen (x y : G)
    (hgen : Subgroup.zpowers x ⊔ Subgroup.zpowers y = ⊤) (p : G)
    (hx : Commute p x) (hy : Commute p y) :
    ∀ g : G, Commute p g := by
  intro g
  have hxmem : x ∈ Subgroup.centralizer {p} := by
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    rw [hh]
    exact hx.eq
  have hymem : y ∈ Subgroup.centralizer {p} := by
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    rw [hh]
    exact hy.eq
  have hle1 : Subgroup.zpowers x ≤ Subgroup.centralizer {p} :=
    Subgroup.zpowers_le.mpr hxmem
  have hle2 : Subgroup.zpowers y ≤ Subgroup.centralizer {p} :=
    Subgroup.zpowers_le.mpr hymem
  have hsup : Subgroup.zpowers x ⊔ Subgroup.zpowers y ≤ Subgroup.centralizer {p} :=
    sup_le hle1 hle2
  rw [hgen] at hsup
  have hgin : g ∈ Subgroup.centralizer {p} := hsup (Subgroup.mem_top g)
  rw [Subgroup.mem_centralizer_iff] at hgin
  exact hgin p (Set.mem_singleton p)

/-- Internal direct product recognition: elementwise-commuting subgroups of
coprime order whose cardinalities multiply to `|G|` yield a multiplicative
equivalence `P × Q ≃* G`. -/
lemma mulEquiv_prod_of_coprime_central (P Q : Subgroup G)
    (hcomm : ∀ (p : P) (q : Q), Commute (p : G) (q : G))
    (hcop : (Nat.card P).Coprime (Nat.card Q))
    (hcard : Nat.card P * Nat.card Q = Nat.card G) :
    Nonempty ((P × Q) ≃* G) := by
  classical
  have hPQdisj : Disjoint P Q := Subgroup.disjoint_of_coprime_natCard hcop
  have hcomm' : ∀ (m : P) (n : Q), Commute (P.subtype m) (Q.subtype n) := hcomm
  let φ := MonoidHom.noncommCoprod P.subtype Q.subtype hcomm'
  have hinj : Function.Injective φ := by
    show Function.Injective (P.subtype.noncommCoprod Q.subtype hcomm')
    rw [MonoidHom.noncommCoprod_injective]
    refine ⟨fun a b h => Subtype.ext h, fun a b h => Subtype.ext h, ?_⟩
    rwa [P.range_subtype, Q.range_subtype]
  have hsurj : Function.Surjective φ := by
    have hfin : Fintype.card (P × Q) = Fintype.card G := by
      rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← Nat.card_eq_fintype_card]
      exact hcard
    exact (Finite.injective_iff_surjective_of_equiv (Fintype.equivOfCardEq hfin)).mp hinj
  exact ⟨MulEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩


-- factorization of 2^a·3^b at 2 is a (mirror of the at_three lemma)
lemma factorization_two_pow_mul_three_pow_at_two {a b : ℕ} :
    (2 ^ a * 3 ^ b).factorization 2 = a := by
  have h2a : (2 ^ a) ≠ 0 := by positivity
  have h3b : (3 ^ b) ≠ 0 := by positivity
  rw [Nat.factorization_mul h2a h3b]
  simp only [Finsupp.coe_add, Pi.add_apply]
  have hzero : (3 ^ b).factorization 2 = 0 := by
    rw [Nat.factorization_pow, Finsupp.smul_apply]
    have h32 : (3 : ℕ).factorization 2 = 0 := by
      rw [Nat.prime_three.factorization]
      simp
    rw [h32, smul_zero]
  rw [hzero, add_zero]
  rw [Nat.factorization_pow, Finsupp.smul_apply]
  rw [Nat.prime_two.factorization]
  simp

/-- `psiRatio` is invariant under isomorphism (local copy, avoiding the heavy
HLMPropositionE import chain). -/
theorem psiRatio_mulEquiv_local {G H : Type*} [Group G] [Fintype G] [Group H] [Fintype H]
    (e : G ≃* H) : psiRatio G = psiRatio H := by
  have hpsi := psi_mulEquiv e
  have hcardeq : Fintype.card G = Fintype.card H := Fintype.card_congr e.toEquiv
  simp only [psiRatio]
  rw [hpsi, hcardeq]

/-- The product branch of the `p = 3`, index-2 subcase. -/
theorem thm1_p3_product_branch {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcard : Fintype.card G = 2 ^ a * 3 ^ b) (hnc : ¬ IsCyclic G)
    (x y : G) (hordx : orderOf x = (2 ^ a * 3 ^ b) / 2)
    (hordy : orderOf y = (2 ^ a * 3 ^ b) / 2) (hyx : y ∉ Subgroup.zpowers x)
    (hhyp : (7 / 11 : ℚ) < psiRatio G) : False := by
  classical
  have hn2 : 2 ∣ 2 ^ a * 3 ^ b := by
    have hd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega : a ≠ 0)
    exact hd.mul_right _
  have hidx : (Subgroup.zpowers x).index = 2 :=
    zpowers_index_eq_two_of_orderOf_half x hcard hn2 hordx
  have hhalf : (2 ^ a * 3 ^ b) / 2 = 2 ^ (a - 1) * 3 ^ b := two_pow_three_pow_div_two ha
  rw [hhalf] at hordx hordy
  obtain ⟨Px, hPxcyc, hPxle⟩ := exists_cyclic_sylow_three_le_zpowers hcard ha hb x hordx
  obtain ⟨Py, hPycyc, hPyle⟩ := exists_cyclic_sylow_three_le_zpowers hcard ha hb y hordy
  have hPnorm : Px.Normal :=
    sylow_normal_of_index_le_two Nat.prime_three (by norm_num) x (by rw [hidx]) Px hPxle
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Finite (Sylow 3 G) := Fintype.finite inferInstance
  letI := Sylow.unique_of_normal Px hPnorm
  have hPeq : Py = Px := Subsingleton.elim Py Px
  rw [hPeq] at hPyle
  have hcommx : ∀ p ∈ (Px : Subgroup G), Commute p x := fun p hp =>
    zpowers_commute_self x (hPxle hp)
  have hcommy : ∀ p ∈ (Px : Subgroup G), Commute p y := fun p hp =>
    zpowers_commute_self y (hPyle hp)
  have hgen : Subgroup.zpowers x ⊔ Subgroup.zpowers y = ⊤ :=
    zpowers_sup_eq_top_of_index_two x y hidx hyx
  have hcent : ∀ p ∈ (Px : Subgroup G), ∀ g : G, Commute p g := fun p hp g =>
    commute_all_of_commute_gen x y hgen p (hcommx p hp) (hcommy p hp) g
  -- cardinalities of the Sylow subgroups
  have hcardGnat : Nat.card G = 2 ^ a * 3 ^ b := by
    rw [Nat.card_eq_fintype_card]; exact hcard
  have hcardP : Nat.card (Px : Subgroup G) = 3 ^ b := by
    have hsyl := Sylow.card_eq_multiplicity (p := 3) Px
    rw [hcardGnat, factorization_two_pow_mul_three_pow_at_three] at hsyl
    exact hsyl
  have hcardQ : ∀ Q : Sylow 2 G, Nat.card (Q : Subgroup G) = 2 ^ a := by
    intro Q
    have hsyl := Sylow.card_eq_multiplicity (p := 2) Q
    rw [hcardGnat, factorization_two_pow_mul_three_pow_at_two] at hsyl
    exact hsyl
  -- pick a Sylow-2 subgroup
  obtain ⟨Q⟩ := (inferInstance : Nonempty (Sylow 2 G))
  have hcardQ' : Nat.card (Q : Subgroup G) = 2 ^ a := hcardQ Q
  -- the coprod data
  have hcomm : ∀ (p : ↥(Px : Subgroup G)) (q : ↥(Q : Subgroup G)),
      Commute (p : G) (q : G) := by
    intro p q
    exact hcent p p.2 q
  have hcop : (Nat.card (Px : Subgroup G)).Coprime (Nat.card (Q : Subgroup G)) := by
    rw [hcardP, hcardQ']
    exact Nat.Coprime.symm (coprime_two_pow_three_pow a b)
  have hcardprod : Nat.card (Px : Subgroup G) * Nat.card (Q : Subgroup G) = Nat.card G := by
    rw [hcardP, hcardQ', hcardGnat, mul_comm]
  obtain ⟨e⟩ := mulEquiv_prod_of_coprime_central (Px : Subgroup G) (Q : Subgroup G)
    hcomm hcop hcardprod
  -- Q is non-cyclic: otherwise P × Q is cyclic, hence G is cyclic
  have hQnc : ¬ IsCyclic (Q : Subgroup G) := by
    intro hQc
    have hcopPQ : (Nat.card (Px : Subgroup G)).Coprime (Nat.card (Q : Subgroup G)) := hcop
    have hprodcyc : IsCyclic (↥(Px : Subgroup G) × ↥(Q : Subgroup G)) :=
      (Group.isCyclic_prod_iff).mpr ⟨hPxcyc, hQc, hcopPQ⟩
    have hGcyc : IsCyclic G := isCyclic_of_surjective e.toMonoidHom e.surjective
    exact hnc hGcyc
  -- psiRatio arithmetic: ratio multiplicativity collapses the branch
  have hQrle : psiRatio (Q : Subgroup G) ≤ 7 / 11 := by
    by_contra hneg
    have hneg' : (7 / 11 : ℚ) < psiRatio ↥(Q : Subgroup G) := lt_of_not_ge hneg
    have hcardQf : Fintype.card (Q : Subgroup G) = 2 ^ a := by
      rw [← Nat.card_eq_fintype_card]; exact hcardQ'
    exact hlm711_thm1_case_p2 hcardQf hQnc hneg'
  have hcopf : (Fintype.card (Px : Subgroup G)).Coprime (Fintype.card (Q : Subgroup G)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact hcop
  have hratioprod : psiRatio G = psiRatio (Px : Subgroup G) * psiRatio (Q : Subgroup G) := by
    rw [← psiRatio_mulEquiv_local e]
    exact psiRatio_prod_of_coprime _ _ hcopf
  have hPratio : psiRatio (Px : Subgroup G) = 1 := psiRatio_of_cyclic _
  rw [hPratio, one_mul] at hratioprod
  rw [hratioprod] at hhyp
  linarith


/-- Index `1` would make `zpowers x = ⊤`, i.e. `G` cyclic. -/
lemma index_ne_one_of_not_isCyclic (x : G) (hnc : ¬ IsCyclic G) :
    (Subgroup.zpowers x).index ≠ 1 := by
  intro h1
  have htop : Subgroup.zpowers x = ⊤ := Subgroup.index_eq_one.mp h1
  exact hnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, htop⟩)

/-- `orderOf x * index = n` — the exact index-order conversion. -/
lemma orderOf_mul_index_eq_card (x : G) {n k : ℕ}
    (hcard : Fintype.card G = n) (hidx : (Subgroup.zpowers x).index = k) :
    orderOf x * k = n := by
  have hcm := Subgroup.card_mul_index (Subgroup.zpowers x)
  rw [Nat.card_zpowers, hidx, Nat.card_eq_fintype_card (α := G), hcard] at hcm
  exact hcm

lemma orderOf_eq_half_of_index_two (x : G) {n : ℕ}
    (hcard : Fintype.card G = n) (hidx : (Subgroup.zpowers x).index = 2) :
    orderOf x = n / 2 := by
  have hmul := orderOf_mul_index_eq_card x hcard hidx
  omega

lemma orderOf_eq_third_of_index_three (x : G) {n : ℕ}
    (hcard : Fintype.card G = n) (hidx : (Subgroup.zpowers x).index = 3) :
    orderOf x = n / 3 := by
  have hmul := orderOf_mul_index_eq_card x hcard hidx
  omega

/-- The divisor trichotomy for element orders in a non-cyclic group: orders
divide `n`, never equal `n`, and if not `n/2` are at most `n/3`. -/
lemma orderOf_le_third_of_ne_half {n : ℕ} (hcard : Fintype.card G = n)
    (hnc : ¬ IsCyclic G) (g : G) (ghalf : orderOf g ≠ n / 2) :
    orderOf g ≤ n / 3 := by
  have hnpos : 0 < n := by
    rw [← hcard]
    exact Fintype.card_pos
  have hdvd : orderOf g ∣ n := by
    rw [← hcard]
    exact orderOf_dvd_card
  have hne : orderOf g ≠ n := by
    intro heq
    have hcm := Subgroup.card_mul_index (Subgroup.zpowers g)
    rw [Nat.card_zpowers, heq, Nat.card_eq_fintype_card (α := G), hcard] at hcm
    have hidx1 : (Subgroup.zpowers g).index = 1 := by
      have : n * (Subgroup.zpowers g).index = n * 1 := by
        rw [hcm, mul_one]
      exact Nat.mul_left_cancel hnpos this
    have htop : Subgroup.zpowers g = ⊤ := Subgroup.index_eq_one.mp hidx1
    exact hnc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g, htop⟩)
  have hlt : orderOf g < n := by
    have hle : orderOf g ≤ n := Nat.le_of_dvd hnpos hdvd
    omega
  exact div_le_third_of_dvd_ne hdvd hlt ghalf

/-- `minFac = 3` when the largest prime divisor is `3` and the order is odd. -/
lemma minFac_eq_three_of_maxPrimeFac_odd {n : ℕ} (hn : 1 < n)
    (hmax : n.maxPrimeFac = 3) (hodd : ¬ 2 ∣ n) : n.minFac = 3 := by
  have hfac : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hle : n.minFac ≤ n.maxPrimeFac :=
    Nat.le_maxPrimeFac (by omega) hfac hdvd
  rw [hmax] at hle
  have h2le : 2 ≤ n.minFac := hfac.two_le
  interval_cases h : n.minFac
  · exfalso
    exact hodd (h ▸ hdvd)
  · rfl

/-- The index-2 analysis, shared by the direct index-2 case and the index-3
reduction: an element `z` of order `n/2` either has a companion of the same
order outside its cyclic subgroup (product branch) or not (subcase A2). -/
theorem thm1_p3_index2_analysis {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hcard : Fintype.card G = 2 ^ a * 3 ^ b) (hnc : ¬ IsCyclic G)
    (z : G) (hordz : orderOf z = (2 ^ a * 3 ^ b) / 2)
    (hhyp : (7 / 11 : ℚ) < psiRatio G) (hn1 : 1 < Fintype.card G) : False := by
  classical
  by_cases hex : ∃ y : G, y ∉ Subgroup.zpowers z ∧ orderOf y = (2 ^ a * 3 ^ b) / 2
  · obtain ⟨y, hyz, hordy⟩ := hex
    exact thm1_p3_product_branch ha hb hcard hnc z y hordz hordy hyz hhyp
  · push Not at hex
    have hout : ∀ g : G, g ∉ Subgroup.zpowers z → orderOf g ≤ (2 ^ a * 3 ^ b) / 3 := by
      intro g hg
      exact orderOf_le_third_of_ne_half hcard hnc g (hex g hg)
    exact thm1_p3_subcaseA2 ha hb hcard hnc z hordz hout hhyp

/-- **Case `p = 3` of Theorem 1** — the full dispatcher (extraction §3.3,
pp. 14–15): the opening index bound is `≤ 3`; a 3-group contradicts Theorem 3
at `minFac = 3`; otherwise `n = 2^a·3^b` with `a, b ≥ 1` and the index-2 /
index-3 alternatives feed the product branch or the certificates. -/
theorem hlm711_thm1_case_p3 (hn1 : 1 < Fintype.card G)
    (hmax : (Fintype.card G).maxPrimeFac = 3) (hnc : ¬ IsCyclic G)
    (hhyp : (7 / 11 : ℚ) < psiRatio G) : False := by
  classical
  obtain ⟨x, hx⟩ := hlm711_thm1_opening hn1 hhyp
  rw [hmax] at hx
  have hcpos : (0 : ℚ) < 14 / (11 * (3 + 1 : ℚ)) := by norm_num
  have hidxlt := index_rat_lt_of_orderOf_gt hcpos x rfl hx
  have hidxrw : (1 : ℚ) / (14 / (11 * (3 + 1 : ℚ))) = 22 / 7 := by norm_num
  rw [hidxrw] at hidxlt
  have hidx3 : (Subgroup.zpowers x).index ≤ 3 :=
    index_le_three_of_rat_lt_twentytwo_seven hidxlt
  have hidxne1 : (Subgroup.zpowers x).index ≠ 1 := index_ne_one_of_not_isCyclic x hnc
  have hidxpos : 0 < (Subgroup.zpowers x).index := Subgroup.index_pos
  by_cases h2dvd : 2 ∣ Fintype.card G
  · obtain ⟨a, b, ha, hb, hnshape⟩ :=
      exists_two_three_pow_of_maxPrimeFac_eq_three hn1 hmax h2dvd
    interval_cases hidx : (Subgroup.zpowers x).index
    · omega
    · have hordx : orderOf x = (2 ^ a * 3 ^ b) / 2 :=
        orderOf_eq_half_of_index_two x hnshape hidx
      exact thm1_p3_index2_analysis ha hb hnshape hnc x hordx hhyp hn1
    · have hordx : orderOf x = (2 ^ a * 3 ^ b) / 3 :=
        orderOf_eq_third_of_index_three x hnshape hidx
      by_cases hh : ∃ z : G, orderOf z = (2 ^ a * 3 ^ b) / 2
      · obtain ⟨z, hordz⟩ := hh
        exact thm1_p3_index2_analysis ha hb hnshape hnc z hordz hhyp hn1
      · push Not at hh
        have hout : ∀ g : G, g ∉ Subgroup.zpowers x → orderOf g ≤ (2 ^ a * 3 ^ b) / 3 := by
          intro g hg
          exact orderOf_le_third_of_ne_half hnshape hnc g (hh g)
        exact thm1_p3_subcaseB ha hb hnshape hnc x hordx hout hhyp
  · have hmin : (Fintype.card G).minFac = 3 :=
      minFac_eq_three_of_maxPrimeFac_odd hn1 hmax h2dvd
    have h3 := hlm711_theorem3 (H := G) hnc
    rw [hmin] at h3
    norm_num at h3
    linarith


end PsiQ2
