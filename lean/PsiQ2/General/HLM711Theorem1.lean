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

universe u

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

variable {G : Type u} [Group G] [Fintype G]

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


/-- The decomposition half of the centralizer endgame, factored out for the
Theorem-1 numerals: in the proper-centralizer configuration,
`psiRatio G < ψZ/ψF + |P|/ψP` strictly, with no numeral evaluations yet. -/
theorem psiRatio_lt_sum_of_proper_centralizer {P F : Subgroup G} [P.Normal]
    [IsCyclic P] [IsCyclic F]
    {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hcardP : Nat.card P = p ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F)) :
    psiRatio G < (psi (centralizerIn P F) : ℚ) / psi F +
      (Fintype.card P : ℚ) / psi P := by
  classical
  set Z := centralizerIn P F with hZdef
  have hstrict := psi_lt_prime_power_complement_strict hp ha hcardP hcomp hcop
  have hcardmul : Nat.card P * Nat.card F = Nat.card G := hcomp.card_mul_card
  have hcF : Fintype.card F = Nat.card F := by rw [Nat.card_eq_fintype_card]
  have hcP : Fintype.card P = Nat.card P := by rw [Nat.card_eq_fintype_card]
  have hcG : Fintype.card G = Nat.card G := by rw [Nat.card_eq_fintype_card]
  have hpsiCGsplit : psiC (Fintype.card G) = psiC (Nat.card P) * psiC (Nat.card F) := by
    rw [hcG, ← hcardmul]
    exact psiC_mul_coprime hcop
  have hpsiPcyc : psi P = psiC (Fintype.card P) := psi_of_cyclic P
  have hpsiFcyc : psi F = psiC (Fintype.card F) := psi_of_cyclic F
  have hpsiPpos : (0 : ℚ) < psi P := by
    rw [hpsiPcyc]
    exact_mod_cast psiC_pos Fintype.card_ne_zero
  have hpsiFpos : (0 : ℚ) < psi F := by
    rw [hpsiFcyc]
    exact_mod_cast psiC_pos Fintype.card_ne_zero
  have hpsiCGQ : (psiC (Fintype.card G) : ℚ) = (psi P : ℚ) * psi F := by
    have h1 : (psiC (Fintype.card G) : ℚ) = psiC (Nat.card P) * psiC (Nat.card F) := by
      exact_mod_cast hpsiCGsplit
    rw [h1, ← hcP, ← hcF, ← hpsiPcyc, ← hpsiFcyc]
  have hstrictQ : (psi G : ℚ) < psi P * psi Z + Fintype.card P * psi F := by
    exact_mod_cast hstrict
  have hratio : psiRatio G = (psi G : ℚ) / psiC (Fintype.card G) := rfl
  rw [hratio, hpsiCGQ]
  have hstep : (psi G : ℚ) / ((psi P : ℚ) * psi F)
      < (psi P * psi Z + Fintype.card P * psi F) / ((psi P : ℚ) * psi F) := by
    apply div_lt_div_of_pos_right hstrictQ
    exact mul_pos hpsiPpos hpsiFpos
  have hsplit : ((psi P : ℚ) * psi Z + Fintype.card P * psi F) / ((psi P : ℚ) * psi F)
      = (psi Z : ℚ) / psi F + (Fintype.card P : ℚ) / psi P := by
    field_simp
  rw [hsplit] at hstep
  exact hstep

/-- The sharper power-ratio certificate for the Theorem-1 endgame:
`(r^{2t+1}+1)/(r^{2t+3}+1) ≤ 1/(r+1)` for `r ≥ 2`, nonstrict (equality at
`r = 2, t = 0`). Cross-multiplied this is `r^{2t}(r^2 - r - 1) · r ≥ r`. -/
lemma pow_ratio_le_inv_succ {r : ℕ} (hr : 2 ≤ r) (t : ℕ) :
    ((r : ℚ) ^ (2 * t + 1) + 1) / ((r : ℚ) ^ (2 * t + 3) + 1)
      ≤ 1 / ((r : ℚ) + 1) := by
  have hr2 : (2 : ℚ) ≤ r := by exact_mod_cast hr
  have hdenpos : (0 : ℚ) < r ^ (2 * t + 3) + 1 := by positivity
  have hsuccpos : (0 : ℚ) < (r : ℚ) + 1 := by positivity
  rw [div_le_div_iff₀ hdenpos hsuccpos, one_mul]
  -- key factored certificate: `r^{2t+1}(r^2 - r - 1) ≥ r`
  have hrr : (1 : ℚ) ≤ r ^ 2 - r - 1 := by nlinarith
  have hpow1 : (1 : ℚ) ≤ (r : ℚ) ^ (2 * t) := one_le_pow₀ (by linarith)
  have hcert : (1 : ℚ) ≤ (r : ℚ) ^ (2 * t) * (r ^ 2 - r - 1) := by
    have hmul := mul_le_mul hpow1 hrr zero_le_one (by positivity : (0 : ℚ) ≤ r ^ (2 * t))
    rw [one_mul] at hmul
    exact hmul
  set A := (r : ℚ) ^ (2 * t + 1) with hAdef
  have hfact : (r : ℚ) ^ (2 * t) * (r ^ 2 - r - 1) * r = A * (r ^ 2 - r - 1) := by
    rw [hAdef]
    ring
  have hkey : r ≤ A * (r ^ 2 - r - 1) := by
    have h1 := mul_le_mul_of_nonneg_right hcert (by positivity : (0 : ℚ) ≤ r)
    rw [one_mul] at h1
    rwa [← hfact]
  -- expand the cross-multiplied goal into atoms
  have e1 : (r : ℚ) ^ (2 * t + 3) = A * r ^ 2 := by rw [hAdef]; ring
  have e2 : (r : ℚ) ^ (2 * t + 2) = A * r := by rw [hAdef]; ring
  have hLHS : (r ^ (2 * t + 1) + 1) * (r + 1) = A * r + A + r + 1 := by rw [hAdef]; ring
  rw [e1, hLHS]
  have hkeyexp : A * r ^ 2 - A * r - A ≥ r := by
    have h2 : A * (r ^ 2 - r - 1) = A * r ^ 2 - A * r - A := by ring
    rw [← h2]; exact hkey
  linarith [hkeyexp]

/-- The sharper cyclic-subgroup ratio bound: for `d ∣ m`, `1 ≤ d < m`,
the ratio `ψ(C_d)/ψ(C_m)` is at most `1/(minFac m + 1)` in ℚ, nonstrict. -/
lemma psiC_ratio_le_inv_succ_minFac {d m : ℕ} (hd : 1 ≤ d) (hdm : d ∣ m)
    (hlt : d < m) :
    (psiC d : ℚ) / psiC m ≤ 1 / ((m.minFac : ℚ) + 1) := by
  have hmpos : 0 < m := by omega
  have hmne : m ≠ 0 := by omega
  have hqprime : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hdpos : 0 < d := by omega
  have hkpos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hmpos hdm) hdpos
  have hkm : m = d * (m / d) := (Nat.mul_div_cancel' hdm).symm
  have hk1 : 1 < m / d := by
    have h1ne : m / d ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hkm
      omega
    omega
  set r := (m / d).minFac with hrdef
  have hrr : r.Prime := Nat.minFac_prime (by omega)
  have hrk : r ∣ m / d := Nat.minFac_dvd _
  have hkdm : (m / d) ∣ m := ⟨d, by rw [mul_comm]; exact hkm⟩
  have hrm : r ∣ m := dvd_trans hrk hkdm
  have hdvdmr : d ∣ m / r := by
    obtain ⟨c, hc⟩ := hrk
    use c
    have hm2eq : m = r * (d * c) := by
      calc m = d * (m / d) := hkm
        _ = d * (r * c) := by rw [hc]
        _ = r * (d * c) := by ring
    have hrdiv : m / r = d * c := by
      conv_lhs => rw [hm2eq]
      exact Nat.mul_div_cancel_left _ hrr.pos
    rw [hrdiv]
  have hpm : (0 : ℚ) < psiC m := by exact_mod_cast psiC_pos hmne
  have hred : (psiC d : ℚ) / psiC m ≤ (psiC (m / r) : ℚ) / psiC m := by
    apply div_le_div_of_nonneg_right _ hpm.le
    have hmrne : m / r ≠ 0 := by
      have : 0 < m / r := Nat.div_pos (Nat.le_of_dvd hmpos hrm) hrr.pos
      omega
    have hle : psiC d ≤ psiC (m / r) := psiC_le_of_dvd hdvdmr hmrne
    exact_mod_cast hle
  set s := m.factorization r with hsdef
  set M := ordCompl[r] m with hMdef
  have hs1 : 1 ≤ s := by
    have := Nat.Prime.factorization_pos_of_dvd hrr hmne hrm
    omega
  have hmsplit : m = r ^ s * M := (Nat.ordProj_mul_ordCompl_eq_self m r).symm
  have hcoprM : (r : ℕ).Coprime M := Nat.coprime_ordCompl hrr hmne
  have heval : (psiC (m / r) : ℚ) / psiC m
      = (psiC (r ^ (s - 1)) : ℚ) / psiC (r ^ s) :=
    psiC_div_prime_ratio_eq hrr hs1 hmsplit hcoprM hmne
  have heval2 : (psiC (r ^ (s - 1)) : ℚ) / psiC (r ^ s)
      = (r ^ (2 * (s - 1) + 1) + 1 : ℚ) / (r ^ (2 * (s - 1) + 3) + 1) := by
    have hsub : s = (s - 1) + 1 := by omega
    rw [show r ^ s = r ^ ((s - 1) + 1) from by rw [← hsub]]
    exact psiC_prime_pow_ratio_eval hrr (s - 1)
  -- the sharper certificate, bridged to the pure-ℚ exponent form
  have hcert : (r ^ (2 * (s - 1) + 1) + 1 : ℚ) / (r ^ (2 * (s - 1) + 3) + 1)
      ≤ 1 / ((r : ℚ) + 1) := by
    have h1 := pow_ratio_le_inv_succ hrr.two_le (s - 1)
    convert h1 using 2
  have hqr : m.minFac ≤ r := Nat.minFac_le_of_dvd hrr.two_le hrm
  have hanti : 1 / ((r : ℚ) + 1) ≤ 1 / ((m.minFac : ℚ) + 1) := by
    apply one_div_le_one_div_of_le
    · have : (0 : ℚ) < m.minFac := by exact_mod_cast hqprime.pos
      linarith
    · have : (m.minFac : ℚ) ≤ r := by exact_mod_cast hqr
      linarith
  calc (psiC d : ℚ) / psiC m ≤ (psiC (m / r) : ℚ) / psiC m := hred
    _ = (psiC (r ^ (s - 1)) : ℚ) / psiC (r ^ s) := heval
    _ = (r ^ (2 * (s - 1) + 1) + 1 : ℚ) / (r ^ (2 * (s - 1) + 3) + 1) := heval2
    _ ≤ 1 / ((r : ℚ) + 1) := hcert
    _ ≤ 1 / ((m.minFac : ℚ) + 1) := hanti



/-- strict multiplied form from strict ratio bound -/
lemma psiC_lt_psi_mul_of_ratio_lt (H : Type*) [Group H] [Fintype H] {c : ℚ}
    (hc : 0 < c) (h : 1 / c < psiRatio H) :
    (psiC (Fintype.card H) : ℚ) < psi H * c := by
  have hn : Fintype.card H ≠ 0 := Fintype.card_ne_zero
  have hpsiCpos : (0 : ℚ) < psiC (Fintype.card H) := by
    exact_mod_cast psiC_pos hn
  have hratio : psiRatio H = (psi H : ℚ) / psiC (Fintype.card H) := rfl
  rw [hratio] at h
  have hm := (div_lt_div_iff₀ hc hpsiCpos).mp h
  simp at hm
  exact hm

/-- strict ratio from strict multiplied form -/
lemma ratio_lt_of_psiC_lt_psi_mul (H : Type*) [Group H] [Fintype H] {c : ℚ}
    (hc : 0 < c) (h : (psiC (Fintype.card H) : ℚ) < psi H * c) :
    1 / c < psiRatio H := by
  have hn : Fintype.card H ≠ 0 := Fintype.card_ne_zero
  have hpsiCpos : (0 : ℚ) < psiC (Fintype.card H) := by
    exact_mod_cast psiC_pos hn
  have hratio : psiRatio H = (psi H : ℚ) / psiC (Fintype.card H) := rfl
  rw [hratio]
  rw [div_lt_div_iff₀ hc hpsiCpos]
  have h2 : (1 : ℚ) * psiC (Fintype.card H) < psi H * c := by
    convert h using 2 <;> ring
  exact h2

/-- The strict descent cancellation: constant-generic, strictness-preserving
version of `psiC_le_psi_mul_complement_descent`. -/
theorem psiC_lt_psi_mul_complement_descent_strict {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hcardP : Nat.card P = p ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    {c : ℚ} (hc : 0 < c)
    (h : (psiC (Fintype.card G) : ℚ) < psi G * c) :
    (psiC (Fintype.card F) : ℚ) < psi F * c := by
  classical
  have hcardmul : Nat.card P * Nat.card F = Nat.card G := hcomp.card_mul_card
  have hfincardF : Fintype.card F = Nat.card F := by
    rw [Nat.card_eq_fintype_card]
  have hfincardG : Fintype.card G = Nat.card G := by
    rw [Nat.card_eq_fintype_card]
  have hcoppow : (p ^ a).Coprime (Nat.card F) := by
    rw [← hcardP]
    exact hcop
  have hpsiCsplit : psiC (Fintype.card G) = psiC (p ^ a) * psiC (Fintype.card F) := by
    rw [hfincardG, ← hcardmul, hfincardF, hcardP]
    exact psiC_mul_coprime hcoppow
  have hpsiP : psi P = psiC (p ^ a) := by
    have h2 := psi_of_cyclic P
    rw [← hcardP]
    convert h2 using 2
    rw [Nat.card_eq_fintype_card]
  have hp10 := (psi_le_mul_complement_and_eq_iff_centralizer hp ha hcardP hcomp hcop).1
  have hpsipos : (0 : ℚ) < psiC (p ^ a) := by
    exact_mod_cast psiC_pos (pow_ne_zero _ hp.pos.ne')
  have h1 : (psi G : ℚ) ≤ psi P * psi F := by exact_mod_cast hp10
  have h2 : (psiC (Fintype.card G) : ℚ)
      = psiC (p ^ a) * psiC (Fintype.card F) := by exact_mod_cast hpsiCsplit
  have h3 : (psi P : ℚ) = psiC (p ^ a) := by exact_mod_cast hpsiP
  have h4 : psiC (p ^ a) * (psi F : ℚ) * c > psiC (p ^ a) * psiC (Fintype.card F) := by
    calc psiC (p ^ a) * (psi F : ℚ) * c
        = ((psi P : ℚ) * psi F) * c := by rw [h3]
      _ ≥ (psi G : ℚ) * c := by
          apply mul_le_mul_of_nonneg_right h1 hc.le
      _ > (psiC (Fintype.card G) : ℚ) := h
      _ = psiC (p ^ a) * psiC (Fintype.card F) := h2
  have heq : psiC (p ^ a) * (psi F : ℚ) * c = psiC (p ^ a) * ((psi F : ℚ) * c) := by ring
  rw [heq] at h4
  exact lt_of_mul_lt_mul_left h4 hpsipos.le


/-- helper: the index bound at `p ≥ 5`, cast down to naturals -/
lemma index_lt_prime_of_orderOf_gt_const {n p : ℕ} (hp5 : 5 ≤ p)
    (x : G) (hn : Fintype.card G = n)
    (h : (14 / (11 * ((p : ℚ) + 1))) * n < orderOf x) :
    (Subgroup.zpowers x).index < p := by
  have hcpos : (0 : ℚ) < 14 / (11 * ((p : ℚ) + 1)) := by positivity
  have hidxlt := index_rat_lt_of_orderOf_gt hcpos x hn h
  have hrew : (1 : ℚ) / (14 / (11 * ((p : ℚ) + 1))) = 11 * (p + 1) / 14 := by
    field_simp
  rw [hrew] at hidxlt
  have hlt := eleven_mul_succ_div_fourteen_lt hp5
  have hchain : ((Subgroup.zpowers x).index : ℚ) < p := lt_trans hidxlt hlt
  exact_mod_cast hchain


/-- **The Theorem-1 centralizer endgame.** In the proper-centralizer
configuration with Sylow prime `p ≥ 5`, the ratio is strictly below `7/11`:
the decomposition `psiRatio < ψZ/ψF + |P|/ψP` with the sharper bounds
`ψZ/ψF ≤ 1/3` and `|P|/ψP < 1/4`, assembling to `7/12 < 7/11`. -/
theorem thm1_psiRatio_lt_of_proper_centralizer {P F : Subgroup G} [P.Normal]
    [IsCyclic P] [IsCyclic F]
    {p a : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (ha : 0 < a) (hcardP : Nat.card P = p ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hproper : centralizerIn P F ≠ ⊤)
    (hF1 : 1 < Fintype.card F) :
    psiRatio G < 7 / 11 := by
  classical
  set Z := centralizerIn P F with hZdef
  -- the decomposition
  have hdecomp := psiRatio_lt_sum_of_proper_centralizer hp ha hcardP hcomp hcop
  -- conversions, as in the WS4 endgame
  have hcF : Fintype.card F = Nat.card F := by rw [Nat.card_eq_fintype_card]
  have hcP : Fintype.card P = Nat.card P := by rw [Nat.card_eq_fintype_card]
  haveI hZcyc : IsCyclic Z := Subgroup.isCyclic Z
  have hpsiZcyc : psi Z = psiC (Fintype.card Z) := psi_of_cyclic Z
  have hpsiFcyc : psi F = psiC (Fintype.card F) := psi_of_cyclic F
  -- the first summand: the sharper cyclic ratio bound
  have hdvdN : Nat.card Z ∣ Nat.card F := Subgroup.card_subgroup_dvd_card Z
  have hZcardlt : Fintype.card Z < Fintype.card F := card_lt_of_ne_top hproper
  have hZ1 : 1 ≤ Nat.card Z := Nat.card_pos
  have hltN : Nat.card Z < Nat.card F := by
    have h1 : Fintype.card Z = Nat.card Z := by rw [Nat.card_eq_fintype_card]
    rw [h1, hcF] at hZcardlt
    exact hZcardlt
  have hratioZ : (psi Z : ℚ) / psi F = (psiC (Nat.card Z) : ℚ) / psiC (Nat.card F) := by
    rw [hpsiZcyc, hpsiFcyc]
    have h1 : Fintype.card Z = Nat.card Z := by rw [Nat.card_eq_fintype_card]
    rw [h1, hcF]
  have hminFac_eq : (Nat.card F).minFac = (Fintype.card F).minFac := by
    rw [← hcF]
  have hratio1 : (psi Z : ℚ) / psi F ≤ 1 / 3 := by
    rw [hratioZ]
    have hbound := psiC_ratio_le_inv_succ_minFac hZ1 hdvdN hltN
    rw [hminFac_eq] at hbound
    -- `minFac F ≥ 2` since `1 < card F`
    have hqprime : (Fintype.card F).minFac.Prime := Nat.minFac_prime (by omega : Fintype.card F ≠ 1)
    have hq2 : (2 : ℚ) ≤ (Fintype.card F).minFac := by exact_mod_cast hqprime.two_le
    have hanti : 1 / (((Fintype.card F).minFac : ℚ) + 1) ≤ 1 / 3 := by
      apply one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 3)
      linarith
    exact le_trans hbound hanti
  -- the second summand: the `|P|/ψ(P)` chain at `p ≥ 5`
  have hratio2 : (Fintype.card P : ℚ) / psi P < 1 / 4 := by
    have hcardPeq : Fintype.card P = p ^ a := by
      rw [hcP]
      exact hcardP
    have hlt := cardP_div_psiP_lt_inv_pred hp ha hcardPeq
    have hp5q : (5 : ℚ) ≤ p := by exact_mod_cast hp5
    have hanti : 1 / ((p : ℚ) - 1) ≤ 1 / 4 := by
      apply one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 4)
      linarith
    exact lt_of_lt_of_le hlt hanti
  -- the assembly: strict outer, mixed inner
  have hsum : (psi Z : ℚ) / psi F + (Fintype.card P : ℚ) / psi P < 7 / 12 := by
    have h1 := add_lt_add_of_le_of_lt hratio1 hratio2
    norm_num at h1 ⊢
    exact h1
  exact lt_trans (lt_trans hdecomp hsum) (by norm_num)


/-- If the largest prime divisor is 2, `n` is a power of 2. -/
lemma exists_two_pow_of_maxPrimeFac_eq_two {n : ℕ} (hn : 1 < n)
    (hmax : n.maxPrimeFac = 2) :
    ∃ a : ℕ, 1 ≤ a ∧ n = 2 ^ a := by
  have hn0 : n ≠ 0 := by omega
  have hsupp : n.primeFactors = {2} := by
    apply le_antisymm
    · intro p hp
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
      have hle : p ≤ n.maxPrimeFac := Nat.le_maxPrimeFac (by omega) hpp hpd
      rw [hmax] at hle
      have hp2 : 2 ≤ p := hpp.two_le
      have : p = 2 := by omega
      rw [this]
      exact Finset.mem_singleton_self 2
    · intro p hp
      simp at hp
      rw [hp]
      have h2d : 2 ∣ n := by
        rw [← hmax]
        exact Nat.maxPrimeFac_dvd
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2d, by omega⟩
  have hprod : n.factorization.prod (· ^ ·) = n :=
    Nat.prod_factorization_pow_eq_self hn0
  have hsupp2 : n.factorization.support = {2} := by
    rw [Nat.support_factorization]
    exact hsupp
  unfold Finsupp.prod at hprod
  rw [hsupp2] at hprod
  rw [Finset.prod_singleton] at hprod
  have h2d : 2 ∣ n := by
    rw [← hmax]
    exact Nat.maxPrimeFac_dvd
  exact ⟨n.factorization 2,
    Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 h2d,
    hprod.symm⟩


/-- **The `p ≥ 5` case of Theorem 1.** The Theorem-3 descent replays at the
`7/11` numerals: normal cyclic Sylow `P`, strict descent of the ratio bound
onto the complement `F`, induction cyclicity of `F`, and the centralizer
dichotomy — centralizing makes `G` cyclic (contradicting non-cyclicity),
proper gives the `< 7/11` endgame (contradicting the hypothesis). -/
theorem hlm711_thm1_case_pgt3 (hn1 : 1 < Fintype.card G)
    (hp5 : 5 ≤ (Fintype.card G).maxPrimeFac) (hnc : ¬ IsCyclic G)
    (hhyp : (7 / 11 : ℚ) < psiRatio G)
    (ih : ∀ {K : Type u} [Group K] [Fintype K], Fintype.card K < Fintype.card G →
      (7 / 11 : ℚ) < psiRatio K → IsCyclic K) : False := by
  classical
  set n := Fintype.card G with hndef
  set p : ℕ := (Fintype.card G).maxPrimeFac with ← hpdef
  have hpprime : p.Prime := Nat.prime_maxPrimeFac_of_one_lt hn1
  have hpdvd : p ∣ Fintype.card G := by
    have h : (Fintype.card G).maxPrimeFac ∣ Fintype.card G := Nat.maxPrimeFac_dvd
    rwa [hpdef] at h
  -- step 1: the opening element
  obtain ⟨x, hx⟩ := hlm711_thm1_opening hn1 hhyp
  -- step 2: the index bound `[G:⟨x⟩] < p`
  have hp5' : 5 ≤ p := hp5
  have hidx : (Subgroup.zpowers x).index < p :=
    index_lt_prime_of_orderOf_gt_const hp5' x rfl hx
  -- step 3: the normal cyclic Sylow packaging
  obtain ⟨P, hPnorm, hPCsub, hPcyc, hapos0, hcardP⟩ :=
    exists_normal_cyclic_sylow_of_orderOf_gt hpprime x hn1 hpdvd hidx
  haveI hPnormI : (P : Subgroup G).Normal := hPnorm
  haveI hPcycI : IsCyclic (P : Subgroup G) := hPcyc
  set a := (Nat.card G).factorization p with hadef
  -- step 4: Schur–Zassenhaus complement
  have hexact : a = (Nat.card G).factorization p := rfl
  have hcopPF : (Nat.card (P : Subgroup G)).Coprime (P : Subgroup G).index :=
    coprime_card_pow_index_of_sylow hpprime hapos0 hcardP hexact
  obtain ⟨F, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcopPF
  have hcardmul : Nat.card (P : Subgroup G) * Nat.card F = Nat.card G := hcomp.card_mul_card
  have hcardFpos : 0 < Nat.card F := Nat.card_pos
  have hPpos : 0 < Nat.card (P : Subgroup G) := Nat.card_pos
  have hcop : (Nat.card (P : Subgroup G)).Coprime (Nat.card F) := by
    have hFidx : Nat.card F = (P : Subgroup G).index := by
      have h2 : (Nat.card (P : Subgroup G)) * (P : Subgroup G).index = Nat.card G :=
        Subgroup.card_mul_index _
      exact Nat.mul_left_cancel hPpos (by rw [hcardmul, h2])
    rw [hFidx]
    exact hcopPF
  -- case split: is `F` trivial?
  by_cases hF1 : Nat.card F = 1
  · -- base case: `n = p^a` exactly — the prime-power cyclicity machine
    have hna : Nat.card G = p ^ a := by
      rw [← hcardmul, hcardP, hF1, mul_one]
    have hcardGp : Fintype.card G = p ^ a := by
      have h1 : Nat.card G = Fintype.card G := Nat.card_eq_fintype_card
      rw [h1] at hna
      exact hna
    have hnQ : ((Fintype.card G : ℚ) / (Fintype.card G).maxPrimeFac)
        = (p : ℚ) ^ (a - 1) := by
      have h1 : ((Fintype.card G : ℕ) : ℚ) = (p : ℚ) ^ a := by
        have h2 : ((Fintype.card G : ℕ) : ℚ) = ((p ^ a : ℕ) : ℚ) := by
          exact_mod_cast hcardGp
        rw [h2]
        push_cast
        ring
      rw [hpdef, h1]
      exact pow_div_eq_pow_pred hpprime.pos hapos0
    -- the opening constant dominates `1/p` at `p ≥ 5`
    have hp5q : (5 : ℚ) ≤ p := by exact_mod_cast hp5'
    have hnpos : (0 : ℚ) < Fintype.card G := by exact_mod_cast (by omega : 0 < Fintype.card G)
    have hcmp : (n : ℚ) / p ≤ (14 / (11 * ((p : ℚ) + 1))) * n := by
      have hppos : (0 : ℚ) < p := by exact_mod_cast hpprime.pos
      have hpc : (11 : ℚ) * (p + 1) ≤ 14 * p := by linarith
      have h1p : (1 : ℚ) / p ≤ 14 / (11 * (p + 1)) := by
        rw [div_le_div_iff₀ hppos (by positivity : (0:ℚ) < 11 * (p + 1))]
        linarith [hpc]
      calc (n : ℚ) / p = (1 / p) * n := by ring
        _ ≤ (14 / (11 * (p + 1))) * n :=
            mul_le_mul_of_nonneg_right h1p hnpos.le
    have hcmp2 : ((Fintype.card G : ℚ) / (Fintype.card G).maxPrimeFac)
        ≤ (14 / (11 * ((Fintype.card G).maxPrimeFac + 1 : ℚ))) * Fintype.card G := hcmp
    have hxp : (p : ℚ) ^ (a - 1) < orderOf x := by
      rw [← hnQ]
      exact lt_of_le_of_lt hcmp2 hx
    exact hnc (isCyclic_of_prime_power_card_of_exists_orderOf_gt_div hpprime hapos0 hcardGp
      ⟨x, hxp⟩)
  · -- descent case: `1 < |F|`
    have hF1' : 1 < Nat.card F := by omega
    -- the strict multiplied form at `c = 11/7`
    have hc7 : (0 : ℚ) < 11 / 7 := by norm_num
    have hrw711 : (1 : ℚ) / (11 / 7) = 7 / 11 := by norm_num
    have hhyp' : (1 : ℚ) / (11 / 7) < psiRatio G := by rwa [hrw711]
    have hmulG : (psiC (Fintype.card G) : ℚ) < psi G * (11 / 7) :=
      psiC_lt_psi_mul_of_ratio_lt G hc7 hhyp'
    have hdesc : (psiC (Fintype.card F) : ℚ) < psi F * (11 / 7) :=
      psiC_lt_psi_mul_complement_descent_strict hpprime hapos0 hcardP hcomp hcop hc7 hmulG
    have hratioF : (1 : ℚ) / (11 / 7) < psiRatio F :=
      ratio_lt_of_psiC_lt_psi_mul F hc7 hdesc
    rw [hrw711] at hratioF
    -- induction on `F` — strictly smaller cardinality
    have hcardFlt : Fintype.card F < Fintype.card G := by
      have hP1 : 1 < Nat.card (P : Subgroup G) := by
        rw [hcardP]
        exact one_lt_pow₀ hpprime.one_lt hapos0.ne'
      have hfin1 : Fintype.card F = Nat.card F := by rw [Nat.card_eq_fintype_card]
      have hfin2 : Fintype.card G = Nat.card G := by rw [Nat.card_eq_fintype_card]
      rw [hfin1, hfin2]
      nlinarith [hcardmul, hP1, hcardFpos]
    haveI hFcyc : IsCyclic F := ih hcardFlt hratioF
    -- the centralizer dichotomy
    by_cases htop : centralizerIn (P : Subgroup G) F = ⊤
    · exact hnc (isCyclic_of_centralizerIn_eq_top hcomp hcop htop)
    · have hF1fin : 1 < Fintype.card F := by
        have h1 : Fintype.card F = Nat.card F := by rw [Nat.card_eq_fintype_card]
        rw [h1]
        exact hF1'
      have hend := thm1_psiRatio_lt_of_proper_centralizer hpprime hp5' hapos0 hcardP hcomp
        hcop htop hF1fin
      linarith [hend, hhyp]


/-- **Theorem 1, contrapositive form, by strong induction on the
cardinality.**  If `ψ(G)/ψ(C_n) > 7/11` strictly, then `G` is cyclic. -/
theorem hlm711_thm1_aux :
    ∀ bound : ℕ, ∀ {H : Type u} [Group H] [Fintype H], Fintype.card H ≤ bound →
      (7 / 11 : ℚ) < psiRatio H → IsCyclic H := by
  intro bound
  induction bound using Nat.strong_induction_on with
  | _ bound ihstrong =>
    intro H hGrp hFin hcardle hhyp
    have ih : ∀ {K : Type u} [Group K] [Fintype K], Fintype.card K < Fintype.card H →
        (7 / 11 : ℚ) < psiRatio K → IsCyclic K := by
      intro K hKGrp hKFin hKlt hKhyp
      exact ihstrong (Fintype.card K) (by omega) (le_refl _) hKhyp
    classical
    by_cases hn1 : Fintype.card H = 1
    · obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp hn1
      haveI : Subsingleton H := ⟨fun a b => by rw [hu a, hu b]⟩
      exact isCyclic_of_subsingleton
    · have hn1' : 1 < Fintype.card H := by
        have hpos : 0 < Fintype.card H := Fintype.card_pos
        omega
      by_cases hncyc : IsCyclic H
      · exact hncyc
      · exfalso
        have hpprime := Nat.prime_maxPrimeFac_of_one_lt hn1'
        have hp2or : (Fintype.card H).maxPrimeFac = 2 ∨ (Fintype.card H).maxPrimeFac = 3 ∨
            5 ≤ (Fintype.card H).maxPrimeFac := by
          have h2 := hpprime.two_le
          have h4 : (Fintype.card H).maxPrimeFac ≠ 4 := by
            intro hm4
            rw [hm4] at hpprime
            exact (by decide : ¬ Nat.Prime 4) hpprime
          omega
        rcases hp2or with hp2 | hp3 | hp5
        · obtain ⟨a, ha1, hcardshape⟩ := exists_two_pow_of_maxPrimeFac_eq_two hn1' hp2
          exact hlm711_thm1_case_p2 hcardshape hncyc hhyp
        · exact hlm711_thm1_case_p3 hn1' hp3 hncyc hhyp
        · exact hlm711_thm1_case_pgt3 hn1' hp5 hncyc hhyp ih

/-- **Theorem 1 of Herzog–Longobardi–Maj**: a non-cyclic finite group `H`
satisfies `psiRatio H ≤ 7/11` — the exact upper bound, attained by the
`C_{2k} × C₂` family (Proposition 2).  The direct form, from the
contrapositive induction `hlm711_thm1_aux`. -/
theorem hlm711_theorem1 : Hlm711Theorem1Statement := by
  intro H hGrp hFin hnc
  by_contra hlt
  push Not at hlt
  exact hnc (hlm711_thm1_aux (Fintype.card H) (le_refl _) hlt)

/-- `cyclicZMod n` is cyclic, generated by `1`. -/
lemma isCyclic_cyclicZMod (n : ℕ) (hn : n ≠ 0) : IsCyclic (cyclicZMod n) :=
  isCyclic_iff_exists_zpowers_eq_top.mpr ⟨cyclicZModGen n, zpowers_cyclicZModGen n hn⟩

/-- The Klein ratio: `psiRatio (C₂ × C₂) = 7/11` — the attainment atom. -/
lemma psiRatio_klein : psiRatio (cyclicZMod 2 × cyclicZMod 2) = 7 / 11 := by
  have hcard : Fintype.card (cyclicZMod 2 × cyclicZMod 2) = 4 := by
    rw [Fintype.card_prod]
    have h2 : Fintype.card (cyclicZMod 2) = 2 := by
      change Fintype.card (Multiplicative (ZMod 2)) = 2
      rw [Fintype.card_multiplicative]
      exact ZMod.card 2
    rw [h2]
  rw [psiRatio, psi_klein, hcard, psiC_four]
  norm_num

/-- The `Fintype.card` of the Klein factor. -/
lemma card_klein : Fintype.card (cyclicZMod 2 × cyclicZMod 2) = 4 := by
  rw [Fintype.card_prod]
  have h2 : Fintype.card (cyclicZMod 2) = 2 := by
    change Fintype.card (Multiplicative (ZMod 2)) = 2
    rw [Fintype.card_multiplicative]
    exact ZMod.card 2
  rw [h2]

/-- Proposition 2 of Herzog–Longobardi–Maj: attainment.  For odd positive `k`
the group `C_{2k} × C₂` has `psiRatio = 7/11` exactly.  The chain:
`C_{2k} ≅ C_k × C₂` (coprime cyclic splitting), reassociation, the coprime
product split at `k` odd against the Klein factor, the cyclic ratio `1`, and
the Klein numeral `7/11`.  Attainment only — no classification content. -/
theorem hlm711_proposition2 : Hlm711Proposition2Statement := by
  intro k
  have hK0 : 0 < 2 * k + 1 := by omega
  have hoddK : ¬ 2 ∣ 2 * k + 1 := by omega
  have hcop2k : Nat.Coprime 2 (2 * k + 1) := (Nat.prime_two.coprime_iff_not_dvd).mpr hoddK
  have hcop : Nat.Coprime (2 * k + 1) 2 := hcop2k.symm
  haveI hck : IsCyclic (cyclicZMod (2 * k + 1)) := isCyclic_cyclicZMod _ hK0.ne'
  haveI hc2 : IsCyclic (cyclicZMod 2) := isCyclic_cyclicZMod 2 two_ne_zero
  have hcopk2 : (Nat.card (cyclicZMod (2 * k + 1))).Coprime (Nat.card (cyclicZMod 2)) := by
    rw [natCard_cyclicZMod, natCard_cyclicZMod]
    exact hcop
  haveI hprod : IsCyclic (cyclicZMod (2 * k + 1) × cyclicZMod 2) :=
    (Group.isCyclic_prod_iff).mpr ⟨hck, hc2, hcopk2⟩
  haveI hc2k : IsCyclic (cyclicZMod (2 * (2 * k + 1))) :=
    isCyclic_cyclicZMod _ (Nat.mul_pos (by norm_num) hK0).ne'
  have hcardeq : Nat.card (cyclicZMod (2 * (2 * k + 1))) =
      Nat.card (cyclicZMod (2 * k + 1) × cyclicZMod 2) := by
    rw [natCard_cyclicZMod, Nat.card_prod, natCard_cyclicZMod, natCard_cyclicZMod]
    ring
  let e := mulEquivOfCyclicCardEq hcardeq
  have hcardk : Fintype.card (cyclicZMod (2 * k + 1)) = 2 * k + 1 := by
    change Fintype.card (Multiplicative (ZMod (2 * k + 1))) = 2 * k + 1
    rw [Fintype.card_multiplicative]
    haveI : NeZero (2 * k + 1) := ⟨hK0.ne'⟩
    exact ZMod.card (2 * k + 1)
  have hcop4 : (Fintype.card (cyclicZMod (2 * k + 1))).Coprime
      (Fintype.card (cyclicZMod 2 × cyclicZMod 2)) := by
    rw [hcardk, card_klein]
    have h22 : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [h22]
    exact hcop.pow_right 2
  calc psiRatio (cyclicZMod (2 * (2 * k + 1)) × cyclicZMod 2)
      = psiRatio ((cyclicZMod (2 * k + 1) × cyclicZMod 2) × cyclicZMod 2) :=
        psiRatio_mulEquiv_local (MulEquiv.prodCongr e (MulEquiv.refl _))
    _ = psiRatio (cyclicZMod (2 * k + 1) × (cyclicZMod 2 × cyclicZMod 2)) :=
        psiRatio_mulEquiv_local (MulEquiv.prodAssoc)
    _ = psiRatio (cyclicZMod (2 * k + 1)) * psiRatio (cyclicZMod 2 × cyclicZMod 2) :=
        psiRatio_prod_of_coprime _ _ hcop4
    _ = 1 * (7 / 11) := by rw [psiRatio_of_cyclic, psiRatio_klein]
    _ = 7 / 11 := one_mul _


end PsiQ2
