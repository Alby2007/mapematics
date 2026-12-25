import PsiQ2.General.HLM711Theorem3
import PsiQ2.General.HLMPrimePower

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

end PsiQ2
