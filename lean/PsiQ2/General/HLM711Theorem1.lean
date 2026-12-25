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

end PsiQ2
