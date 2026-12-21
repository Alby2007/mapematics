import PsiQ2.Analytic.ArcSum
import PsiQ2.Analytic.GallagherChain

/-!
# The additive large sieve inequality

For every `N, Q, M ≥ …` and every coefficient sequence `a` supported in the
window `[M, M + N)`,

```text
Σ_{q ≤ Q} Σ_{h mod q, (h,q)=1} ‖Σ_n a n · e(h n / q)‖²
    ≤ (Q² + 2π⌊N/2⌋) · Σ_n ‖a n‖²        (primary, `large_sieve_inequality`)
    ≤ (π N + Q²)    · Σ_n ‖a n‖²        (uniform form, `large_sieve_inequality_uniform`)
```

**Unconditional.** The proof is the Gallagher calculus route: the midpoint
Sobolev inequality at each Farey point on an arc of length `1/Q²`
(`sobolev_normsq`), the arcs summed over the circle (`arc_sum_le_circle`, with
the wraparound handled explicitly), the cross term separated by integral
Cauchy–Schwarz and the two Parseval identities (`cross_term_bound`,
`parseval_translated`). The constant is the relaxed one fixed by the audit
`docs/sg_large_sieve.md` §2.3 — not the sharp `N − 1 + Q²`.

**This is not a statement about primes.** It is an inequality about finite
exponential sums, with no arithmetic content beyond the coprimality of the
Farey fractions.
-/

namespace PsiQ2

open intervalIntegral

/-- Equal reduced fractions have equal numerator and denominator. -/
theorem farey_pair_eq {q q' h h' : ℕ} (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hc : Nat.Coprime h q) (hc' : Nat.Coprime h' q')
    (heq : (h : ℝ) / q = (h' : ℝ) / q') : q = q' ∧ h = h' := by
  have hqr : (q : ℝ) ≠ 0 := by positivity
  have hqr' : (q' : ℝ) ≠ 0 := by positivity
  have hmul : h * q' = h' * q := by
    have := heq
    field_simp at this
    have h0 : h * q' = q * h' := by exact_mod_cast this
    rw [h0]; ring
  have h1 : q ∣ q' := by
    have : q ∣ q' * h := ⟨h', by linarith [hmul, mul_comm h q', mul_comm h' q]⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_right hc.symm this)
  have h2 : q' ∣ q := by
    have : q' ∣ q * h' := ⟨h, by linarith [hmul, mul_comm h q', mul_comm h' q]⟩
    exact (Nat.Coprime.dvd_of_dvd_mul_right hc'.symm this)
  have hqq : q = q' := Nat.dvd_antisymm h1 h2
  refine ⟨hqq, ?_⟩
  subst hqq
  exact Nat.eq_of_mul_eq_mul_right (by omega) hmul

/-- The Farey-point sum of the obligation, rewritten at the circle function. -/
theorem farey_term_eq (a : ℕ → ℂ) (M N q h : ℕ) :
    ‖∑ n ∈ Finset.Ico M (M + N),
        a n * Complex.exp (↑(2 * Real.pi * h * n / q : ℝ) * Complex.I)‖ ^ 2 =
      ‖translatedTrigSum a M N ((h : ℝ) / q)‖ ^ 2 := by
  have e : ∑ n ∈ Finset.Ico M (M + N),
        a n * Complex.exp (↑(2 * Real.pi * h * n / q : ℝ) * Complex.I) =
      trigSum a M N ((h : ℝ) / q) := by
    unfold trigSum circleExp
    refine Finset.sum_congr rfl (fun n _ => ?_)
    congr 3
    push_cast
    ring
  rw [e, norm_trigSum_eq_translated]

/-- **The additive large sieve inequality** — primary, integer-centered exact
form `Q² + 2π⌊N/2⌋`. Unconditional. -/
theorem large_sieve_inequality (N Q M : ℕ) (_hN : 1 ≤ N) (hQ : 1 ≤ Q) (a : ℕ → ℂ)
    (_hsupp : ∀ n : ℕ, n ∉ Finset.Ico M (M + N) → a n = 0) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        ‖∑ n ∈ Finset.Ico M (M + N),
          a n * Complex.exp (↑(2 * Real.pi * h * n / q : ℝ) * Complex.I)‖ ^ 2
      ≤ ((Q : ℝ) ^ 2 + 2 * Real.pi * ((N / 2 : ℕ) : ℝ)) *
          ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2 := by
  classical
  set U := translatedTrigSum a M N with hUdef
  set U' := deriv U with hU'def
  set A := ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2 with hA
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQ2 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := one_le_pow₀ hQr
  set δ : ℝ := 1 / (Q : ℝ) ^ 2 with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by rw [hδdef]; exact div_le_one_of_le₀ hQ2 (by positivity)
  have hinvδ : 1 / δ = (Q : ℝ) ^ 2 := by rw [hδdef, one_div_one_div]
  -- the Farey index set
  set I : Finset (Σ _ : ℕ, ℕ) := (Finset.Icc 1 Q).sigma
    (fun q => (Finset.range q).filter (fun h => Nat.Coprime h q)) with hI
  set p : (Σ _ : ℕ, ℕ) → ℝ := fun i => (i.2 : ℝ) / i.1 with hp
  have hmemI : ∀ i ∈ I, 1 ≤ i.1 ∧ i.1 ≤ Q ∧ i.2 < i.1 ∧ Nat.Coprime i.2 i.1 := by
    intro i hi
    rw [hI, Finset.mem_sigma, Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hi
    exact ⟨hi.1.1, hi.1.2, hi.2.1, hi.2.2⟩
  -- LHS as a sum over the index set
  have hLHS : ∑ q ∈ Finset.Icc 1 Q, ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        ‖∑ n ∈ Finset.Ico M (M + N),
          a n * Complex.exp (↑(2 * Real.pi * h * n / q : ℝ) * Complex.I)‖ ^ 2 =
      ∑ i ∈ I, ‖U (p i)‖ ^ 2 := by
    have hs := Finset.sum_sigma' (Finset.Icc 1 Q)
      (fun q => (Finset.range q).filter (fun h => Nat.Coprime h q))
      (fun q h => ‖translatedTrigSum a M N ((h : ℝ) / q)‖ ^ 2)
    rw [Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl
      (fun h _ => farey_term_eq a M N q h))]
    exact hs
  rw [hLHS]
  -- analytic facts on U
  have hUc : Continuous U := continuous_translatedTrigSum a M N
  have hU'c : Continuous U' := continuous_deriv_translatedTrigSum a M N
  have hUper : Function.Periodic U 1 := translatedTrigSum_periodic a M N
  have hU'per : Function.Periodic U' 1 := periodic_deriv_translatedTrigSum a M N
  have hderiv : ∀ x : ℝ, HasDerivAt U (U' x) x := fun x =>
    ((hasDerivAt_translatedTrigSum a M N x).differentiableAt).hasDerivAt
  -- pointwise Sobolev at each Farey point
  have hpt : ∀ i ∈ I, ‖U (p i)‖ ^ 2 ≤
      (Q : ℝ) ^ 2 * (∫ x in (p i - δ / 2)..(p i + δ / 2), ‖U x‖ ^ 2) +
        ∫ x in (p i - δ / 2)..(p i + δ / 2), ‖U x‖ * ‖U' x‖ := by
    intro i _
    have h := sobolev_normsq U U' (p i) δ hδ (fun x _ => hderiv x) hU'c.continuousOn
    rwa [hinvδ] at h
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- the circle comparisons
  have hp0 : ∀ i ∈ I, 0 ≤ p i := fun i hi =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hp1 : ∀ i ∈ I, p i < 1 := by
    intro i hi
    obtain ⟨h1, _, h3, _⟩ := hmemI i hi
    have : (i.2 : ℝ) < i.1 := by exact_mod_cast h3
    rw [hp]
    exact (div_lt_one (by positivity)).mpr this
  have hsep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → δ ≤ circDist01 (p i) (p j) := by
    intro i hi j hj hij
    obtain ⟨hi1, hi2, hi3, hi4⟩ := hmemI i hi
    obtain ⟨hj1, hj2, hj3, hj4⟩ := hmemI j hj
    have hne : (i.2 : ℝ) / i.1 ≠ (j.2 : ℝ) / j.1 := by
      intro heq
      obtain ⟨hq, hh⟩ := farey_pair_eq hi1 hj1 hi4 hj4 heq
      apply hij
      obtain ⟨q, h⟩ := i
      obtain ⟨q', h'⟩ := j
      simp only at hq hh
      subst hq; subst hh; rfl
    exact farey_circular_spacing hi1 hj1 hi2 hj2 hi3 hj3 hne
  have hG1 := arc_sum_le_circle (fun x => ‖U x‖ ^ 2) (hUc.norm.pow 2)
    (fun x => by simp only [hUper x]) (fun x => sq_nonneg _) δ hδ hδ1 I p hp0 hp1 hsep
  have hG2 := arc_sum_le_circle (fun x => ‖U x‖ * ‖U' x‖) (hUc.norm.mul hU'c.norm)
    (fun x => by simp only [hUper x, hU'per x]) (fun x => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    δ hδ hδ1 I p hp0 hp1 hsep
  have hpar := parseval_translated a M N
  have hcross := cross_term_bound a M N
  have hQ2nn : (0 : ℝ) ≤ (Q : ℝ) ^ 2 := by positivity
  calc (Q : ℝ) ^ 2 * (∑ i ∈ I, ∫ x in (p i - δ / 2)..(p i + δ / 2), ‖U x‖ ^ 2) +
        ∑ i ∈ I, ∫ x in (p i - δ / 2)..(p i + δ / 2), ‖U x‖ * ‖U' x‖
      ≤ (Q : ℝ) ^ 2 * (∫ x in (0 : ℝ)..1, ‖U x‖ ^ 2) +
        ∫ x in (0 : ℝ)..1, ‖U x‖ * ‖U' x‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hG1 hQ2nn) hG2
    _ ≤ (Q : ℝ) ^ 2 * A + 2 * Real.pi * ((N / 2 : ℕ) : ℝ) * A := by
        rw [hpar]; linarith
    _ = ((Q : ℝ) ^ 2 + 2 * Real.pi * ((N / 2 : ℕ) : ℝ)) * A := by ring

/-- **The uniform interface form** `πN + Q²`: since `2⌊N/2⌋ ≤ N`. -/
theorem large_sieve_inequality_uniform (N Q M : ℕ) (hN : 1 ≤ N) (hQ : 1 ≤ Q) (a : ℕ → ℂ)
    (hsupp : ∀ n : ℕ, n ∉ Finset.Ico M (M + N) → a n = 0) :
    ∑ q ∈ Finset.Icc 1 Q, ∑ h ∈ (Finset.range q).filter (fun h => Nat.Coprime h q),
        ‖∑ n ∈ Finset.Ico M (M + N),
          a n * Complex.exp (↑(2 * Real.pi * h * n / q : ℝ) * Complex.I)‖ ^ 2
      ≤ (Real.pi * N + (Q : ℝ) ^ 2) * ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2 := by
  refine (large_sieve_inequality N Q M hN hQ a hsupp).trans ?_
  have hA : 0 ≤ ∑ n ∈ Finset.Ico M (M + N), ‖a n‖ ^ 2 :=
    Finset.sum_nonneg (fun n _ => sq_nonneg _)
  have h2 : 2 * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by
    have : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
    exact_mod_cast this
  refine mul_le_mul_of_nonneg_right ?_ hA
  nlinarith [Real.pi_pos, h2]

end PsiQ2
