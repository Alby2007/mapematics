import PsiQ2.SophieGermain.NTConnection

/-!
# Conditional dyadic density for Sophie Germain primes

`SGDyadic` is a named unproved hypothesis.  Every use in this track is explicit
and remains inside files whose names begin with `Conditional`.
-/

namespace PsiQ2

open Filter

/-- Positive lower density of Sophie Germain primes in every sufficiently large
dyadic interval.  This is an explicit hypothesis, not a proved theorem. -/
def SGDyadic : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,
    c * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤
      (piSG (2 * x) : ℝ) - (piSG x : ℝ)

/-- Positive dyadic density eventually puts a Sophie Germain prime in every
interval `(q, 2q)`. -/
theorem eventually_sg_interval_of_sgDyadic (hd : SGDyadic) :
    ∀ᶠ q : ℕ in atTop,
      ∃ p : ℕ, IsSophieGermain p ∧ q < p ∧ p < 2 * q := by
  obtain ⟨c, hc, hev⟩ := hd
  filter_upwards [hev, eventually_ge_atTop 2] with q hq_density hq2
  have hqpos : 0 < (q : ℝ) := by
    have hq2real : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    linarith
  have hlogpos : 0 < Real.log (q : ℝ) := by
    have hq2real : (2 : ℝ) ≤ q := by exact_mod_cast hq2
    exact Real.log_pos (by linarith)
  have hlower_pos : 0 < c * (q : ℝ) / (Real.log (q : ℝ)) ^ 2 :=
    div_pos (mul_pos hc hqpos) (pow_pos hlogpos 2)
  have hdiff_pos : 0 < (piSG (2 * q) : ℝ) - (piSG q : ℝ) :=
    lt_of_lt_of_le hlower_pos hq_density
  have hlt_real : (piSG q : ℝ) < piSG (2 * q) := by linarith
  have hlt_nat : piSG q < piSG (2 * q) := by exact_mod_cast hlt_real
  have hqle : q ≤ 2 * q := by omega
  obtain ⟨p, hsg, hqp, hp_le⟩ :=
    exists_sophieGermain_gt_le_of_piSG_lt hqle hlt_nat
  have hp_ne_endpoint : p ≠ 2 * q := by
    intro heq
    have h2dvd : 2 ∣ p := by
      rw [heq]
      exact dvd_mul_right 2 q
    have h2prime : Nat.Prime 2 := by norm_num
    have hp_eq_two := (Nat.prime_dvd_prime_iff_eq h2prime hsg.1).mp h2dvd
    omega
  exact ⟨p, hsg, hqp, lt_of_le_of_ne hp_le hp_ne_endpoint⟩

/-- Consequently, positive dyadic density implies `NT q` eventually.  The
witness is in fact the interval clause of `NT`, not either explicit small
progression clause. -/
theorem eventually_NT_of_sgDyadic (hd : SGDyadic) :
    ∀ᶠ q : ℕ in atTop, NT q := by
  filter_upwards [eventually_sg_interval_of_sgDyadic hd] with q hq
  obtain ⟨p, hsg, hqp, hp_lt⟩ := hq
  exact Or.inl (Or.inr (Or.inr ⟨p, hsg.1, hqp, hp_lt, hsg.2⟩))

end PsiQ2
