import PsiQ2.GeneralQ.TauArithmetic

/-!
# Second-family witness arithmetic

This module machine-checks the numerical part of Proposition 9′ of the
group-theory paper for the second family `(C_p ⋊ C_ℓ) × C_{q²}`: when a prime
`q ≥ 13` has primes `ℓ, p` with `q < ℓ`, `ℓ ∣ p - 1`, and `2p ≤ q²`, the
Sophie Germain configuration value exceeds `tau q`, hence every maximal
configuration value.

The module is an interface, not an existence theorem. It never exhibits
`ℓ` or `p`, imports no computed witness, and performs no primality search.
The uniform existence statement is a named propositional input consumed only
by the explicitly conditional endpoint.
-/

namespace PsiQ2

universe u

/-- A second-family witness at `q`: primes `ℓ` and `p` with `q < ℓ`,
`ℓ ∣ p - 1`, and the size condition `2p ≤ q²`. This is only a predicate;
this module proves no instance of it. -/
def HasSecondFamilyWitness (q : ℕ) : Prop :=
  ∃ ℓ p : ℕ, ℓ.Prime ∧ q < ℓ ∧ p.Prime ∧ ℓ ∣ p - 1 ∧ 2 * p ≤ q ^ 2

/-- The uniform arithmetic input that every prime `q ≥ q₀` has a
second-family witness.

In the literature this input is true for every sufficiently large `q₀`:
Fouvry's large-prime-factor theorem gives the tail ineffectively, while
Akbary–Hambrook gives an effective but astronomically large explicit range.
Neither analytic theorem is proved in this repository, and this definition
itself proves nothing. It names precisely the propositional input used by
the conditional endpoint. -/
def SecondFamilyWitnessesFrom (q₀ : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q₀ ≤ q → HasSecondFamilyWitness q


/-- The first strict step: adding the positive Sophie Germain correction term
strictly raises `u p 1`. Only positivity of `psiC ℓ` and the proved bound
`u p 1 < 1` are used. -/
lemma u_prime_one_lt_sgConfigValue {ℓ p : ℕ} (hℓ : ℓ.Prime) (hp : p.Prime) :
    u p 1 < sgConfigValue ℓ p := by
  have hu1 : u p 1 < 1 := sg_u_prime_one_lt_one hp
  have hnum : 0 < 1 - u p 1 := sub_pos.mpr hu1
  have hpsiNat : 0 < psiC ℓ := psiC_pos hℓ.ne_zero
  have hpsi : (0 : ℚ) < (psiC ℓ : ℚ) := by exact_mod_cast hpsiNat
  have hfrac : 0 < (1 - u p 1) / (psiC ℓ : ℚ) := div_pos hnum hpsi
  rw [sgConfigValue]
  linarith

/-- The second strict step: at prime `p`, the exact closed form of `u p 1`
is strictly larger than `1/p`. -/
lemma one_div_lt_u_prime_one {p : ℕ} (hp : p.Prime) :
    (1 / (p : ℚ)) < u p 1 := by
  rw [u_prime_one_eq hp]
  have hppos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hden : 0 < (p : ℚ) ^ 2 - p + 1 := by
    nlinarith [sq_nonneg ((p : ℚ) - 1), hppos]
  rw [div_lt_div_iff₀ hppos hden]
  nlinarith [hp1]

/-- The shifted-cubic endpoint certificate: for `q ≥ 13`,
`tau q < 2/q²`. The numerator of the difference is
`(q - 13)³ + 29(q - 13)² + 228(q - 13) + 254`. -/
theorem tau_lt_two_div_sq {q : ℕ} (h13 : 13 ≤ q) :
    tau q < 2 / (q : ℚ) ^ 2 := by
  have hqposNat : 0 < q := by omega
  rw [tau_eq_closed hqposNat]
  set x : ℚ := (q : ℚ)
  have hx13 : (13 : ℚ) ≤ x := by
    dsimp [x]
    exact_mod_cast h13
  have hxpos : 0 < x := by linarith
  have ht0 : 0 ≤ x - 13 := by linarith
  have hnumpos : 0 < x ^ 3 - 10 * x ^ 2 - 19 * x - 6 := by
    have hshift : x ^ 3 - 10 * x ^ 2 - 19 * x - 6 =
        (x - 13) ^ 3 + 29 * (x - 13) ^ 2 + 228 * (x - 13) + 254 := by ring
    rw [hshift]
    have h2 := pow_nonneg ht0 2
    have h3 := pow_nonneg ht0 3
    nlinarith
  have hdenpos : 0 < 2 * x ^ 4 * (x ^ 2 + 3 * x + 3) := by positivity
  have hdiff : 2 / x ^ 2 -
        (4 * x ^ 4 + 11 * x ^ 3 + 22 * x ^ 2 + 19 * x + 6) /
          (2 * x ^ 4 * (x ^ 2 + 3 * x + 3)) =
      (x ^ 3 - 10 * x ^ 2 - 19 * x - 6) /
        (2 * x ^ 4 * (x ^ 2 + 3 * x + 3)) := by
    field_simp
    ring
  have hfracpos : 0 < 2 / x ^ 2 -
      (4 * x ^ 4 + 11 * x ^ 3 + 22 * x ^ 2 + 19 * x + 6) /
        (2 * x ^ 4 * (x ^ 2 + 3 * x + 3)) := by
    rw [hdiff]
    exact div_pos hnumpos hdenpos
  exact sub_pos.mp hfracpos

/-- The non-strict middle step supplied by the size condition
`2p ≤ q²`: cross-multiplication gives `2/q² ≤ 1/p`. -/
lemma two_div_sq_le_one_div_of_witness_size {q p : ℕ}
    (hq : q.Prime) (hp : p.Prime) (hsize : 2 * p ≤ q ^ 2) :
    (2 : ℚ) / (q : ℚ) ^ 2 ≤ 1 / (p : ℚ) := by
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hppos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hq2pos : 0 < (q : ℚ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hq2pos hppos]
  have hcast : (2 : ℚ) * (p : ℚ) ≤ (q : ℚ) ^ 2 := by
    exact_mod_cast hsize
  nlinarith

/-- The assembled four-step comparison. The hypotheses `q < ℓ` and
`ℓ ∣ p - 1` are not needed in the numerical chain itself; they are retained
here because they are exactly what makes the value a second-family
configuration value in the consumption theorem. -/
theorem tau_lt_sgConfigValue_of_witness {q ℓ p : ℕ}
    (hq : q.Prime) (h13 : 13 ≤ q)
    (hℓ : ℓ.Prime) (_hqℓ : q < ℓ) (hp : p.Prime)
    (_hdiv : ℓ ∣ p - 1) (hsize : 2 * p ≤ q ^ 2) :
    tau q < sgConfigValue ℓ p := by
  have htau := tau_lt_two_div_sq h13
  have hmid := two_div_sq_le_one_div_of_witness_size hq hp hsize
  have hu := one_div_lt_u_prime_one hp
  have hsg := u_prime_one_lt_sgConfigValue hℓ hp
  have htau_inv : tau q < 1 / (p : ℚ) := htau.trans_le hmid
  exact htau_inv.trans (hu.trans hsg)


/-- Proposition 9′ for the second family, at the configuration-maximum
interface: a second-family witness makes `tau q` smaller than every maximal
configuration value. The witness is an explicit hypothesis; this theorem
does not prove that one exists. -/
theorem tau_lt_configMax_of_secondFamilyWitness {q : ℕ} {c : ℚ}
    (hq : q.Prime) (h13 : 13 ≤ q)
    (hc : IsConfigMax q c) (hw : HasSecondFamilyWitness q) :
    tau q < c := by
  rcases hw with ⟨ℓ, p, hℓ, hqℓ, hp, hdiv, hsize⟩
  have hlt := tau_lt_sgConfigValue_of_witness hq h13 hℓ hqℓ hp hdiv hsize
  have hconf : IsGeneralQConfigurationValue q (sgConfigValue ℓ p) := by
    exact Or.inr ⟨ℓ, p, hℓ, hqℓ, hp, hdiv, rfl⟩
  have hle : sgConfigValue ℓ p ≤ c := hc.2 _ hconf
  exact hlt.trans_le hle


/-- The sharp general-`q` frontier theorem with the numerical input supplied
by a second-family witness. This endpoint uses no uniform existence input:
the witness for this particular `q` remains explicit in the theorem type,
and the theorem does not prove that such a witness exists. -/
theorem generalQ_sharp_of_largeFactorWitness (q : ℕ) (hq : q.Prime) (h13 : 13 ≤ q)
    (hw : HasSecondFamilyWitness q) (c : ℚ) (hc : IsConfigMax q c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsGeneralQExtremal q c G) := by
  have htau : tau q < c := tau_lt_configMax_of_secondFamilyWitness hq h13 hc hw
  exact generalQ_sharp_of_tau q hq (by omega) c hc htau G

/-- The explicitly conditional sharp theorem obtained from the named uniform
input `SecondFamilyWitnessesFrom q₀`. This is the only endpoint in this
module that consumes that input; it does not prove the input, any instance
of it, or any second-family witness. -/
theorem generalQ_sharp_of_secondFamilyWitnesses (q₀ q : ℕ)
    (hq : q.Prime) (h13 : 13 ≤ q) (hq0 : q₀ ≤ q)
    (hinput : SecondFamilyWitnessesFrom q₀)
    (c : ℚ) (hc : IsConfigMax q c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsGeneralQExtremal q c G) := by
  exact generalQ_sharp_of_largeFactorWitness q hq h13 (hinput q hq hq0) c hc G

end PsiQ2
