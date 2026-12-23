import PsiQ2.SophieGermain.LowerBound.ChenWeight
import PsiQ2.SophieGermain.LowerBound.AnalyticObligations

/-!
# The switched distribution, in the form the switched sieve consumes (Brief 75, WS1)

**Conditional file.** It registers `switchedDistribution_obligation`, which is not proved
here; Brief 76 is to derive it from `siegelWalfisz_obligation`.

The instance is [MS2017] Appendix A for `L₁(n) = n + 1`, `L₂(n) = 2n + 3`,
`n ∈ [x, 2x)`, `ε = 1/1000` (§32.1 of the large-sieve notes). The switched sequence is
weighted by **representations**: `a_j(x, m)` is the number of prime triples
`(p₁, p₂, p₃)` with `p₁p₂p₃ = m` in the range of `T_j`, the library's
`chenTriplesSmall` (`j = 0`, the paper's `T₁`) and `chenTriplesLarge` (`j = 1`, the
paper's `T₂`) at the natural thresholds `z = ⌈x^{1/10}⌉`, `y = ⌈x^{997/3000}⌉` and
`N = 4x + 3`. For an integer `q`, `z ⩽ q ↔ x^{1/10} ⩽ q` and `q < y ↔ q < x^{997/3000}`
(`le_zN_iff`, `lt_yN_iff`), so these are the real thresholds of `msInB1`, `msInB2` at
`ε = 1/1000`.
-/

namespace PsiQ2.SwitchedDistribution

open Finset Filter Real

/-! ### The thresholds -/

/-- `z = ⌈x^{1/10}⌉`. -/
noncomputable def zN (x : ℕ) : ℕ := ⌈(x : ℝ) ^ ((1 : ℝ) / 10)⌉₊

/-- `y = ⌈x^{997/3000}⌉`, with `997/3000 = 1/3 − 1/1000`. -/
noncomputable def yN (x : ℕ) : ℕ := ⌈(x : ℝ) ^ ((997 : ℝ) / 3000)⌉₊

/-- `N = 4x + 3 = L₂(2x)`. -/
def NS (x : ℕ) : ℕ := 4 * x + 3

theorem le_zN_iff {x q : ℕ} : zN x ≤ q ↔ (x : ℝ) ^ ((1 : ℝ) / 10) ≤ q := Nat.ceil_le

theorem lt_yN_iff {x q : ℕ} : q < yN x ↔ (q : ℝ) < (x : ℝ) ^ ((997 : ℝ) / 3000) := Nat.lt_ceil

theorem le_yN_iff {x q : ℕ} : yN x ≤ q ↔ (x : ℝ) ^ ((997 : ℝ) / 3000) ≤ q := Nat.ceil_le

/-! ### The switched weights -/

/-- The triples of `T_j` with product `m`: `chenTriplesSmall` for `j = 0` (the paper's
`T₁`, weight `½` in Chen's sum) and `chenTriplesLarge` for `j = 1` (the paper's `T₂`). -/
noncomputable def switchedTriples (j : Fin 2) (x m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  if j = 0 then chenTriplesSmall (zN x) (yN x) (NS x) m
  else chenTriplesLarge (zN x) (yN x) (NS x) m

/-- `a_j(x, m)`, the number of representations of `m` in the range of `T_j`. -/
noncomputable def switchedA (j : Fin 2) (x m : ℕ) : ℕ := (switchedTriples j x m).card

/-- The values `m = L₂(n) = 2n + 3`, `n ∈ [x, 2x)`: the interval `[2x + 3, 4x + 3)`. -/
def switchedValues (x : ℕ) : Finset ℕ := Ico (2 * x + 3) (4 * x + 3)

/-- `W_j(x) = Σ_{2x+3 ⩽ m < 4x+3} a_j(x, m)`, the paper's `X_j` with the triple
weighting. -/
noncomputable def switchedW (j : Fin 2) (x : ℕ) : ℕ :=
  ∑ m ∈ switchedValues x, switchedA j x m

/-- `W_j^{(r)}(x)`: the same sum over the `m` coprime to `r`. -/
noncomputable def switchedWCoprime (j : Fin 2) (x r : ℕ) : ℕ :=
  ∑ m ∈ (switchedValues x).filter (fun m => Nat.Coprime m r), switchedA j x m

/-- The class sum `Σ_{m ≡ 1 (mod 2r)} a_j(x, m)`. With `m = 2n + 3`, `m ≡ 1 (mod 2r)`
is `r ∣ n + 1 = L₁(n)`, so this is the switched count of Hypothesis 6.3(2) with the
triple weighting, for every `r`, even `r` included. -/
noncomputable def switchedClass (j : Fin 2) (x r : ℕ) : ℕ :=
  ∑ m ∈ (switchedValues x).filter (fun m => m ≡ 1 [MOD 2 * r]), switchedA j x m

/-- The level `D = x^{1/2 − 1/1000} = x^{499/1000}`. -/
noncomputable def switchedLevel (x : ℕ) : ℝ := (x : ℝ) ^ ((499 : ℝ) / 1000)

/-- The remainder sum `Σ_{r ⩽ D squarefree} |Σ_{m ≡ 1 (2r)} a_j − W_j^{(r)}/φ(2r)|`. -/
noncomputable def switchedRemSum (j : Fin 2) (x : ℕ) : ℝ :=
  ∑ r ∈ (Icc 1 ⌊switchedLevel x⌋₊).filter Squarefree,
    |(switchedClass j x r : ℝ) - (switchedWCoprime j x r : ℝ) / (Nat.totient (2 * r) : ℝ)|

theorem mem_switchedTriples_zero {x m p₁ p₂ p₃ : ℕ} :
    (p₁, p₂, p₃) ∈ switchedTriples 0 x m ↔
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ * p₂ * p₃ = m ∧
      zN x ≤ p₁ ∧ p₁ < yN x ∧ yN x ≤ p₂ ∧ p₁ * p₂ ^ 2 ≤ NS x ∧ zN x ≤ p₃ ∧
      p₁ ≤ m ∧ p₂ ≤ m ∧ p₃ ≤ m := by
  simp only [switchedTriples]
  exact mem_chenTriplesSmall

theorem mem_switchedTriples_one {x m p₁ p₂ p₃ : ℕ} :
    (p₁, p₂, p₃) ∈ switchedTriples 1 x m ↔
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ * p₂ * p₃ = m ∧
      yN x ≤ p₁ ∧ p₁ ≤ p₂ ∧ p₁ * p₂ ^ 2 ≤ NS x ∧ zN x ≤ p₃ ∧
      p₁ ≤ m ∧ p₂ ≤ m ∧ p₃ ≤ m := by
  simp only [switchedTriples, (by decide : (1 : Fin 2) ≠ 0), ite_false]
  exact mem_chenTriplesLarge

/-- The real-threshold reading of `T₁`'s triples: `msInB1`'s constraints at `ε = 1/1000`. -/
theorem mem_switchedTriples_zero_real {x m p₁ p₂ p₃ : ℕ} :
    (p₁, p₂, p₃) ∈ switchedTriples 0 x m ↔
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ * p₂ * p₃ = m ∧
      (x : ℝ) ^ ((1 : ℝ) / 10) ≤ p₁ ∧ (p₁ : ℝ) < (x : ℝ) ^ ((997 : ℝ) / 3000) ∧
      (x : ℝ) ^ ((997 : ℝ) / 3000) ≤ p₂ ∧ ((p₂ : ℝ) ^ 2 * p₁ ≤ 4 * x + 3) ∧
      (x : ℝ) ^ ((1 : ℝ) / 10) ≤ p₃ := by
  rw [mem_switchedTriples_zero, le_zN_iff, lt_yN_iff, le_yN_iff, le_zN_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -, -⟩
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9⟩
    have : ((p₁ * p₂ ^ 2 : ℕ) : ℝ) ≤ ((NS x : ℕ) : ℝ) := by exact_mod_cast h8
    push_cast [NS] at this
    linarith
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    have hp1 := h1.pos
    have hp2 := h2.pos
    have hp3 := h3.pos
    refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h9, ?_, ?_, ?_⟩
    · have : ((p₁ * p₂ ^ 2 : ℕ) : ℝ) ≤ ((NS x : ℕ) : ℝ) := by push_cast [NS]; linarith
      exact_mod_cast this
    · rw [← h4, mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hp2 hp3)
    · rw [← h4]; exact (Nat.le_mul_of_pos_left _ hp1).trans (Nat.le_mul_of_pos_right _ hp3)
    · rw [← h4]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hp1 hp2)

/-- The real-threshold reading of `T₂`'s triples: `msInB2`'s constraints at `ε = 1/1000`. -/
theorem mem_switchedTriples_one_real {x m p₁ p₂ p₃ : ℕ} :
    (p₁, p₂, p₃) ∈ switchedTriples 1 x m ↔
      p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₁ * p₂ * p₃ = m ∧
      (x : ℝ) ^ ((997 : ℝ) / 3000) ≤ p₁ ∧ p₁ ≤ p₂ ∧ ((p₂ : ℝ) ^ 2 * p₁ ≤ 4 * x + 3) ∧
      (x : ℝ) ^ ((1 : ℝ) / 10) ≤ p₃ := by
  rw [mem_switchedTriples_one, le_yN_iff, le_zN_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, -, -, -⟩
    refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8⟩
    have : ((p₁ * p₂ ^ 2 : ℕ) : ℝ) ≤ ((NS x : ℕ) : ℝ) := by exact_mod_cast h7
    push_cast [NS] at this
    linarith
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    have hp1 := h1.pos
    have hp2 := h2.pos
    have hp3 := h3.pos
    refine ⟨h1, h2, h3, h4, h5, h6, ?_, h8, ?_, ?_, ?_⟩
    · have : ((p₁ * p₂ ^ 2 : ℕ) : ℝ) ≤ ((NS x : ℕ) : ℝ) := by push_cast [NS]; linarith
      exact_mod_cast this
    · rw [← h4, mul_assoc]; exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hp2 hp3)
    · rw [← h4]; exact (Nat.le_mul_of_pos_left _ hp1).trans (Nat.le_mul_of_pos_right _ hp3)
    · rw [← h4]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos hp1 hp2)

/-- `m ≡ 1 (mod 2r)` for `m = 2n + 3` is `r ∣ n + 1`: the class sum is the switched count
with the modulus on `L₁(n) = n + 1`. -/
theorem modEq_one_iff_dvd (n r : ℕ) : 2 * n + 3 ≡ 1 [MOD 2 * r] ↔ r ∣ n + 1 := by
  have h : 2 * n + 3 = 2 * (n + 1) + 1 := by ring
  rw [h, Nat.ModEq, Nat.add_mod, Nat.mul_mod_mul_left]
  constructor
  · intro hm
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr; simp at hm
    have h1 : 1 % (2 * r) = 1 ∨ r = 1 ∨ 2 * r ≤ 1 := by
      rcases Nat.lt_or_ge 1 (2 * r) with h | h
      · exact Or.inl (Nat.mod_eq_of_lt h)
      · exact Or.inr (Or.inr h)
    rcases h1 with h1 | h1 | h1
    · rw [h1] at hm
      have hlt : 2 * ((n + 1) % r) < 2 * r := by
        have := Nat.mod_lt (n + 1) hr; omega
      rw [Nat.mod_eq_of_lt (by omega : 2 * ((n + 1) % r) + 1 < 2 * r)] at hm
      exact Nat.dvd_of_mod_eq_zero (by omega)
    · subst h1; exact one_dvd _
    · omega
  · intro hd
    rw [Nat.mod_eq_zero_of_dvd hd]
    simp

end PsiQ2.SwitchedDistribution

namespace PsiQ2

open SwitchedDistribution

/-- **OBLIGATION: the switched distribution** (Brief 75; [MS2017] Hypothesis 6.3(2) at
the instance, in the form the switched sieve consumes). For `j = 0, 1` (the paper's `T₁`,
`T₂`) and every `A > 0`, eventually in `x`,
`Σ_{r ⩽ x^{1/2−1/1000}, r squarefree} |Σ_{m ≡ 1 (2r)} a_j(x, m) − W_j^{(r)}(x)/φ(2r)| ⩽
x/(log x)^A`.

*Why this form* (Brief 74 WS0(d), §31.1 and §32.1). The switched sieve of [MS2017] A.4
sifts by **all** primes below `x^{1/6}`, the prime 2 included, at density `1/φ(2d)`; only
then does the factor `u₂/φ(u₂) = 2` of `X_j` cancel and give the printed
`(3/5)F(3)δ(B_j)` term. It therefore needs remainders at even moduli. The registered
`almostPrimeDistribution_obligation` (Hypothesis 6.3(2) as printed at this instance,
Brief 48) sums over odd moduli only; it is faithful, but it does not supply that.

*Relation to Hypothesis 6.3(2).* For odd `r` this is 6.3(2) at the instance in substance,
with four differences, each recorded in §32.2:
* absolute values summed over `r` (as the linear sieve's Axiom 3 consumes) instead of a
  well-factorable weight `λ_r`, a strengthening;
* the triple weighting `a_j` instead of the indicator of `B_j` (they differ by
  `o(x/log x)`, §32.1 item 1);
* the main term over the `m` coprime to `r`, which is what orthogonality of characters
  mod `2r` produces; it differs from the printed total `X_j/φ(2r)` by the `m` sharing a
  prime `q ∈ [x^{1/10}, x^{1/6})` with `r`, a negligible amount;
* the saving `(log x)^{-A}` for every `A` instead of `(log x)^{-10}`, and all squarefree
  `r` (even ones included) instead of odd `r`.

*What kind of statement it is.* `a_j = α ∗ β` restricted to an interval, with `α`
supported on products `p₁p₂ ∈ [x^{1/5}, x^{2/3}]` and `β` on primes `p₃`, so this is a
Bombieri–Vinogradov theorem for a bilinear convolution at level `x^{1/2−ε}`. Statements
of this kind are classical (Motohashi's and Bombieri–Friedlander–Iwaniec's
generalisations of Bombieri–Vinogradov to convolutions); no such source was opened for
this brief, so none is cited for the exact form. Brief 76 is to derive it from
`siegelWalfisz_obligation`, through the chapter-26 machinery already in the library.

Not proved here. -/
def switchedDistribution_obligation : Prop :=
  ∀ j : Fin 2, ∀ A : ℝ, 0 < A → ∀ᶠ x : ℕ in Filter.atTop, switchedRemSum j x ≤ x / Real.log x ^ A

end PsiQ2
