import PsiQ2.SophieGermain.LowerBound.ChenMargin
import PsiQ2.SophieGermain.LowerBound.MertensTwoSided

/-!
# The linear sieve as one registered obligation (Brief 74, WS1)

**Conditional file.** `linearSieve_obligation` is a named hypothesis: the linear sieve
(Iwaniec's beta sieve at dimension `κ = 1`) as stated, without proof, in Koukoulopoulos,
*The Distribution of Prime Numbers* (GSM 203), p. 202, under his Axioms 1–3
(pp. 185–188). It is **not proved here**. The book points to Friedlander–Iwaniec ch. 11
for the proof; that source was not opened.

The registration follows the fidelity rule of Briefs 66–67: the printed theorem must
imply the registered `Prop`. Hypotheses are only added, ranges only restricted, and
the printed `o(1)` is read in its weakest form (a fixed family, a fixed `u`, one
constant in Axiom 2, `∀ η > 0, eventually`). The sieve functions are given by Brief 73's
closed forms: `F = 2e^γ·sieveF0`, `f = 2e^γ·sieveSmallF0`, whose consistency with the
printed delay-differential system is `ChenMargin`'s WS3. The reading, item by item, is
§31.2 of `docs/sg_character_large_sieve.md`.

Also here: `linearSieveHyp_nonvacuous`, one family satisfying every hypothesis (the
integers of `[1, x]` sifted by the odd primes up to `log x`, at `u = 2`). It shows the
hypotheses are consistent. It is a sanity check, not a proof of any case of the
obligation.
-/

namespace PsiQ2

open Finset Filter Real

namespace LinearSieve

/-- The sifted sum `S(A, P) = Σ_{n ∈ [1, N], (n, P) = 1} a_n`: the sequence is supported
on `[1, N]`, and `(n, P) = 1` is written as "no prime of `P` divides `n`". -/
noncomputable def siftedSum (a : ℕ → ℝ) (N : ℕ) (P : Finset ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 N).filter (fun n => ∀ p ∈ P, ¬ p ∣ n), a n

/-- `A_d = Σ_{n ∈ [1, N], d | n} a_n`. -/
noncomputable def divSum (a : ℕ → ℝ) (N d : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 N).filter (fun n => d ∣ n), a n

/-- The Axiom 1 remainder at the squarefree divisor `d = ∏_{p ∈ S} p` of `P`:
`r_d = A_d − X·∏_{p ∈ S} δ(p)`, with `δ(p) = ν(p)/p` the density. Axiom 1 is then the
definition of `r_d`; its content is carried by Axiom 3. -/
noncomputable def sieveRemainder (a : ℕ → ℝ) (N : ℕ) (X : ℝ) (δ : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  divSum a N (∏ p ∈ S, p) - X * ∏ p ∈ S, δ p

/-- `V = ∏_{p ∈ P} (1 − δ(p))`. -/
noncomputable def sieveV (δ : ℕ → ℝ) (P : Finset ℕ) : ℝ := ∏ p ∈ P, (1 - δ p)

/-- **The hypotheses of the linear sieve, for one family** indexed by `x : ℕ`:
sequences `a x` on `[1, N x]`, sifting sets `P x`, one density `δ`, mains `X x`,
`P x ⊆ [1, y x]`, the level `D = (y x)^u`, and the Axiom 2 constant `C`.
- nonnegative weights (GSM 203 p. 185);
- `P x` a set of primes in `[1, y x]` (p. 202: `P ⊆ [1, y]`);
- `0 ⩽ δ(p) < 1` on `P x` (Axiom 1: `ν(p) < p`);
- Axiom 2 at `κ = 1` with one constant `C` for the whole family (p. 187), required for
  all `3/2 ⩽ y₁ ⩽ y₂` (equivalent to the printed `y₂ ⩽ max P`);
- `y x → ∞` and `X x → ∞` (the printed `D, X → ∞`, with `u` fixed);
- `D ⩽ X` eventually (added);
- Axiom 3 with `m = 1` at the level `D`, required **for every** `A > 0` (added: the
  print leaves `A` unspecified, and the statement needs the remainders to be
  `o(X·V)`). -/
def LinearSieveHyp (N : ℕ → ℕ) (a : ℕ → ℕ → ℝ) (P : ℕ → Finset ℕ) (δ : ℕ → ℝ)
    (X y : ℕ → ℝ) (u C : ℝ) : Prop :=
  (∀ x n, 0 ≤ a x n) ∧
  (∀ x, ∀ p ∈ P x, p.Prime ∧ (p : ℝ) ≤ y x) ∧
  (∀ x, ∀ p ∈ P x, 0 ≤ δ p ∧ δ p < 1) ∧
  0 ≤ C ∧
  (∀ x, ∀ y₁ y₂ : ℝ, 3 / 2 ≤ y₁ → y₁ ≤ y₂ →
    ∏ p ∈ (P x).filter (fun p : ℕ => y₁ < (p : ℝ) ∧ (p : ℝ) ≤ y₂), (1 - δ p)⁻¹ ≤
      (1 + C / Real.log y₁) * (Real.log y₂ / Real.log y₁)) ∧
  Tendsto y atTop atTop ∧
  Tendsto X atTop atTop ∧
  (∀ᶠ x in atTop, y x ^ u ≤ X x) ∧
  (∀ A : ℝ, 0 < A → ∀ᶠ x in atTop,
    ∑ S ∈ (P x).powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ y x ^ u),
      |sieveRemainder (a x) (N x) (X x) δ S| ≤ X x / Real.log (X x) ^ A)

/-- The conclusion of the linear sieve for one family at one `u`, in the family form of
the printed `o(1)`: for every `η > 0`, eventually
`X·V·(f(u) − η) ⩽ S ⩽ X·V·(F(u) + η)`, with `f = 2e^γ·sieveSmallF0` for `u ∈ [2, 6]` and
`F = 2e^γ·sieveF0` for `u ∈ [1, 5]`. -/
def LinearSieveConcl (N : ℕ → ℕ) (a : ℕ → ℕ → ℝ) (P : ℕ → Finset ℕ) (δ : ℕ → ℝ)
    (X : ℕ → ℝ) (u : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ x in atTop,
    (2 ≤ u → u ≤ 6 →
      X x * sieveV δ (P x) * (2 * Real.exp Real.eulerMascheroniConstant *
        ChenMargin.sieveSmallF0 u - η) ≤ siftedSum (a x) (N x) (P x)) ∧
    (1 ≤ u → u ≤ 5 →
      siftedSum (a x) (N x) (P x) ≤ X x * sieveV δ (P x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveF0 u + η))

end LinearSieve

open LinearSieve

/-- **OBLIGATION: the linear sieve** (GSM 203 p. 202, Iwaniec's beta sieve at `κ = 1`,
stated in the book without proof; Friedlander–Iwaniec ch. 11 not opened). For every
family satisfying Axioms 1–3 in the form `LinearSieveHyp` (dimension `κ = 1`, `m = 1`,
`P ⊆ [1, y]`, level `D = y^u`), the printed inequalities
`f(u) + o(1) ⩽ S(A, P)/(X·Π(1 − ν(p)/p)) ⩽ F(u) + o(1)` hold as `D, X → ∞`, in the
family form `LinearSieveConcl`, for the lower bound at `u ∈ [2, 6]` and the upper
bound at `u ∈ [1, 5]`.

*The fidelity reading* (§31.2 of `docs/sg_character_large_sieve.md`): the factor `X`
missing from the printed quotient is restored (`docs/corrections.md`); hypotheses
added: Axiom 3 for every `A > 0`, and `D ⩽ X`; ranges restricted to the bounded `u`
used; the `o(1)` read for one family at a time, with no uniformity across families or
in `u`; `ν` independent of `x`. `F`, `f` are the closed forms of `ChenMargin`, checked
against the printed system there (existence only; uniqueness is not formalised).

**Not proved here.** Every theorem that uses it says so. It is a classical theorem,
registered so that its use is explicit. -/
def linearSieve_obligation : Prop :=
  ∀ (N : ℕ → ℕ) (a : ℕ → ℕ → ℝ) (P : ℕ → Finset ℕ) (δ : ℕ → ℝ) (X y : ℕ → ℝ) (u C : ℝ),
    LinearSieveHyp N a P δ X y u C → LinearSieveConcl N a P δ X u

namespace LinearSieve

/-! ### Non-vacuity: one family satisfying every hypothesis -/

open MertensTwoSided

/-- The odd primes up to `log x`. -/
noncomputable def oddPrimesUpToLog (x : ℕ) : Finset ℕ :=
  (range (⌊Real.log x⌋₊ + 1)).filter fun p => p.Prime ∧ p ≠ 2

theorem mem_oddPrimesUpToLog {x p : ℕ} :
    p ∈ oddPrimesUpToLog x ↔ p ≤ ⌊Real.log x⌋₊ ∧ p.Prime ∧ p ≠ 2 := by
  unfold oddPrimesUpToLog
  rw [mem_filter, mem_range, Nat.lt_succ_iff]

/-- The witness density `δ(p) = 1/p`. -/
noncomputable def witnessDensity (p : ℕ) : ℝ := 1 / p

/-- `A_d` for the integers of `[1, x]` is `⌊x/d⌋`. -/
theorem divSum_one (x d : ℕ) : divSum (fun _ => (1 : ℝ)) x d = ((x / d : ℕ) : ℝ) := by
  unfold divSum
  rw [sum_const, nsmul_eq_mul, mul_one]
  congr 1
  rw [← Nat.Ioc_filter_dvd_card_eq_div]
  congr 1

/-- `|⌊x/d⌋ − x/d| ⩽ 1`. -/
theorem abs_floor_div_sub_le (x d : ℕ) (hd : 0 < d) :
    |((x / d : ℕ) : ℝ) - (x : ℝ) / d| ≤ 1 := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have h1 : ((x / d : ℕ) : ℝ) ≤ (x : ℝ) / d := by
    rw [le_div_iff₀ hd']; exact_mod_cast Nat.div_mul_le_self x d
  have h2 : (x : ℝ) / d < ((x / d : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hd']
    have : x < x / d * d + d := Nat.lt_div_mul_add hd
    have : (x : ℝ) < ((x / d : ℕ) : ℝ) * d + d := by exact_mod_cast this
    linarith
  rw [abs_le]; constructor <;> linarith

theorem log_natCast_nonneg_witness (x : ℕ) : 0 ≤ Real.log x := Real.log_natCast_nonneg x

/-- Axiom 2 for the witness: `(1 − 1/p)⁻¹ ⩽ (1 − 1/(p − 1))⁻¹` on odd primes, then
`prod_inv_one_sub_le`. -/
theorem witness_axiom2 (x : ℕ) (y₁ y₂ : ℝ) (h1 : 3 / 2 ≤ y₁) (h12 : y₁ ≤ y₂) :
    ∏ p ∈ (oddPrimesUpToLog x).filter (fun p : ℕ => y₁ < (p : ℝ) ∧ (p : ℝ) ≤ y₂),
        (1 - witnessDensity p)⁻¹ ≤
      (1 + dimConst / Real.log y₁) * (Real.log y₂ / Real.log y₁) := by
  set T := (oddPrimesUpToLog x).filter (fun p : ℕ => y₁ < (p : ℝ) ∧ (p : ℝ) ≤ y₂)
  have hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ y₁ < p ∧ (p : ℝ) ≤ y₂ := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
    obtain ⟨-, hpr, hp2'⟩ := mem_oddPrimesUpToLog.mp hp1
    exact ⟨hpr, hp2', hp2.1, hp2.2⟩
  refine le_trans ?_ (prod_inv_one_sub_le y₁ y₂ h1 h12 T hT)
  refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
  · have h3 : (3 : ℝ) ≤ p := by
      have := (hT p hp).1.two_le; have := (hT p hp).2.1
      exact_mod_cast (by omega : 3 ≤ p)
    unfold witnessDensity
    have : 0 < 1 - 1 / (p : ℝ) := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    positivity
  · have h3 : (3 : ℝ) ≤ p := by
      have := (hT p hp).1.two_le; have := (hT p hp).2.1
      exact_mod_cast (by omega : 3 ≤ p)
    unfold witnessDensity
    have ha : 0 < 1 - 1 / ((p : ℝ) - 1) := by
      rw [sub_pos, div_lt_one (by linarith)]; linarith
    refine inv_anti₀ ha ?_
    have : 1 / (p : ℝ) ≤ 1 / ((p : ℝ) - 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    linarith

/-- Axiom 3 for the witness: each remainder is at most `1` in absolute value, and the
squarefree divisors up to `D` are at most `D` in number. -/
theorem witness_remainder_sum_le (x : ℕ) :
    ∑ S ∈ (oddPrimesUpToLog x).powerset.filter
        (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ Real.log x ^ (2 : ℝ)),
      |sieveRemainder (fun _ => (1 : ℝ)) x (x : ℝ) witnessDensity S| ≤
        Real.log x ^ (2 : ℝ) := by
  set D : ℝ := Real.log x ^ (2 : ℝ)
  set Ds := (oddPrimesUpToLog x).powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ D)
  have hD0 : 0 ≤ D := Real.rpow_nonneg (log_natCast_nonneg_witness x) _
  have hprime : ∀ S ∈ Ds, ∀ q ∈ S, q.Prime := fun S hS q hq =>
    (mem_oddPrimesUpToLog.mp (mem_powerset.mp (mem_filter.mp hS).1 hq)).2.1
  have hterm : ∀ S ∈ Ds, |sieveRemainder (fun _ => (1 : ℝ)) x (x : ℝ) witnessDensity S| ≤ 1 := by
    intro S hS
    have hpos : 0 < ∏ p ∈ S, p := prod_pos fun q hq => (hprime S hS q hq).pos
    unfold sieveRemainder
    rw [divSum_one]
    have : (x : ℝ) * ∏ p ∈ S, witnessDensity p = (x : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) := by
      unfold witnessDensity
      push_cast
      rw [prod_div_distrib, prod_const_one, mul_one_div]
    rw [this]
    exact abs_floor_div_sub_le x _ hpos
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ q ∈ S, q) Ds := by
    intro S hS S' hS' hSS'
    have h1 := Nat.primeFactors_prod (hprime S hS)
    have h2 := Nat.primeFactors_prod (hprime S' hS')
    simp only at hSS'
    rw [← h1, ← h2, hSS']
  have hcard : (Ds.card : ℝ) ≤ D := by
    have hsub : Ds.image (fun S : Finset ℕ => ∏ q ∈ S, q) ⊆ Icc 1 ⌊D⌋₊ := by
      intro r hr
      obtain ⟨S, hS, rfl⟩ := mem_image.mp hr
      rw [mem_Icc]
      exact ⟨prod_pos fun q hq => (hprime S hS q hq).pos, Nat.le_floor (mem_filter.mp hS).2⟩
    have := card_le_card hsub
    rw [card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel] at this
    calc (Ds.card : ℝ) ≤ (⌊D⌋₊ : ℝ) := by exact_mod_cast this
      _ ≤ D := Nat.floor_le hD0
  calc ∑ S ∈ Ds, |sieveRemainder (fun _ => (1 : ℝ)) x (x : ℝ) witnessDensity S|
      ≤ ∑ S ∈ Ds, (1 : ℝ) := sum_le_sum hterm
    _ = Ds.card := by rw [sum_const, nsmul_eq_mul, mul_one]
    _ ≤ D := hcard

/-- `(log x)^{A + 2} ⩽ x` and `1 ⩽ log x`, eventually. -/
theorem eventually_log_rpow_le (A : ℝ) :
    ∀ᶠ x : ℕ in atTop, Real.log x ^ (A + 2) ≤ (x : ℝ) ∧ 1 ≤ Real.log x := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (A + 2) zero_lt_one).bound zero_lt_one
  have h2 : ∀ᶠ X : ℝ in atTop, 1 ≤ Real.log X := Real.tendsto_log_atTop.eventually_ge_atTop 1
  have hall : ∀ᶠ X : ℝ in atTop, Real.log X ^ (A + 2) ≤ X ∧ 1 ≤ Real.log X := by
    filter_upwards [h1, h2, eventually_ge_atTop 1] with X hX1 hX2 hX3
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _),
      Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.rpow_one, one_mul] at hX1
    exact ⟨hX1, hX2⟩
  exact tendsto_natCast_atTop_atTop.eventually hall

/-- **Non-vacuity of `LinearSieveHyp`.** The integers of `[1, x]`, sifted by the odd
primes up to `log x`, with density `1/p`, main `X = x`, `y = log x`, `u = 2` and
`C = 22e^{32}`, satisfy every hypothesis. Unconditional. This shows the hypotheses of
`linearSieve_obligation` are consistent; it proves no case of the obligation. -/
theorem linearSieveHyp_nonvacuous :
    LinearSieveHyp (fun x => x) (fun _ _ => (1 : ℝ)) oddPrimesUpToLog witnessDensity
      (fun x => (x : ℝ)) (fun x => Real.log x) 2 dimConst := by
  refine ⟨fun _ _ => zero_le_one, ?_, ?_, dimConst_pos.le, ?_, ?_, tendsto_natCast_atTop_atTop,
    ?_, ?_⟩
  · intro x p hp
    obtain ⟨hpl, hpr, -⟩ := mem_oddPrimesUpToLog.mp hp
    exact ⟨hpr, (Nat.cast_le.mpr hpl).trans (Nat.floor_le (log_natCast_nonneg_witness x))⟩
  · intro x p hp
    obtain ⟨-, hpr, -⟩ := mem_oddPrimesUpToLog.mp hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hpr.two_le
    unfold witnessDensity
    exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
  · exact fun x y₁ y₂ h1 h12 => witness_axiom2 x y₁ y₂ h1 h12
  · exact Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  · filter_upwards [eventually_log_rpow_le 0] with x hx
    simpa using hx.1
  · intro A hA
    filter_upwards [eventually_log_rpow_le A] with x hx
    obtain ⟨h1, h2⟩ := hx
    refine (witness_remainder_sum_le x).trans ?_
    have hl0 : 0 < Real.log x := by linarith
    have hpow : Real.log x ^ (A + 2) = Real.log x ^ A * Real.log x ^ (2 : ℝ) :=
      Real.rpow_add hl0 A 2
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hl0 A), mul_comm, ← hpow]
    exact h1

end LinearSieve

end PsiQ2
