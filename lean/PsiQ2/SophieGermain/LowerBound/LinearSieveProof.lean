import PsiQ2.SophieGermain.LowerBound.LinearSieveMain
import PsiQ2.SophieGermain.LowerBound.LinearSieveConst
import PsiQ2.SophieGermain.LowerBound.SwitchedBV

/-!
# The linear sieve, part 6: the assembly (Brief 82)

**Unconditional file.** This file proves `linearSieve_obligation` (`LinearSieve.lean`,
Brief 74) as registered: `linearSieve_proved`. It combines

- Brief 77's reduction `X·G⁻ − R ⩽ S ⩽ X·G⁺ + R` (`siftedSum_le_rosser`,
  `siftedSum_ge_rosser`);
- Brief 81's main terms `G⁺ ⩽ V(z)(𝔽(s) + 29600ε)`, `G⁻ ⩾ V(z)(𝕗(s) − 29600ε)`
  (`rosserG_upper_le`, `rosserG_lower_ge`);
- Brief 80's identification `𝔽 = 2e^γ·sieveF0` on `[1, 5]`, `𝕗 = 2e^γ·sieveSmallF0` on
  `[2, 6]` (`FF_eq_sieveF0`, `ff_eq_sieveSmallF0`), with the continuity of `𝔽`, `𝕗`.

The chain is the paper proof of §39.1 of `docs/sg_character_large_sieve.md`, items 1–9:

- **E1** (removing the small primes, finite algebra): `smallSeq`, `siftedSum_smallSeq`,
  `siftedSum_anti`, `divSum_smallSeq`, `sieveRemainder_smallSeq` (the Axiom 1 identity),
  `sieveV_filter_mul`, `rosserRem_smallSeq_le` (the remainder comparison);
- **E2** (the `(1 + ε)` dimension condition from Axiom 2): `slack_le`, `hdim_of_axiom2`;
- **E3–E5** (the level, the remainder, the four cases);
- `linearSieve_proved`, and the corollary
  `exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`, whose only premise is
  `siegelWalfisz_obligation`.

This is a formalisation of a known theorem (Iwaniec's linear sieve, GSM 203 p. 202), not
a new result. Nothing here is about Sophie Germain primes.
-/

namespace PsiQ2

open Finset Filter Real

namespace LinearSieveProof

attribute [local instance] Classical.propDecidable

open RosserWeights (rosserG rosserRem siftedSum_le_rosser siftedSum_ge_rosser)

/-! ### E1. Removing the small primes (§39.1 item 4) -/

/-- The sequence with the small primes removed: `a'(n) = a(n)` if no prime of `Q₀`
divides `n`, else `0`. -/
noncomputable def smallSeq (a : ℕ → ℝ) (Q₀ : Finset ℕ) (n : ℕ) : ℝ :=
  if ∀ p ∈ Q₀, ¬ p ∣ n then a n else 0

theorem smallSeq_nonneg {a : ℕ → ℝ} {N : ℕ} (ha : ∀ n ∈ Icc 1 N, 0 ≤ a n) (Q₀ : Finset ℕ) :
    ∀ n ∈ Icc 1 N, 0 ≤ smallSeq a Q₀ n := by
  intro n hn
  unfold smallSeq
  split_ifs
  · exact ha n hn
  · exact le_rfl

/-- **E1 (i)**: sifting `a'` by `P₁` is sifting `a` by `Q₀ ∪ P₁`. -/
theorem siftedSum_smallSeq (a : ℕ → ℝ) (N : ℕ) (Q₀ P₁ : Finset ℕ) :
    LinearSieve.siftedSum (smallSeq a Q₀) N P₁ = LinearSieve.siftedSum a N (Q₀ ∪ P₁) := by
  unfold LinearSieve.siftedSum smallSeq
  rw [← Finset.sum_filter, Finset.filter_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro n _
  simp only [Finset.mem_union]
  constructor
  · rintro ⟨h1, h2⟩ p (hp | hp)
    exacts [h2 p hp, h1 p hp]
  · intro h
    exact ⟨fun p hp => h p (Or.inr hp), fun p hp => h p (Or.inl hp)⟩

/-- **E1 (ii)**: for nonnegative weights, sifting by fewer primes leaves more. -/
theorem siftedSum_anti {a : ℕ → ℝ} {N : ℕ} (ha : ∀ n ∈ Icc 1 N, 0 ≤ a n) {P₁ P₂ : Finset ℕ}
    (h : P₁ ⊆ P₂) : LinearSieve.siftedSum a N P₂ ≤ LinearSieve.siftedSum a N P₁ := by
  unfold LinearSieve.siftedSum
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    rw [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun p hp => hn.2 p (h hp)⟩
  · intro n hn _
    exact ha n (Finset.mem_filter.mp hn).1

/-- The indicator of "no prime of `Q₀` divides `n`" as a signed sum over `T ⊆ Q₀` with
`∏T ∣ n`. -/
theorem ind_eq_sum_powerset (Q₀ : Finset ℕ) (hQ : ∀ p ∈ Q₀, p.Prime) (n : ℕ) :
    (if ∀ p ∈ Q₀, ¬ p ∣ n then (1 : ℝ) else 0) =
      ∑ T ∈ Q₀.powerset, if (∏ p ∈ T, p) ∣ n then (-1 : ℝ) ^ T.card else 0 := by
  have h1 : ∑ T ∈ (Q₀.filter (· ∣ n)).powerset, (-1 : ℝ) ^ T.card =
      if Q₀.filter (· ∣ n) = ∅ then 1 else 0 := by
    have h0 := Finset.sum_powerset_neg_one_pow_card (x := Q₀.filter (· ∣ n))
    exact_mod_cast h0
  have h2 : Q₀.filter (· ∣ n) = ∅ ↔ ∀ p ∈ Q₀, ¬ p ∣ n := Finset.filter_eq_empty_iff
  have h3 : (Q₀.filter (· ∣ n)).powerset =
      Q₀.powerset.filter (fun T => (∏ p ∈ T, p) ∣ n) := by
    ext T
    simp only [mem_powerset, mem_filter]
    constructor
    · intro h
      refine ⟨fun p hp => (mem_filter.mp (h hp)).1, ?_⟩
      exact Finset.prod_primes_dvd n (fun p hp => (hQ p (mem_filter.mp (h hp)).1).prime)
        (fun p hp => (mem_filter.mp (h hp)).2)
    · rintro ⟨hT, hd⟩ p hp
      exact mem_filter.mpr ⟨hT hp, (Finset.dvd_prod_of_mem (fun q => q) hp).trans hd⟩
  rw [← Finset.sum_filter, ← h3, h1]
  by_cases h : ∀ p ∈ Q₀, ¬ p ∣ n
  · simp only [h2.mpr h, ite_true]
    exact ite_eq_left_iff.mpr fun h' => absurd h h'
  · have h' : ¬ Q₀.filter (· ∣ n) = ∅ := fun h' => h (h2.mp h')
    simp only [h, h', ite_false]

/-- `A'_d = Σ_{T⊆Q₀} (−1)^{|T|} A_{d·∏T}` when `d` is coprime to every prime of `Q₀`. -/
theorem divSum_smallSeq (a : ℕ → ℝ) (N d : ℕ) (Q₀ : Finset ℕ) (hQ : ∀ p ∈ Q₀, p.Prime)
    (hd : ∀ p ∈ Q₀, Nat.Coprime d p) :
    LinearSieve.divSum (smallSeq a Q₀) N d =
      ∑ T ∈ Q₀.powerset, (-1 : ℝ) ^ T.card * LinearSieve.divSum a N (d * ∏ p ∈ T, p) := by
  have key : ∀ n, smallSeq a Q₀ n =
      ∑ T ∈ Q₀.powerset, if (∏ p ∈ T, p) ∣ n then (-1 : ℝ) ^ T.card * a n else 0 := by
    intro n
    have hi := ind_eq_sum_powerset Q₀ hQ n
    have e1 : smallSeq a Q₀ n = (if ∀ p ∈ Q₀, ¬ p ∣ n then (1 : ℝ) else 0) * a n := by
      unfold smallSeq
      split_ifs <;> simp
    rw [e1, hi, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro T _
    split_ifs <;> simp
  unfold LinearSieve.divSum
  simp_rw [key]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T hT
  rw [← Finset.sum_filter, Finset.filter_filter, Finset.mul_sum]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro n _
  have hcop : Nat.Coprime d (∏ p ∈ T, p) :=
    Nat.Coprime.prod_right fun p hp => hd p (mem_powerset.mp hT hp)
  constructor
  · rintro ⟨h1, h2⟩
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h1 h2
  · intro h
    exact ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩

/-- `∏_{Q₀}(1 − δ) = Σ_{T⊆Q₀} (−1)^{|T|} ∏_T δ`. -/
theorem sieveV_eq_sum_powerset (δ : ℕ → ℝ) (Q₀ : Finset ℕ) :
    LinearSieve.sieveV δ Q₀ = ∑ T ∈ Q₀.powerset, (-1 : ℝ) ^ T.card * ∏ p ∈ T, δ p := by
  unfold LinearSieve.sieveV
  have e : ∀ p, (1 - δ p) = -δ p + 1 := fun p => by ring
  simp_rw [e]
  rw [Finset.prod_add]
  apply Finset.sum_congr rfl
  intro T _
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg]

/-- **E1 (iii), the Axiom 1 identity** for `(a', X') = (smallSeq a Q₀, X·∏_{Q₀}(1 − δ))`:
`r'_{T₀} = Σ_{T⊆Q₀} (−1)^{|T|} r_{T₀∪T}` for a set `T₀` of primes disjoint from `Q₀`. -/
theorem sieveRemainder_smallSeq (a : ℕ → ℝ) (N : ℕ) (X : ℝ) (δ : ℕ → ℝ) (Q₀ T₀ : Finset ℕ)
    (hQ : ∀ p ∈ Q₀, p.Prime) (hT₀ : ∀ p ∈ T₀, p.Prime) (hdis : Disjoint T₀ Q₀) :
    LinearSieve.sieveRemainder (smallSeq a Q₀) N (X * LinearSieve.sieveV δ Q₀) δ T₀ =
      ∑ T ∈ Q₀.powerset, (-1 : ℝ) ^ T.card * LinearSieve.sieveRemainder a N X δ (T₀ ∪ T) := by
  have hcop : ∀ p ∈ Q₀, Nat.Coprime (∏ q ∈ T₀, q) p := by
    intro p hp
    refine Nat.Coprime.prod_left fun q hq => ?_
    refine (Nat.coprime_primes (hT₀ q hq) (hQ p hp)).mpr ?_
    rintro rfl
    exact Finset.disjoint_left.mp hdis hq hp
  have hunion : ∀ T ∈ Q₀.powerset, Disjoint T₀ T := fun T hT =>
    Finset.disjoint_of_subset_right (mem_powerset.mp hT) hdis
  unfold LinearSieve.sieveRemainder
  rw [divSum_smallSeq a N _ Q₀ hQ hcop, sieveV_eq_sum_powerset, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro T hT
  rw [Finset.prod_union (hunion T hT), Finset.prod_union (hunion T hT)]
  ring

/-- **E1 (iv)**: `V(P) = V(P ∩ [1, w))·V(P ∩ [w, ∞))`. -/
theorem sieveV_filter_mul (δ : ℕ → ℝ) (P : Finset ℕ) (w : ℝ) :
    LinearSieve.sieveV δ (P.filter (fun p : ℕ => (p : ℝ) < w)) *
      LinearSieve.sieveV δ (P.filter (fun p : ℕ => w ≤ (p : ℝ))) = LinearSieve.sieveV δ P := by
  unfold LinearSieve.sieveV
  rw [← Finset.prod_filter_mul_prod_filter_not P (fun p : ℕ => (p : ℝ) < w)]
  congr 1
  apply Finset.prod_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro p _
  exact not_lt.symm

/-- The map `(T₀, T) ↦ T₀ ∪ T` is injective on pairs from disjoint sets. -/
theorem union_injOn {P₁ Q₀ : Finset ℕ} (hdis : Disjoint P₁ Q₀) :
    Set.InjOn (fun x : Finset ℕ × Finset ℕ => x.1 ∪ x.2)
      (↑(P₁.powerset ×ˢ Q₀.powerset) : Set (Finset ℕ × Finset ℕ)) := by
  rintro ⟨T₀, T⟩ h ⟨T₀', T'⟩ h' heq
  simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset] at h h'
  simp only at heq
  have k1 : ∀ A B : Finset ℕ, A ⊆ P₁ → B ⊆ Q₀ → (A ∪ B) ∩ P₁ = A := by
    intro A B hA hB
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hA,
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hB hdis.symm),
      Finset.union_empty]
  have k2 : ∀ A B : Finset ℕ, A ⊆ P₁ → B ⊆ Q₀ → (A ∪ B) ∩ Q₀ = B := by
    intro A B hA hB
    rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.mpr hB,
      Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_of_subset_left hA hdis),
      Finset.empty_union]
  have e1 : T₀ = T₀' := by rw [← k1 T₀ T h.1 h.2, heq, k1 T₀' T' h'.1 h'.2]
  have e2 : T = T' := by rw [← k2 T₀ T h.1 h.2, heq, k2 T₀' T' h'.1 h'.2]
  rw [e1, e2]

/-- **E1 (v), the remainder comparison**: for `P₁ ⊆ P` disjoint from `Q₀ ⊆ P`, every
level `D` and `E ⩾ D·∏Q₀`, the remainder of `(a', X')` at level `D` on `P₁` is at most the
Axiom 3 sum of `(a, X)` over the subsets of `P` with product `⩽ E`. -/
theorem rosserRem_smallSeq_le (a : ℕ → ℝ) (N : ℕ) (X : ℝ) (δ : ℕ → ℝ) {P Q₀ P₁ : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hQ : Q₀ ⊆ P) (hP₁ : P₁ ⊆ P) (hdis : Disjoint P₁ Q₀) {D E : ℝ}
    (hDE : D * ((∏ p ∈ Q₀, p : ℕ) : ℝ) ≤ E) :
    rosserRem (smallSeq a Q₀) N (X * LinearSieve.sieveV δ Q₀) δ P₁ D ≤
      ∑ S ∈ P.powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ E),
        |LinearSieve.sieveRemainder a N X δ S| := by
  set A := P₁.powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) < D)
  have hQp : ∀ p ∈ Q₀, p.Prime := fun p hp => hP p (hQ hp)
  have step1 : rosserRem (smallSeq a Q₀) N (X * LinearSieve.sieveV δ Q₀) δ P₁ D ≤
      ∑ T₀ ∈ A, ∑ T ∈ Q₀.powerset, |LinearSieve.sieveRemainder a N X δ (T₀ ∪ T)| := by
    unfold rosserRem
    apply Finset.sum_le_sum
    intro T₀ hT₀
    have hT₀P : T₀ ⊆ P₁ := mem_powerset.mp (mem_filter.mp hT₀).1
    rw [sieveRemainder_smallSeq a N X δ Q₀ T₀ hQp (fun p hp => hP p (hP₁ (hT₀P hp)))
      (Finset.disjoint_of_subset_left hT₀P hdis)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
    apply Finset.sum_congr rfl
    intro T _
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hAsub : A ⊆ P₁.powerset := Finset.filter_subset _ _
  have hinj : Set.InjOn (fun x : Finset ℕ × Finset ℕ => x.1 ∪ x.2)
      (↑(A ×ˢ Q₀.powerset) : Set (Finset ℕ × Finset ℕ)) :=
    (union_injOn hdis).mono (by
      intro x hx
      simp only [coe_product, Set.mem_prod, mem_coe] at hx ⊢
      exact ⟨hAsub hx.1, hx.2⟩)
  have step2 : ∑ T₀ ∈ A, ∑ T ∈ Q₀.powerset, |LinearSieve.sieveRemainder a N X δ (T₀ ∪ T)| =
      ∑ S ∈ (A ×ˢ Q₀.powerset).image (fun x : Finset ℕ × Finset ℕ => x.1 ∪ x.2),
        |LinearSieve.sieveRemainder a N X δ S| := by
    rw [Finset.sum_image hinj, Finset.sum_product]
  rw [step2] at step1
  refine step1.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => abs_nonneg _))
  intro S hS
  obtain ⟨⟨T₀, T⟩, hx, rfl⟩ := mem_image.mp hS
  rw [mem_product] at hx
  obtain ⟨hT₀, hT⟩ := hx
  have hT₀P : T₀ ⊆ P₁ := mem_powerset.mp (mem_filter.mp hT₀).1
  have hT₀D : ((∏ p ∈ T₀, p : ℕ) : ℝ) < D := (mem_filter.mp hT₀).2
  have hTQ : T ⊆ Q₀ := mem_powerset.mp hT
  refine mem_filter.mpr ⟨mem_powerset.mpr (Finset.union_subset (hT₀P.trans hP₁) (hTQ.trans hQ)), ?_⟩
  have hdisj : Disjoint T₀ T :=
    Finset.disjoint_of_subset_left hT₀P (Finset.disjoint_of_subset_right hTQ hdis)
  simp only
  rw [Finset.prod_union hdisj, Nat.cast_mul]
  have hT1 : (1 : ℝ) ≤ ((∏ p ∈ T, p : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Finset.prod_ne_zero_iff.mpr fun p hp => (hQp p (hTQ hp)).ne_zero)
  have hTle : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ ((∏ p ∈ Q₀, p : ℕ) : ℝ) := by
    exact_mod_cast Finset.prod_le_prod_of_subset_of_one_le hTQ
      (fun p hp _ => (hQp p hp).one_lt.le)
  have hT₀0 : (0 : ℝ) ≤ ((∏ p ∈ T₀, p : ℕ) : ℝ) := Nat.cast_nonneg _
  have hD0 : 0 ≤ D := hT₀0.trans hT₀D.le
  calc ((∏ p ∈ T₀, p : ℕ) : ℝ) * ((∏ p ∈ T, p : ℕ) : ℝ)
      ≤ D * ((∏ p ∈ T, p : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hT₀D.le (by linarith)
    _ ≤ D * ((∏ p ∈ Q₀, p : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hTle hD0
    _ ≤ E := hDE

/-! ### E2. The `(1 + ε)` dimension condition from Axiom 2 (§39.1 items 2–3) -/

open LinearSieveMain (Vb Vb_split Vb_nonneg Vb_pos Vb_eq_prod)

/-- **E2, the boundary slack** (§39.1 item 2). With `log w = 1 + 6C/ε`, `0 < ε ⩽ 1`,
`θ = 1/(1 + ε/3)` and `w ⩽ u ⩽ v`, the point `y₁ = u^θ` satisfies `3/2 ⩽ y₁ < u` and
`(1 + C/log y₁)·(log v/log y₁) ⩽ (1 + ε)·(log v/log u)`. -/
theorem slack_le {C ε w u v : ℝ} (hC : 0 ≤ C) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hw : Real.log w = 1 + 6 * C / ε) (hw0 : 0 < w) (hwu : w ≤ u) (huv : u ≤ v) :
    3 / 2 ≤ u ^ (1 / (1 + ε / 3)) ∧ u ^ (1 / (1 + ε / 3)) < u ∧
      (1 + C / Real.log (u ^ (1 / (1 + ε / 3)))) *
          (Real.log v / Real.log (u ^ (1 / (1 + ε / 3)))) ≤
        (1 + ε) * (Real.log v / Real.log u) := by
  set θ := 1 / (1 + ε / 3) with hθ
  have hu0 : 0 < u := hw0.trans_le hwu
  have hCε : 0 ≤ 6 * C / ε := by positivity
  have hlw : 1 ≤ Real.log w := by rw [hw]; linarith
  have hlwu : Real.log w ≤ Real.log u := Real.log_le_log hw0 hwu
  have hlu1 : 1 ≤ Real.log u := hlw.trans hlwu
  have hluv : Real.log u ≤ Real.log v := Real.log_le_log hu0 huv
  have hθ1 : θ < 1 := by rw [hθ, div_lt_one (by linarith)]; linarith
  have hθ2 : 1 / 2 ≤ θ := by rw [hθ, le_div_iff₀ (by linarith)]; linarith
  have hθ0 : 0 < θ := by linarith
  have hu1 : 1 < u := by
    by_contra h
    have := Real.log_nonpos hu0.le (not_lt.mp h)
    linarith
  have hly : Real.log (u ^ θ) = θ * Real.log u := Real.log_rpow hu0 θ
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.rpow_def_of_pos hu0]
    have h1 : (1 / 2 : ℝ) ≤ Real.log u * θ := by nlinarith
    have h2 : (1 / 2 : ℝ) + 1 ≤ Real.exp (1 / 2) := Real.add_one_le_exp _
    have h3 : Real.exp (1 / 2) ≤ Real.exp (Real.log u * θ) := Real.exp_le_exp.mpr h1
    linarith
  · calc u ^ θ < u ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hu1 hθ1
      _ = u := Real.rpow_one u
  · rw [hly]
    have hCw : C ≤ ε * Real.log w / 6 := by
      have : 6 * C / ε ≤ Real.log w := by linarith
      rw [div_le_iff₀ hε0] at this
      linarith
    have hlu0 : 0 < Real.log u := by linarith
    have hden : 0 < θ * Real.log u := by positivity
    have hA : C / (θ * Real.log u) ≤ ε / 3 := by
      rw [div_le_iff₀ hden]
      have : ε / 3 * (1 / 2) * Real.log u ≤ ε / 3 * θ * Real.log u := by
        have := mul_le_mul_of_nonneg_left hθ2 (show 0 ≤ ε / 3 by positivity)
        exact mul_le_mul_of_nonneg_right this hlu0.le
      nlinarith
    have hB : Real.log v / (θ * Real.log u) = (1 + ε / 3) * (Real.log v / Real.log u) := by
      rw [hθ]
      field_simp
    rw [hB]
    set t := Real.log v / Real.log u
    have ht : 0 ≤ t := div_nonneg (by linarith) hlu0.le
    have hε3 : 0 ≤ 1 + ε / 3 := by positivity
    calc (1 + C / (θ * Real.log u)) * ((1 + ε / 3) * t)
        ≤ (1 + ε / 3) * ((1 + ε / 3) * t) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hε3 ht)
      _ = ((1 + ε / 3) * (1 + ε / 3)) * t := by ring
      _ ≤ (1 + ε) * t := by
          have hq : (1 + ε / 3) * (1 + ε / 3) ≤ 1 + ε := by nlinarith
          exact mul_le_mul_of_nonneg_right hq ht

/-- `V(u) = 1` when no prime of `P₁` is below `u`. -/
theorem Vb_eq_one_of_le {P₁ : Finset ℕ} {δ : ℕ → ℝ} {u : ℝ}
    (h : ∀ p ∈ P₁, u ≤ (p : ℝ)) : Vb P₁ δ u = 1 := by
  unfold Vb
  rw [Finset.filter_false_of_mem (fun p hp => not_lt.mpr (h p hp)), Finset.prod_empty]

/-- **E2, case `u ⩾ w`**: Axiom 2 between `y₁ = u^θ` and `v`, then the slack. -/
theorem hdim_big {P P₁ : Finset ℕ} {δ : ℕ → ℝ} {C ε w : ℝ}
    (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) (hC : 0 ≤ C) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hw : Real.log w = 1 + 6 * C / ε) (hw0 : 0 < w)
    (hax2 : ∀ y₁ y₂ : ℝ, 3 / 2 ≤ y₁ → y₁ ≤ y₂ →
      ∏ p ∈ P.filter (fun p : ℕ => y₁ < (p : ℝ) ∧ (p : ℝ) ≤ y₂), (1 - δ p)⁻¹ ≤
        (1 + C / Real.log y₁) * (Real.log y₂ / Real.log y₁))
    (hP₁ : P₁ ⊆ P) {u v : ℝ} (hwu : w ≤ u) (huv : u ≤ v) :
    Vb P₁ δ u ≤ (1 + ε) * (Real.log v / Real.log u) * Vb P₁ δ v := by
  obtain ⟨hy1, hy2, hsl⟩ := slack_le hC hε0 hε1 hw hw0 hwu huv
  have hδ₁ : ∀ p ∈ P₁, 0 ≤ δ p ∧ δ p < 1 := fun p hp => hδ p (hP₁ hp)
  set F := P₁.filter (fun p : ℕ => u ≤ (p : ℝ) ∧ (p : ℝ) < v)
  have hsplit : Vb P₁ δ v = Vb P₁ δ u * ∏ p ∈ F, (1 - δ p) := Vb_split P₁ δ huv
  have hpos : ∀ p ∈ F, 0 < 1 - δ p := fun p hp => by
    linarith [(hδ₁ p (mem_filter.mp hp).1).2]
  have hPi : 0 < ∏ p ∈ F, (1 - δ p) := prod_pos hpos
  have hinv : (∏ p ∈ F, (1 - δ p))⁻¹ ≤ (1 + ε) * (Real.log v / Real.log u) := by
    rw [← Finset.prod_inv_distrib]
    refine le_trans ?_ ((hax2 _ v hy1 (hy2.le.trans huv)).trans hsl)
    apply Finset.prod_le_prod_of_subset_of_one_le₀
    · intro p hp
      obtain ⟨hp1, hp2, hp3⟩ := (mem_filter.mp hp).1, (mem_filter.mp hp).2.1,
        (mem_filter.mp hp).2.2
      exact mem_filter.mpr ⟨hP₁ hp1, hy2.trans_le hp2, hp3.le⟩
    · intro p hp
      exact (inv_pos.mpr (hpos p hp)).le
    · intro p hp _
      have h1 := hδ p (mem_filter.mp hp).1
      exact (one_le_inv₀ (by linarith)).mpr (by linarith)
  have hVu0 : 0 ≤ Vb P₁ δ u := Vb_nonneg hδ₁ u
  calc Vb P₁ δ u = Vb P₁ δ u * (∏ p ∈ F, (1 - δ p)) * (∏ p ∈ F, (1 - δ p))⁻¹ := by
        field_simp
    _ ≤ Vb P₁ δ u * (∏ p ∈ F, (1 - δ p)) * ((1 + ε) * (Real.log v / Real.log u)) :=
        mul_le_mul_of_nonneg_left hinv (mul_nonneg hVu0 hPi.le)
    _ = (1 + ε) * (Real.log v / Real.log u) * Vb P₁ δ v := by rw [hsplit]; ring

/-- **E2, the dimension condition** (§39.1 item 3): for `P₁ ⊆ P` with every prime at
least `w`, Axiom 2 for `P` gives the exact hypothesis `hdim` of `rosserG_upper_le` and
`rosserG_lower_ge` for `P₁`. -/
theorem hdim_of_axiom2 {P P₁ : Finset ℕ} {δ : ℕ → ℝ} {C ε w : ℝ}
    (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) (hC : 0 ≤ C) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hw : Real.log w = 1 + 6 * C / ε) (hw0 : 0 < w)
    (hax2 : ∀ y₁ y₂ : ℝ, 3 / 2 ≤ y₁ → y₁ ≤ y₂ →
      ∏ p ∈ P.filter (fun p : ℕ => y₁ < (p : ℝ) ∧ (p : ℝ) ≤ y₂), (1 - δ p)⁻¹ ≤
        (1 + C / Real.log y₁) * (Real.log y₂ / Real.log y₁))
    (hP₁ : P₁ ⊆ P) (hw₁ : ∀ p ∈ P₁, w ≤ (p : ℝ)) :
    ∀ u v, 1 < u → u ≤ v → Vb P₁ δ u ≤ (1 + ε) * (Real.log v / Real.log u) * Vb P₁ δ v := by
  intro u v hu huv
  have hδ₁ : ∀ p ∈ P₁, 0 ≤ δ p ∧ δ p < 1 := fun p hp => hδ p (hP₁ hp)
  rcases le_or_gt w u with hwu | huw
  · exact hdim_big hδ hC hε0 hε1 hw hw0 hax2 hP₁ hwu huv
  · have hVu : Vb P₁ δ u = 1 := Vb_eq_one_of_le fun p hp => huw.le.trans (hw₁ p hp)
    have hlu : 0 < Real.log u := Real.log_pos hu
    have hluv : Real.log u ≤ Real.log v := Real.log_le_log (by linarith) huv
    have hV0 : 0 ≤ Vb P₁ δ v := Vb_nonneg hδ₁ v
    rw [hVu]
    rcases le_or_gt v w with hvw | hwv
    · have hVv : Vb P₁ δ v = 1 := Vb_eq_one_of_le fun p hp => hvw.trans (hw₁ p hp)
      rw [hVv, mul_one]
      have : 1 ≤ Real.log v / Real.log u := (one_le_div hlu).mpr hluv
      nlinarith
    · have hb := hdim_big hδ hC hε0 hε1 hw hw0 hax2 hP₁ (le_refl w) hwv.le
      have hVw : Vb P₁ δ w = 1 := Vb_eq_one_of_le fun p hp => hw₁ p hp
      rw [hVw] at hb
      have hlw : Real.log u ≤ Real.log w := Real.log_le_log (by linarith) huw.le
      have hdiv : Real.log v / Real.log w ≤ Real.log v / Real.log u :=
        div_le_div_of_nonneg_left (by linarith) hlu hlw
      calc (1 : ℝ) ≤ (1 + ε) * (Real.log v / Real.log w) * Vb P₁ δ v := hb
        _ ≤ (1 + ε) * (Real.log v / Real.log u) * Vb P₁ δ v :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv (by linarith)) hV0

/-! ### E3–E4. The level and the remainder, at one `x` (§39.1 items 5–7) -/

open LinearSieveMain (rosserG_upper_le rosserG_lower_ge)
open LinearSieveFF (FF ff)

/-- `P ∩ [1, w) ∪ P ∩ [w, ∞) = P`. -/
theorem filter_lt_union_filter_le (P : Finset ℕ) (w : ℝ) :
    P.filter (fun p : ℕ => (p : ℝ) < w) ∪ P.filter (fun p : ℕ => w ≤ (p : ℝ)) = P := by
  ext p
  simp only [mem_union, mem_filter]
  constructor
  · rintro (h | h)
    exacts [h.1, h.1]
  · intro hp
    rcases lt_or_ge (p : ℝ) w with h | h
    exacts [Or.inl ⟨hp, h⟩, Or.inr ⟨hp, h⟩]

theorem disjoint_filter_le_lt (P : Finset ℕ) (w : ℝ) :
    Disjoint (P.filter (fun p : ℕ => w ≤ (p : ℝ))) (P.filter (fun p : ℕ => (p : ℝ) < w)) := by
  rw [Finset.disjoint_filter]
  intro p _ h1 h2
  linarith

/-- The product of the primes of `P` below `w` is at most `4^{⌊w⌋₊}`
(`primorial_le_four_pow`). -/
theorem prod_small_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (w : ℝ) :
    ((∏ p ∈ P.filter (fun p : ℕ => (p : ℝ) < w), p : ℕ) : ℝ) ≤ (4 : ℝ) ^ ⌊w⌋₊ := by
  have h1 : (∏ p ∈ P.filter (fun p : ℕ => (p : ℝ) < w), p) ≤ primorial ⌊w⌋₊ := by
    unfold primorial
    apply Finset.prod_le_prod_of_subset_of_one_le
    · intro p hp
      obtain ⟨hp1, hp2⟩ := mem_filter.mp hp
      rw [mem_filter, mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor hp2.le), hP p hp1⟩
    · intro p hp _
      exact (mem_filter.mp hp).2.one_lt.le
  have h2 := primorial_le_four_pow ⌊w⌋₊
  exact_mod_cast h1.trans h2

/-- `V(P) > 0` for `0 ⩽ δ < 1`. -/
theorem sieveV_pos {P : Finset ℕ} {δ : ℕ → ℝ} (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) :
    0 < LinearSieve.sieveV δ P :=
  prod_pos fun p hp => by linarith [(hδ p hp).2]

/-- **E4, the lower bound on `V`**: Axiom 2 from `3/2` to `y` gives
`V⁻¹ ⩽ K_C·log y`, with `K_C = (1 + C/log(3/2))/log(3/2)`. -/
theorem sieveV_inv_le {P : Finset ℕ} {δ : ℕ → ℝ} {C yv : ℝ}
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ yv)
    (hax2 : ∀ y₁ y₂ : ℝ, 3 / 2 ≤ y₁ → y₁ ≤ y₂ →
      ∏ p ∈ P.filter (fun p : ℕ => y₁ < (p : ℝ) ∧ (p : ℝ) ≤ y₂), (1 - δ p)⁻¹ ≤
        (1 + C / Real.log y₁) * (Real.log y₂ / Real.log y₁))
    (hy : 3 / 2 ≤ yv) :
    (LinearSieve.sieveV δ P)⁻¹ ≤
      (1 + C / Real.log (3 / 2)) / Real.log (3 / 2) * Real.log yv := by
  have hfilt : P.filter (fun p : ℕ => (3 / 2 : ℝ) < (p : ℝ) ∧ (p : ℝ) ≤ yv) = P := by
    apply Finset.filter_true_of_mem
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).1.two_le
    exact ⟨by linarith, (hP p hp).2⟩
  have h := hax2 (3 / 2) yv le_rfl hy
  rw [hfilt, Finset.prod_inv_distrib] at h
  unfold LinearSieve.sieveV
  calc (∏ p ∈ P, (1 - δ p))⁻¹ ≤ (1 + C / Real.log (3 / 2)) * (Real.log yv / Real.log (3 / 2)) := h
    _ = (1 + C / Real.log (3 / 2)) / Real.log (3 / 2) * Real.log yv := by ring

/-- **E4, the remainder against `X·V`**: from `R ⩽ X/(log X)²`, `V⁻¹ ⩽ K·log y`,
`log y ⩽ log X` and `log X ⩾ 3K/η`, `R ⩽ (η/3)·X·V`. -/
theorem rem_le_of_bounds {R X V K yv η : ℝ} (hη : 0 < η) (hX : 1 < X) (hV : 0 < V)
    (hK : 0 < K) (hR : R ≤ X / Real.log X ^ (2 : ℝ)) (hVinv : V⁻¹ ≤ K * Real.log yv)
    (hly : Real.log yv ≤ Real.log X) (hLX : 3 * K / η ≤ Real.log X) :
    R ≤ η / 3 * (X * V) := by
  set L := Real.log X with hL
  have hL0 : 0 < L := Real.log_pos hX
  have hX0 : 0 < X := by linarith
  have h1 : 1 ≤ V * (K * L) := by
    have : V⁻¹ ≤ K * L := hVinv.trans (mul_le_mul_of_nonneg_left hly hK.le)
    calc (1 : ℝ) = V * V⁻¹ := (mul_inv_cancel₀ hV.ne').symm
      _ ≤ V * (K * L) := mul_le_mul_of_nonneg_left this hV.le
  have h2 : 3 * K ≤ η * L := by
    rw [div_le_iff₀ hη] at hLX
    linarith
  have h3 : 3 ≤ η * V * L ^ 2 := by
    calc (3 : ℝ) ≤ 3 * (V * (K * L)) := by linarith
      _ = V * L * (3 * K) := by ring
      _ ≤ V * L * (η * L) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = η * V * L ^ 2 := by ring
  refine hR.trans ?_
  rw [Real.rpow_two, div_le_iff₀ (by positivity)]
  calc X = X / 3 * 3 := by ring
    _ ≤ X / 3 * (η * V * L ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = η / 3 * (X * V) * L ^ 2 := by ring

/-- `𝔽(1) = A = 2e^γ`, and `0 < 𝔽(1) ⩽ 4` since `γ < 2/3 < log 2`. -/
theorem FF_one_eq : FF 1 = 2 * Real.exp Real.eulerMascheroniConstant := by
  have h := LinearSieveFF.mul_FF_eq_Aconst (s := 1) le_rfl (by norm_num)
  rw [one_mul] at h
  rw [h, LinearSieveConst.Aconst_eq_two_exp_eulerMascheroni]

theorem FF_one_pos : 0 < FF 1 := by rw [FF_one_eq]; positivity

theorem FF_one_le_four : FF 1 ≤ 4 := by
  rw [FF_one_eq]
  have h1 : Real.eulerMascheroniConstant < Real.log 2 := by
    have := Real.eulerMascheroniConstant_lt_two_thirds
    have := Real.log_two_gt_d9
    linarith
  have h2 : Real.exp Real.eulerMascheroniConstant < 2 := by
    calc Real.exp Real.eulerMascheroniConstant < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr h1
      _ = 2 := Real.exp_log (by norm_num)
  linarith

/-- The hypotheses shared by the three cores: one `x` of the family, after E0. -/
structure CoreHyp (a : ℕ → ℝ) (P : Finset ℕ) (δ : ℕ → ℝ) (yv C ε w : ℝ) : Prop where
  ha : ∀ n, 0 ≤ a n
  hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ yv
  hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1
  hC : 0 ≤ C
  hax2 : ∀ y₁ y₂ : ℝ, 3 / 2 ≤ y₁ → y₁ ≤ y₂ →
    ∏ p ∈ P.filter (fun p : ℕ => y₁ < (p : ℝ) ∧ (p : ℝ) ≤ y₂), (1 - δ p)⁻¹ ≤
      (1 + C / Real.log y₁) * (Real.log y₂ / Real.log y₁)
  hε0 : 0 < ε
  hε : ε ≤ 1 / 150
  hw : Real.log w = 1 + 6 * C / ε
  hw0 : 0 < w

section Cores

variable {a : ℕ → ℝ} {N : ℕ} {P : Finset ℕ} {δ : ℕ → ℝ} {X yv u C ε w : ℝ}

/-- The large primes `P' = P ∩ [w, ∞)` satisfy the dimension condition. -/
theorem CoreHyp.hdim (H : CoreHyp a P δ yv C ε w) {P₁ : Finset ℕ}
    (hP₁ : P₁ ⊆ P.filter (fun p : ℕ => w ≤ (p : ℝ))) :
    ∀ u v, 1 < u → u ≤ v → Vb P₁ δ u ≤ (1 + ε) * (Real.log v / Real.log u) * Vb P₁ δ v :=
  hdim_of_axiom2 H.hδ H.hC H.hε0 (by linarith [H.hε]) H.hw H.hw0 H.hax2
    (hP₁.trans (filter_subset _ _)) (fun p hp => (mem_filter.mp (hP₁ hp)).2)

/-- The level: `D'·∏Q₀ ⩽ y^u` for `D' = y^u/4^{⌊w⌋₊}`. -/
theorem CoreHyp.level_le (H : CoreHyp a P δ yv C ε w) (hD : 0 ≤ yv ^ u / (4 : ℝ) ^ ⌊w⌋₊) :
    yv ^ u / (4 : ℝ) ^ ⌊w⌋₊ *
        ((∏ p ∈ P.filter (fun p : ℕ => (p : ℝ) < w), p : ℕ) : ℝ) ≤ yv ^ u := by
  have hM0 : (0 : ℝ) < (4 : ℝ) ^ ⌊w⌋₊ := by positivity
  calc yv ^ u / (4 : ℝ) ^ ⌊w⌋₊ * ((∏ p ∈ P.filter (fun p : ℕ => (p : ℝ) < w), p : ℕ) : ℝ)
      ≤ yv ^ u / (4 : ℝ) ^ ⌊w⌋₊ * (4 : ℝ) ^ ⌊w⌋₊ :=
        mul_le_mul_of_nonneg_left (prod_small_le P (fun p hp => (H.hP p hp).1) w) hD
    _ = yv ^ u := by field_simp

/-- The main factor: `X'·V(P') = X·V(P)` for `X' = X·V(Q₀)`. -/
theorem sieveV_main (δ : ℕ → ℝ) (P : Finset ℕ) (X w : ℝ) :
    X * LinearSieve.sieveV δ (P.filter (fun p : ℕ => (p : ℝ) < w)) *
        LinearSieve.sieveV δ (P.filter (fun p : ℕ => w ≤ (p : ℝ))) =
      X * LinearSieve.sieveV δ P := by
  rw [mul_assoc, sieveV_filter_mul]

/-- **The upper core** (§39.1 item 7, first case, at one `x`): with `z = 2y`,
`D' = y^u/4^{⌊w⌋₊}` and `s' = log D'/log z ⩾ 1`,
`S ⩽ X·V·(𝔽(s') + 29600ε) + R`, with `R` the Axiom 3 sum at level `y^u`. -/
theorem upper_core (H : CoreHyp a P δ yv C ε w) (hX : 0 ≤ X)
    (hD : 1 < yv ^ u / (4 : ℝ) ^ ⌊w⌋₊) (hz : 1 < 2 * yv)
    (hs : 1 ≤ Real.log (yv ^ u / (4 : ℝ) ^ ⌊w⌋₊) / Real.log (2 * yv)) :
    LinearSieve.siftedSum a N P ≤
      X * LinearSieve.sieveV δ P *
          (FF (Real.log (yv ^ u / (4 : ℝ) ^ ⌊w⌋₊) / Real.log (2 * yv)) + 29600 * ε) +
        ∑ S ∈ P.powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ yv ^ u),
          |LinearSieve.sieveRemainder a N X δ S| := by
  set Q₀ := P.filter (fun p : ℕ => (p : ℝ) < w)
  set P' := P.filter (fun p : ℕ => w ≤ (p : ℝ))
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => (H.hP p hp).1
  have hP'sub : P' ⊆ P := filter_subset _ _
  have hQsub : Q₀ ⊆ P := filter_subset _ _
  have hP'p : ∀ p ∈ P', p.Prime := fun p hp => hPp p (hP'sub hp)
  have hδ' : ∀ p ∈ P', 0 ≤ δ p ∧ δ p < 1 := fun p hp => H.hδ p (hP'sub hp)
  have hP'z : ∀ p ∈ P', (p : ℝ) < 2 * yv := fun p hp => by
    have := (H.hP p (hP'sub hp)).2
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP'p p hp).two_le
    linarith
  have hS : LinearSieve.siftedSum a N P = LinearSieve.siftedSum (smallSeq a Q₀) N P' := by
    rw [siftedSum_smallSeq, filter_lt_union_filter_le]
  have h1 := siftedSum_le_rosser (smallSeq a Q₀) N (X * LinearSieve.sieveV δ Q₀) δ hP'p
    (smallSeq_nonneg (N := N) (fun n _ => H.ha n) Q₀) hD
  have h2 := rosserG_upper_le hP'p hP'z hδ' H.hε0.le H.hε (H.hdim le_rfl) hD hz hs
  have hX' : 0 ≤ X * LinearSieve.sieveV δ Q₀ :=
    mul_nonneg hX (sieveV_pos fun p hp => H.hδ p (hQsub hp)).le
  have hR := rosserRem_smallSeq_le a N X δ hPp hQsub hP'sub (disjoint_filter_le_lt P w)
    (H.level_le (zero_lt_one.trans hD).le)
  rw [hS]
  calc _ ≤ _ := h1
    _ ≤ X * LinearSieve.sieveV δ Q₀ * (Vb P' δ (2 * yv) *
          (FF (Real.log (yv ^ u / (4 : ℝ) ^ ⌊w⌋₊) / Real.log (2 * yv)) + 29600 * ε)) +
        ∑ S ∈ P.powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ yv ^ u),
          |LinearSieve.sieveRemainder a N X δ S| :=
        add_le_add (mul_le_mul_of_nonneg_left h2 hX') hR
    _ = _ := by
        rw [Vb_eq_prod hP'z, ← sieveV_main δ P X w]
        unfold LinearSieve.sieveV
        ring

/-- **The lower core** (§39.1 item 7, third case, at one `x`): if moreover `y < D'` and
`s' ⩾ 2`, then `X·V·(𝕗(s') − 29600ε) − R ⩽ S`. -/
theorem lower_core (H : CoreHyp a P δ yv C ε w) (hX : 0 ≤ X)
    (hD : 1 < yv ^ u / (4 : ℝ) ^ ⌊w⌋₊) (hyD : yv < yv ^ u / (4 : ℝ) ^ ⌊w⌋₊) (hz : 1 < 2 * yv)
    (hs : 2 ≤ Real.log (yv ^ u / (4 : ℝ) ^ ⌊w⌋₊) / Real.log (2 * yv)) :
    X * LinearSieve.sieveV δ P *
          (ff (Real.log (yv ^ u / (4 : ℝ) ^ ⌊w⌋₊) / Real.log (2 * yv)) - 29600 * ε) -
        ∑ S ∈ P.powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ yv ^ u),
          |LinearSieve.sieveRemainder a N X δ S| ≤
      LinearSieve.siftedSum a N P := by
  set Q₀ := P.filter (fun p : ℕ => (p : ℝ) < w)
  set P' := P.filter (fun p : ℕ => w ≤ (p : ℝ))
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => (H.hP p hp).1
  have hP'sub : P' ⊆ P := filter_subset _ _
  have hQsub : Q₀ ⊆ P := filter_subset _ _
  have hP'p : ∀ p ∈ P', p.Prime := fun p hp => hPp p (hP'sub hp)
  have hδ' : ∀ p ∈ P', 0 ≤ δ p ∧ δ p < 1 := fun p hp => H.hδ p (hP'sub hp)
  have hP'z : ∀ p ∈ P', (p : ℝ) < 2 * yv := fun p hp => by
    have := (H.hP p (hP'sub hp)).2
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP'p p hp).two_le
    linarith
  have hP'D : ∀ p ∈ P', (p : ℝ) < yv ^ u / (4 : ℝ) ^ ⌊w⌋₊ := fun p hp =>
    (H.hP p (hP'sub hp)).2.trans_lt hyD
  have hS : LinearSieve.siftedSum a N P = LinearSieve.siftedSum (smallSeq a Q₀) N P' := by
    rw [siftedSum_smallSeq, filter_lt_union_filter_le]
  have h1 := siftedSum_ge_rosser (smallSeq a Q₀) N (X * LinearSieve.sieveV δ Q₀) δ hP'p
    (smallSeq_nonneg (N := N) (fun n _ => H.ha n) Q₀) hD hP'D
  have h2 := rosserG_lower_ge hP'p hP'z hδ' H.hε0.le H.hε (H.hdim le_rfl) hD hz hs
  have hX' : 0 ≤ X * LinearSieve.sieveV δ Q₀ :=
    mul_nonneg hX (sieveV_pos fun p hp => H.hδ p (hQsub hp)).le
  have hR := rosserRem_smallSeq_le a N X δ hPp hQsub hP'sub (disjoint_filter_le_lt P w)
    (H.level_le (zero_lt_one.trans hD).le)
  rw [hS]
  have e : X * LinearSieve.sieveV δ P *
        (ff (Real.log (yv ^ u / (4 : ℝ) ^ ⌊w⌋₊) / Real.log (2 * yv)) - 29600 * ε) =
      X * LinearSieve.sieveV δ Q₀ * (Vb P' δ (2 * yv) *
        (ff (Real.log (yv ^ u / (4 : ℝ) ^ ⌊w⌋₊) / Real.log (2 * yv)) - 29600 * ε)) := by
    rw [Vb_eq_prod hP'z, ← sieveV_main δ P X w]
    unfold LinearSieve.sieveV
    ring
  rw [e]
  have h3 := mul_le_mul_of_nonneg_left h2 hX'
  exact (sub_le_sub h3 hR).trans h1

/-- **The upper core at `u = 1`** (§39.1 item 7, second case, at one `x`): sifting only
the primes of `P'` below `D'`, `S ⩽ (1 + ε)(log z/log D')·X·V·(𝔽(1) + 29600ε) + R`. -/
theorem upper_core_one (H : CoreHyp a P δ yv C ε w) (hX : 0 ≤ X)
    (hD : 1 < yv ^ u / (4 : ℝ) ^ ⌊w⌋₊) (hDz : yv ^ u / (4 : ℝ) ^ ⌊w⌋₊ ≤ 2 * yv) :
    LinearSieve.siftedSum a N P ≤
      (1 + ε) * (Real.log (2 * yv) / Real.log (yv ^ u / (4 : ℝ) ^ ⌊w⌋₊)) *
          (X * LinearSieve.sieveV δ P) * (FF 1 + 29600 * ε) +
        ∑ S ∈ P.powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ yv ^ u),
          |LinearSieve.sieveRemainder a N X δ S| := by
  set D := yv ^ u / (4 : ℝ) ^ ⌊w⌋₊ with hDdef
  set Q₀ := P.filter (fun p : ℕ => (p : ℝ) < w)
  set P' := P.filter (fun p : ℕ => w ≤ (p : ℝ))
  set P'' := P'.filter (fun p : ℕ => (p : ℝ) < D)
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => (H.hP p hp).1
  have hP'sub : P' ⊆ P := filter_subset _ _
  have hP''sub : P'' ⊆ P' := filter_subset _ _
  have hQsub : Q₀ ⊆ P := filter_subset _ _
  have hP'p : ∀ p ∈ P', p.Prime := fun p hp => hPp p (hP'sub hp)
  have hP''p : ∀ p ∈ P'', p.Prime := fun p hp => hP'p p (hP''sub hp)
  have hδ'' : ∀ p ∈ P'', 0 ≤ δ p ∧ δ p < 1 := fun p hp => H.hδ p (hP'sub (hP''sub hp))
  have hP''D : ∀ p ∈ P'', (p : ℝ) < D := fun p hp => (mem_filter.mp hp).2
  have hP'z : ∀ p ∈ P', (p : ℝ) < 2 * yv := fun p hp => by
    have := (H.hP p (hP'sub hp)).2
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP'p p hp).two_le
    linarith
  have hlD : 0 < Real.log D := Real.log_pos hD
  have hs : 1 ≤ Real.log D / Real.log D := by rw [div_self hlD.ne']
  have hS : LinearSieve.siftedSum a N P = LinearSieve.siftedSum (smallSeq a Q₀) N P' := by
    rw [siftedSum_smallSeq, filter_lt_union_filter_le]
  have ha' := smallSeq_nonneg (N := N) (fun n _ => H.ha n) Q₀
  have hanti := siftedSum_anti ha' hP''sub
  have h1 := siftedSum_le_rosser (smallSeq a Q₀) N (X * LinearSieve.sieveV δ Q₀) δ hP''p ha' hD
  have h2 := rosserG_upper_le hP''p hP''D hδ'' H.hε0.le H.hε (H.hdim hP''sub) hD hD hs
  rw [div_self hlD.ne'] at h2
  have hX' : 0 ≤ X * LinearSieve.sieveV δ Q₀ :=
    mul_nonneg hX (sieveV_pos fun p hp => H.hδ p (hQsub hp)).le
  have hR := rosserRem_smallSeq_le a N X δ hPp hQsub (hP''sub.trans hP'sub)
    (Finset.disjoint_of_subset_left hP''sub (disjoint_filter_le_lt P w))
    (H.level_le (zero_lt_one.trans hD).le)
  have hVeq : Vb P'' δ D = Vb P' δ D := by
    unfold Vb
    rw [Finset.filter_filter]
    apply Finset.prod_congr _ (fun _ _ => rfl)
    apply Finset.filter_congr
    intro p _
    exact and_self_iff
  have hdimz := H.hdim le_rfl D (2 * yv) hD hDz
  rw [Vb_eq_prod hP'z] at hdimz
  have hF : 0 ≤ FF 1 + 29600 * ε := by linarith [FF_one_pos, H.hε0]
  have hV' : 0 ≤ X * LinearSieve.sieveV δ Q₀ * (Vb P' δ D * (FF 1 + 29600 * ε)) := by
    have := Vb_nonneg (fun p hp => H.hδ p (hP'sub hp)) (P := P') (δ := δ) D
    positivity
  rw [hS]
  calc _ ≤ LinearSieve.siftedSum (smallSeq a Q₀) N P'' := hanti
    _ ≤ _ := h1
    _ ≤ X * LinearSieve.sieveV δ Q₀ * (Vb P'' δ D * (FF 1 + 29600 * ε)) +
        ∑ S ∈ P.powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ yv ^ u),
          |LinearSieve.sieveRemainder a N X δ S| :=
        add_le_add (mul_le_mul_of_nonneg_left h2 hX') hR
    _ ≤ X * LinearSieve.sieveV δ Q₀ * ((1 + ε) * (Real.log (2 * yv) / Real.log D) *
          (∏ p ∈ P', (1 - δ p)) * (FF 1 + 29600 * ε)) +
        ∑ S ∈ P.powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ yv ^ u),
          |LinearSieve.sieveRemainder a N X δ S| := by
        rw [hVeq]
        refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ hX') _
        exact mul_le_mul_of_nonneg_right hdimz hF
    _ = _ := by
        rw [← sieveV_main δ P X w]
        unfold LinearSieve.sieveV
        ring

end Cores

/-! ### E0. The choices independent of `x` (§39.1 item 1) -/

/-- `ε = min(1/150, η/K₀)` with `K₀ = 100000`. -/
noncomputable def epsOf (η : ℝ) : ℝ := min (1 / 150) (η / 100000)

/-- `w = exp(1 + 6C/ε)`. -/
noncomputable def wOf (C η : ℝ) : ℝ := Real.exp (1 + 6 * C / epsOf η)

theorem epsOf_pos {η : ℝ} (hη : 0 < η) : 0 < epsOf η :=
  lt_min (by norm_num) (by positivity)

theorem epsOf_le (η : ℝ) : epsOf η ≤ 1 / 150 := min_le_left _ _

theorem epsOf_le_eta (η : ℝ) : epsOf η ≤ η / 100000 := min_le_right _ _

theorem log_wOf (C η : ℝ) : Real.log (wOf C η) = 1 + 6 * C / epsOf η := Real.log_exp _

theorem wOf_pos (C η : ℝ) : 0 < wOf C η := Real.exp_pos _

/-! ### E3. The level ratio `s' → u` (§39.1 item 5) -/

/-- `(uL − m)/(L + l) → u` as `L → ∞`. -/
theorem tendsto_ratio (u m l : ℝ) :
    Tendsto (fun L : ℝ => (u * L - m) / (L + l)) atTop (nhds u) := by
  have h1 : Tendsto (fun L : ℝ => (m + u * l) / (L + l)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ l tendsto_id)
  have h2 : Tendsto (fun L : ℝ => u - (m + u * l) / (L + l)) atTop (nhds u) := by
    simpa using (tendsto_const_nhds (x := u)).sub h1
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop (-l)] with L hL
  have : L + l ≠ 0 := by linarith
  field_simp
  ring

/-- **E3, the level**: `s' = log(t^u/M)/log(2t) → u` as `t → ∞`. -/
theorem tendsto_levelRatio (u M : ℝ) (hM : 0 < M) :
    Tendsto (fun t : ℝ => Real.log (t ^ u / M) / Real.log (2 * t)) atTop (nhds u) := by
  refine ((tendsto_ratio u (Real.log M) (Real.log 2)).comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  simp only [Function.comp]
  rw [Real.log_div (Real.rpow_pos_of_pos ht u).ne' hM.ne', Real.log_rpow ht,
    Real.log_mul (by norm_num) ht.ne']
  ring

/-- Eventually `t < t^u/M`, for `u > 1`. -/
theorem eventually_lt_level {u M : ℝ} (hu : 1 < u) (hM : 0 < M) :
    ∀ᶠ t : ℝ in atTop, t < t ^ u / M := by
  filter_upwards [(tendsto_rpow_atTop (show 0 < u - 1 by linarith)).eventually_gt_atTop M,
    eventually_gt_atTop 0] with t ht ht0
  rw [lt_div_iff₀ hM]
  have e : t ^ (u - 1) * t = t ^ u := by rw [← Real.rpow_add_one ht0.ne', sub_add_cancel]
  rw [← e]
  nlinarith

/-- Eventually `1 < t^u/M`, for `u > 0`. -/
theorem eventually_one_lt_level {u M : ℝ} (hu : 0 < u) (hM : 0 < M) :
    ∀ᶠ t : ℝ in atTop, 1 < t ^ u / M :=
  ((tendsto_rpow_atTop hu).atTop_div_const hM).eventually_gt_atTop 1

/-! ### E3–E5. The four cases, eventually in `x` (§39.1 items 6–8) -/

section Family

variable {N : ℕ → ℕ} {a : ℕ → ℕ → ℝ} {P : ℕ → Finset ℕ} {δ : ℕ → ℝ} {X y : ℕ → ℝ} {u C : ℝ}

theorem coreHyp_of (h : LinearSieve.LinearSieveHyp N a P δ X y u C) {η : ℝ} (hη : 0 < η)
    (x : ℕ) : CoreHyp (a x) (P x) δ (y x) C (epsOf η) (wOf C η) :=
  ⟨h.1 x, h.2.1 x, h.2.2.1 x, h.2.2.2.1, h.2.2.2.2.1 x, epsOf_pos hη, epsOf_le η,
    log_wOf C η, wOf_pos C η⟩

/-- **E4, the remainder**: for `u ⩾ 1`, eventually `X > 1` and
`R ⩽ (η/3)·X·V`, with `R` the Axiom 3 sum at level `y^u`. -/
theorem eventually_rem_le (h : LinearSieve.LinearSieveHyp N a P δ X y u C) (hu : 1 ≤ u)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in atTop, 1 < X x ∧
      ∑ S ∈ (P x).powerset.filter (fun S => ((∏ p ∈ S, p : ℕ) : ℝ) ≤ y x ^ u),
          |LinearSieve.sieveRemainder (a x) (N x) (X x) δ S| ≤
        η / 3 * (X x * LinearSieve.sieveV δ (P x)) := by
  obtain ⟨-, hP, hδ, hC, hax2, hy, hX, hyX, hax3⟩ := h
  have hl : 0 < Real.log (3 / 2 : ℝ) := Real.log_pos (by norm_num)
  have hK : 0 < (1 + C / Real.log (3 / 2)) / Real.log (3 / 2) :=
    div_pos (by have := div_nonneg hC hl.le; linarith) hl
  have hLX := (Real.tendsto_log_atTop.comp hX).eventually_ge_atTop
    (3 * ((1 + C / Real.log (3 / 2)) / Real.log (3 / 2)) / η)
  filter_upwards [hX.eventually_gt_atTop 1, hy.eventually_ge_atTop (3 / 2), hyX,
    hax3 2 two_pos, hLX] with x hX1 hy1 hyX1 hR hLX1
  refine ⟨hX1, ?_⟩
  have hy0 : 0 < y x := by linarith
  have hly : Real.log (y x) ≤ Real.log (X x) := by
    have h1 : Real.log (y x ^ u) ≤ Real.log (X x) :=
      Real.log_le_log (Real.rpow_pos_of_pos hy0 u) hyX1
    rw [Real.log_rpow hy0] at h1
    have : 0 ≤ Real.log (y x) := Real.log_nonneg (by linarith)
    nlinarith
  exact rem_le_of_bounds hη hX1 (sieveV_pos (hδ x)) hK hR (sieveV_inv_le (hP x) (hax2 x) hy1)
    hly hLX1

theorem eps_bound {η : ℝ} (hη : 0 < η) : 29600 * epsOf η ≤ η / 3 := by
  have := epsOf_le_eta η
  linarith

/-- **The upper bound for `1 < u ⩽ 5`** (§39.1 item 7, first case). -/
theorem eventually_upper (h : LinearSieve.LinearSieveHyp N a P δ X y u C) (hu1 : 1 < u)
    (hu5 : u ≤ 5) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in atTop, LinearSieve.siftedSum (a x) (N x) (P x) ≤
      X x * LinearSieve.sieveV δ (P x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveF0 u + η) := by
  have hM0 : (0 : ℝ) < (4 : ℝ) ^ ⌊wOf C η⌋₊ := by positivity
  have hs := tendsto_levelRatio u _ hM0
  have e2 : ∀ᶠ t : ℝ in atTop,
      1 ≤ Real.log (t ^ u / (4 : ℝ) ^ ⌊wOf C η⌋₊) / Real.log (2 * t) :=
    hs.eventually_const_le hu1
  have e3 : ∀ᶠ t : ℝ in atTop,
      FF (Real.log (t ^ u / (4 : ℝ) ^ ⌊wOf C η⌋₊) / Real.log (2 * t)) < FF u + η / 3 := by
    have hc : ContinuousWithinAt FF (Set.Ici 1) u := LinearSieveFF.FF_continuousOn u hu1.le
    have ht : Tendsto (fun t : ℝ => Real.log (t ^ u / (4 : ℝ) ^ ⌊wOf C η⌋₊) / Real.log (2 * t))
        atTop (nhdsWithin u (Set.Ici 1)) := tendsto_nhdsWithin_iff.mpr ⟨hs, e2⟩
    exact (hc.tendsto.comp ht).eventually_lt_const (by linarith)
  have e4 : ∀ᶠ t : ℝ in atTop, 1 < 2 * t :=
    (eventually_gt_atTop 1).mono fun t ht => by linarith
  filter_upwards [h.2.2.2.2.2.1.eventually
      ((eventually_one_lt_level (u := u) (by linarith) hM0).and (e2.and (e3.and e4))),
    eventually_rem_le h hu1.le hη] with x ⟨h1, h2, h3, h4⟩ ⟨hX1, hR⟩
  have core := upper_core (N := N x) (X := X x) (coreHyp_of h hη x) (by linarith) h1 h4 h2
  have hXV : 0 ≤ X x * LinearSieve.sieveV δ (P x) :=
    mul_nonneg (by linarith) (sieveV_pos (h.2.2.1 x)).le
  have hε := eps_bound hη
  rw [← LinearSieveConst.FF_eq_sieveF0 hu1.le hu5]
  calc _ ≤ _ := core
    _ ≤ X x * LinearSieve.sieveV δ (P x) * (FF u + η / 3 + η / 3) +
        η / 3 * (X x * LinearSieve.sieveV δ (P x)) :=
        add_le_add (mul_le_mul_of_nonneg_left (by linarith) hXV) hR
    _ = X x * LinearSieve.sieveV δ (P x) * (FF u + η) := by ring

/-- `(1 + ε)²(𝔽(1) + 29600ε) ⩽ 𝔽(1) + η/3` for `ε = epsOf η`. -/
theorem one_case_alg {η : ℝ} (hη : 0 < η) :
    (1 + epsOf η) * (1 + epsOf η) * (FF 1 + 29600 * epsOf η) ≤ FF 1 + η / 3 := by
  have hε0 := epsOf_pos hη
  have hε1 := epsOf_le η
  have hεη := epsOf_le_eta η
  have hF0 := FF_one_pos
  have hF4 := FF_one_le_four
  set ε := epsOf η
  have hsq : (1 + ε) * (1 + ε) ≤ 1 + 3 * ε := by nlinarith
  have hF : 0 ≤ FF 1 + 29600 * ε := by linarith
  have h1 : (1 + ε) * (1 + ε) * (FF 1 + 29600 * ε) ≤ (1 + 3 * ε) * (FF 1 + 29600 * ε) :=
    mul_le_mul_of_nonneg_right hsq hF
  have h2 : 3 * ε * FF 1 ≤ 12 * ε := by nlinarith
  have h3 : 88800 * (ε * ε) ≤ 592 * ε := by nlinarith
  have h4 : (1 + 3 * ε) * (FF 1 + 29600 * ε) =
      FF 1 + 29600 * ε + 3 * ε * FF 1 + 88800 * (ε * ε) := by ring
  linarith

/-- **The upper bound at `u = 1`** (§39.1 item 7, second case). -/
theorem eventually_upper_one (h : LinearSieve.LinearSieveHyp N a P δ X y 1 C) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ x in atTop, LinearSieve.siftedSum (a x) (N x) (P x) ≤
      X x * LinearSieve.sieveV δ (P x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveF0 1 + η) := by
  have hM0 : (0 : ℝ) < (4 : ℝ) ^ ⌊wOf C η⌋₊ := by positivity
  have hM1 : (1 : ℝ) ≤ (4 : ℝ) ^ ⌊wOf C η⌋₊ := one_le_pow₀ (by norm_num)
  have hs := tendsto_levelRatio 1 _ hM0
  have hinv : Tendsto (fun t : ℝ =>
      (Real.log (t ^ (1 : ℝ) / (4 : ℝ) ^ ⌊wOf C η⌋₊) / Real.log (2 * t))⁻¹) atTop (nhds 1) := by
    simpa using hs.inv₀ one_ne_zero
  have e5 : ∀ᶠ t : ℝ in atTop,
      Real.log (2 * t) / Real.log (t ^ (1 : ℝ) / (4 : ℝ) ^ ⌊wOf C η⌋₊) < 1 + epsOf η := by
    filter_upwards [hinv.eventually_lt_const (show (1 : ℝ) < 1 + epsOf η by
      linarith [epsOf_pos hη])] with t ht
    rwa [inv_div] at ht
  have e6 : ∀ᶠ t : ℝ in atTop, t ^ (1 : ℝ) / (4 : ℝ) ^ ⌊wOf C η⌋₊ ≤ 2 * t := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Real.rpow_one, div_le_iff₀ hM0]
    nlinarith
  filter_upwards [h.2.2.2.2.2.1.eventually
      ((eventually_one_lt_level one_pos hM0).and (e5.and e6)),
    eventually_rem_le h le_rfl hη] with x ⟨h1, h5, h6⟩ ⟨hX1, hR⟩
  have core := upper_core_one (N := N x) (X := X x) (coreHyp_of h hη x) (by linarith) h1 h6
  have hXV : 0 ≤ X x * LinearSieve.sieveV δ (P x) :=
    mul_nonneg (by linarith) (sieveV_pos (h.2.2.1 x)).le
  have hF : 0 ≤ FF 1 + 29600 * epsOf η := by linarith [FF_one_pos, epsOf_pos hη]
  have hε0 := epsOf_pos hη
  have hA := one_case_alg hη
  rw [← LinearSieveConst.FF_eq_sieveF0 le_rfl (by norm_num)]
  set L := Real.log (2 * y x) / Real.log (y x ^ (1 : ℝ) / (4 : ℝ) ^ ⌊wOf C η⌋₊)
  have hstep : (1 + epsOf η) * L * (X x * LinearSieve.sieveV δ (P x)) *
        (FF 1 + 29600 * epsOf η) ≤
      X x * LinearSieve.sieveV δ (P x) *
        ((1 + epsOf η) * (1 + epsOf η) * (FF 1 + 29600 * epsOf η)) := by
    have e : (1 + epsOf η) * L * (X x * LinearSieve.sieveV δ (P x)) *
        (FF 1 + 29600 * epsOf η) =
        L * ((1 + epsOf η) * (X x * LinearSieve.sieveV δ (P x)) * (FF 1 + 29600 * epsOf η)) := by
      ring
    have e' : X x * LinearSieve.sieveV δ (P x) *
        ((1 + epsOf η) * (1 + epsOf η) * (FF 1 + 29600 * epsOf η)) =
        (1 + epsOf η) * ((1 + epsOf η) * (X x * LinearSieve.sieveV δ (P x)) *
          (FF 1 + 29600 * epsOf η)) := by ring
    rw [e, e']
    exact mul_le_mul_of_nonneg_right h5.le (by positivity)
  calc _ ≤ _ := core
    _ ≤ X x * LinearSieve.sieveV δ (P x) * (FF 1 + η / 3) +
        η / 3 * (X x * LinearSieve.sieveV δ (P x)) :=
        add_le_add (hstep.trans (mul_le_mul_of_nonneg_left hA hXV)) hR
    _ ≤ X x * LinearSieve.sieveV δ (P x) * (FF 1 + η) := by nlinarith

/-- **The lower bound for `2 < u ⩽ 6`** (§39.1 item 7, third case). -/
theorem eventually_lower (h : LinearSieve.LinearSieveHyp N a P δ X y u C) (hu2 : 2 < u)
    (hu6 : u ≤ 6) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ x in atTop, X x * LinearSieve.sieveV δ (P x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveSmallF0 u - η) ≤
      LinearSieve.siftedSum (a x) (N x) (P x) := by
  have hM0 : (0 : ℝ) < (4 : ℝ) ^ ⌊wOf C η⌋₊ := by positivity
  have hs := tendsto_levelRatio u _ hM0
  have e2 : ∀ᶠ t : ℝ in atTop,
      2 ≤ Real.log (t ^ u / (4 : ℝ) ^ ⌊wOf C η⌋₊) / Real.log (2 * t) :=
    hs.eventually_const_le hu2
  have e3 : ∀ᶠ t : ℝ in atTop,
      ff u - η / 3 < ff (Real.log (t ^ u / (4 : ℝ) ^ ⌊wOf C η⌋₊) / Real.log (2 * t)) :=
    ((LinearSieveConst.ff_continuous.tendsto u).comp hs).eventually_const_lt (by linarith)
  have e4 : ∀ᶠ t : ℝ in atTop, 1 < 2 * t :=
    (eventually_gt_atTop 1).mono fun t ht => by linarith
  filter_upwards [h.2.2.2.2.2.1.eventually
      ((eventually_one_lt_level (u := u) (by linarith) hM0).and
        ((eventually_lt_level (u := u) (by linarith) hM0).and (e2.and (e3.and e4)))),
    eventually_rem_le h (by linarith) hη] with x ⟨h1, h5, h2, h3, h4⟩ ⟨hX1, hR⟩
  have core := lower_core (N := N x) (X := X x) (coreHyp_of h hη x) (by linarith) h1 h5 h4 h2
  have hXV : 0 ≤ X x * LinearSieve.sieveV δ (P x) :=
    mul_nonneg (by linarith) (sieveV_pos (h.2.2.1 x)).le
  have hε := eps_bound hη
  rw [← LinearSieveConst.ff_eq_sieveSmallF0 hu2.le hu6]
  refine le_trans ?_ core
  have hm : X x * LinearSieve.sieveV δ (P x) * (ff u - η / 3 - η / 3) ≤
      X x * LinearSieve.sieveV δ (P x) *
        (ff (Real.log (y x ^ u / (4 : ℝ) ^ ⌊wOf C η⌋₊) / Real.log (2 * y x)) -
          29600 * epsOf η) :=
    mul_le_mul_of_nonneg_left (by linarith) hXV
  nlinarith

/-- **The lower bound at `u = 2`** (§39.1 item 7, fourth case): `2e^γ·sieveSmallF0(2) = 0`,
so the bound is `X·V·(−η) ⩽ S`, which holds since `S ⩾ 0` and `X·V ⩾ 0`. -/
theorem eventually_lower_two (h : LinearSieve.LinearSieveHyp N a P δ X y 2 C) {η : ℝ}
    (hη : 0 < η) :
    ∀ᶠ x in atTop, X x * LinearSieve.sieveV δ (P x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveSmallF0 2 - η) ≤
      LinearSieve.siftedSum (a x) (N x) (P x) := by
  filter_upwards [h.2.2.2.2.2.2.1.eventually_gt_atTop 0] with x hX
  rw [← LinearSieveConst.ff_eq_sieveSmallF0 le_rfl (by norm_num), LinearSieveFF.ff_two_eq_zero]
  have hXV : 0 ≤ X x * LinearSieve.sieveV δ (P x) :=
    mul_nonneg hX.le (sieveV_pos (h.2.2.1 x)).le
  have hS : 0 ≤ LinearSieve.siftedSum (a x) (N x) (P x) :=
    Finset.sum_nonneg fun n _ => h.1 x n
  nlinarith

end Family

end LinearSieveProof

open LinearSieveProof

/-- **The linear sieve, proved** (Brief 82): `linearSieve_obligation` (GSM 203 p. 202,
Iwaniec's beta sieve at `κ = 1`, as registered in Brief 74) holds. **Unconditional**: no
premises. It assembles Brief 77's reduction, Brief 81's main terms with `C = 29600` and
Brief 80's identification `𝔽 = 2e^γ·sieveF0`, `𝕗 = 2e^γ·sieveSmallF0` (§39.1 of
`docs/sg_character_large_sieve.md`). This is a formalisation of a known theorem, not a
new result. -/
theorem linearSieve_proved : linearSieve_obligation := by
  intro N a P δ X y u C h η hη
  have hL : ∀ᶠ x in atTop, 2 ≤ u → u ≤ 6 →
      X x * LinearSieve.sieveV δ (P x) *
          (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveSmallF0 u - η) ≤
        LinearSieve.siftedSum (a x) (N x) (P x) := by
    rcases lt_or_ge 2 u with h2 | h2
    · by_cases h6 : u ≤ 6
      · filter_upwards [eventually_lower h h2 h6 hη] with x hx using fun _ _ => hx
      · exact Eventually.of_forall fun x _ h6' => absurd h6' h6
    · rcases eq_or_lt_of_le h2 with h2' | h2'
      · subst h2'
        filter_upwards [eventually_lower_two h hη] with x hx using fun _ _ => hx
      · exact Eventually.of_forall fun x h2'' _ => absurd h2'' (not_le.mpr h2')
  have hU : ∀ᶠ x in atTop, 1 ≤ u → u ≤ 5 →
      LinearSieve.siftedSum (a x) (N x) (P x) ≤ X x * LinearSieve.sieveV δ (P x) *
        (2 * Real.exp Real.eulerMascheroniConstant * ChenMargin.sieveF0 u + η) := by
    rcases lt_or_ge 1 u with h1 | h1
    · by_cases h5 : u ≤ 5
      · filter_upwards [eventually_upper h h1 h5 hη] with x hx using fun _ _ => hx
      · exact Eventually.of_forall fun x _ h5' => absurd h5' h5
    · rcases eq_or_lt_of_le h1 with h1' | h1'
      · subst h1'
        filter_upwards [eventually_upper_one h hη] with x hx using fun _ _ => hx
      · exact Eventually.of_forall fun x h1'' _ => absurd h1'' (not_le.mpr h1')
  filter_upwards [hL, hU] with x h1 h2 using ⟨h1, h2⟩

/-- **Chen's argument for `2p + 1` on Siegel–Walfisz alone** (Brief 82): for every `P₀`
there is a prime `p > P₀` with `2p + 1` a product of at most two primes. **Conditional**:
its only premise is `siegelWalfisz_obligation` (the Siegel–Walfisz theorem, GSM 203
Theorem 12.1, in a form its printed statement implies), which is **not proved here** and
is ineffective. It is Brief 76's
`exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz` with
`linearSieve_proved`. The result is known (Chen's theorem for `2p + 1`); this is a
formalisation, not a new theorem. It is not about Sophie Germain primes, and it is no
evidence toward the Sophie Germain conjecture. -/
theorem exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz
    (hSW : siegelWalfisz_obligation) :
    ∀ P₀ : ℕ, ∃ p, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) :=
  exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz linearSieve_proved hSW

end PsiQ2
