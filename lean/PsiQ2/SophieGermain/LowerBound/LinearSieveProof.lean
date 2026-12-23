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

end LinearSieveProof

end PsiQ2
