import PsiQ2.Analytic.FareySpacing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The circle comparison: the sum of arc integrals is at most the circle integral

For a nonnegative continuous `1`-periodic integrand `G` and points of `[0, 1)`
pairwise circularly separated by at least `δ`, the arcs of length `δ` centred
at the points satisfy

```text
Σ_i ∫_{p_i − δ/2}^{p_i + δ/2} G ≤ ∫₀¹ G.
```

**Wraparound is handled explicitly.** Each arc is first transported — by the
periodicity of `G`, a shift by one period — to a start in `[0, 1)`
(`arc_integral_reduce`). The reduced starts are then `δ`-separated on the real
line and also contained in a window of length `1 − δ`
(`reduced_separation`): the circular separation splits into the linear gap
`δ ≤ |t − t'|` and the wraparound gap `|t − t'| ≤ 1 − δ`. A gap-telescoping
induction (`gap_sum_le`) bounds the sum of the real-line arcs by one integral
over `[m, m + 1]`, and `Function.Periodic.intervalIntegral_add_eq` brings that
to `[0, 1]`. The failure mode this excludes — treating the arcs as
sub-intervals of `[0, 1]` — never arises: the wraparound mass is counted once,
through the window `[m, m + 1]`.

Zero arithmetic content. Statement shapes fixed by the audit
`docs/sg_large_sieve.md` §4.4.
-/

namespace PsiQ2

open intervalIntegral

/-- **Gap telescoping**: arcs `[t, t + δ]` starting at `δ`-separated points of
`[m, b − δ]` have total integral at most `∫_m^b G`, for `G ≥ 0`. -/
theorem gap_sum_le (G : ℝ → ℝ) (hG : Continuous G) (hnn : ∀ x, 0 ≤ G x)
    (δ : ℝ) (hδ : 0 < δ) (s : Finset ℝ) :
    ∀ m b : ℝ, m ≤ b → (∀ t ∈ s, m ≤ t ∧ t + δ ≤ b) →
      (∀ t ∈ s, ∀ t' ∈ s, t ≠ t' → δ ≤ |t - t'|) →
        ∑ t ∈ s, ∫ x in t..(t + δ), G x ≤ ∫ x in m..b, G x := by
  induction s using Finset.induction_on_max with
  | empty =>
    intro m b hmb _ _
    simpa using intervalIntegral.integral_nonneg hmb (fun x _ => hnn x)
  | insert a s hlt ih =>
    intro m b hmb hmem hsep
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.sum_insert has]
    have hma : m ≤ a := (hmem a (Finset.mem_insert_self _ _)).1
    have hab : a + δ ≤ b := (hmem a (Finset.mem_insert_self _ _)).2
    have hs := ih m a hma (fun t ht => ⟨(hmem t (Finset.mem_insert_of_mem ht)).1, by
        have h1 := hsep a (Finset.mem_insert_self _ _) t (Finset.mem_insert_of_mem ht)
          (hlt t ht).ne'
        rw [abs_of_pos (by linarith [hlt t ht])] at h1
        linarith⟩)
      (fun t ht t' ht' h => hsep t (Finset.mem_insert_of_mem ht) t'
        (Finset.mem_insert_of_mem ht') h)
    have h1 : ∫ x in a..(a + δ), G x ≤ ∫ x in a..b, G x :=
      integral_mono_interval (μ := MeasureTheory.volume) le_rfl (by linarith) hab
        (Filter.Eventually.of_forall hnn) (hG.intervalIntegrable a b)
    have i1 : IntervalIntegrable G MeasureTheory.volume m a := hG.intervalIntegrable m a
    have i2 : IntervalIntegrable G MeasureTheory.volume a b := hG.intervalIntegrable a b
    have h2 := intervalIntegral.integral_add_adjacent_intervals i1 i2
    linarith

/-- A shift by one period: an arc starting at `y` and the arc starting at
`y + 1` have the same integral. -/
theorem arc_integral_shift (G : ℝ → ℝ) (hper : Function.Periodic G 1) (y δ : ℝ) :
    ∫ x in y..(y + δ), G x = ∫ x in (y + 1)..(y + 1 + δ), G x := by
  have h := intervalIntegral.integral_comp_add_right G (1 : ℝ) (a := y) (b := y + δ)
  have h2 : ∫ x in y..(y + δ), G (x + 1) = ∫ x in y..(y + δ), G x :=
    intervalIntegral.integral_congr (fun x _ => hper x)
  rw [h2] at h
  rw [h]
  congr 1
  ring

/-- **Reduction of an arc to a start in `[0, 1)`** — the wraparound step. The
centred arc `[p − δ/2, p + δ/2]` is replaced by `[f, f + δ]` with `f` its start
reduced modulo one period. -/
noncomputable def reducedStart (δ p : ℝ) : ℝ :=
  if 0 ≤ p - δ / 2 then p - δ / 2 else p - δ / 2 + 1

/-- The arc integral is unchanged by the reduction. -/
theorem arc_integral_reduce (G : ℝ → ℝ) (hper : Function.Periodic G 1) (δ p : ℝ) :
    ∫ x in (p - δ / 2)..(p + δ / 2), G x =
      ∫ x in (reducedStart δ p)..(reducedStart δ p + δ), G x := by
  have hup : p + δ / 2 = p - δ / 2 + δ := by ring
  unfold reducedStart
  split_ifs with h
  · rw [hup]
  · rw [hup, arc_integral_shift G hper]

/-- The reduced start is one of two explicit values. -/
theorem reducedStart_cases (δ p : ℝ) :
    (0 ≤ p - δ / 2 ∧ reducedStart δ p = p - δ / 2) ∨
      (p - δ / 2 < 0 ∧ reducedStart δ p = p - δ / 2 + 1) := by
  unfold reducedStart
  split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨not_le.mp h, rfl⟩

/-- **The reduced starts are separated both ways**: circular separation of the
points by `δ` gives the real-line gap `δ ≤ |f − f'|` *and* the wraparound gap
`|f − f'| ≤ 1 − δ`. -/
theorem reduced_separation {δ p p' : ℝ} (hδ : 0 < δ)
    (hp0 : 0 ≤ p) (hp1 : p < 1) (hp0' : 0 ≤ p') (hp1' : p' < 1)
    (hsep : δ ≤ circDist01 p p') :
    δ ≤ |reducedStart δ p - reducedStart δ p'| ∧
      |reducedStart δ p - reducedStart δ p'| ≤ 1 - δ := by
  unfold circDist01 at hsep
  rw [le_min_iff] at hsep
  obtain ⟨hs1, hs2⟩ := hsep
  rcases reducedStart_cases δ p with ⟨h1, e1⟩ | ⟨h1, e1⟩ <;>
    rcases reducedStart_cases δ p' with ⟨h2, e2⟩ | ⟨h2, e2⟩ <;>
    rcases abs_cases (p - p') with ⟨hA, hA'⟩ | ⟨hA, hA'⟩ <;>
    rcases abs_cases (reducedStart δ p - reducedStart δ p') with ⟨hB, hB'⟩ | ⟨hB, hB'⟩ <;>
    constructor <;> linarith

/-- **The circle comparison.** The sum of the integrals over the Farey-type
arcs is at most the integral over the whole circle. -/
theorem arc_sum_le_circle {ι : Type*} (G : ℝ → ℝ) (hG : Continuous G)
    (hper : Function.Periodic G 1) (hnn : ∀ x, 0 ≤ G x) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (s : Finset ι) (p : ι → ℝ) (hp0 : ∀ i ∈ s, 0 ≤ p i) (hp1 : ∀ i ∈ s, p i < 1)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → δ ≤ circDist01 (p i) (p j)) :
    ∑ i ∈ s, ∫ x in (p i - δ / 2)..(p i + δ / 2), G x ≤ ∫ x in (0 : ℝ)..1, G x := by
  classical
  set f : ι → ℝ := fun i => reducedStart δ (p i) with hf
  have hsum : ∑ i ∈ s, ∫ x in (p i - δ / 2)..(p i + δ / 2), G x =
      ∑ i ∈ s, ∫ x in (f i)..(f i + δ), G x :=
    Finset.sum_congr rfl (fun i _ => arc_integral_reduce G hper δ (p i))
  rw [hsum]
  have hfsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      δ ≤ |f i - f j| ∧ |f i - f j| ≤ 1 - δ := fun i hi j hj hij =>
    reduced_separation hδ (hp0 i hi) (hp1 i hi) (hp0 j hj) (hp1 j hj) (hsep i hi j hj hij)
  have hinj : ∀ i ∈ s, ∀ j ∈ s, f i = f j → i = j := by
    intro i hi j hj hij
    by_contra hne
    have := (hfsep i hi j hj hne).1
    rw [hij, sub_self, abs_zero] at this
    linarith
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using intervalIntegral.integral_nonneg zero_le_one (fun x _ => hnn x)
  have hT : (s.image f).Nonempty := hne.image f
  set m := (s.image f).min' hT with hm
  have hmmem : m ∈ s.image f := Finset.min'_mem _ _
  have hsumT : ∑ i ∈ s, ∫ x in (f i)..(f i + δ), G x =
      ∑ t ∈ s.image f, ∫ x in t..(t + δ), G x :=
    (Finset.sum_image (f := fun t => ∫ x in t..(t + δ), G x) (g := f) hinj).symm
  rw [hsumT]
  have hsepT : ∀ t ∈ s.image f, ∀ t' ∈ s.image f, t ≠ t' → δ ≤ |t - t'| := by
    intro t ht t' ht' htt
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ht'
    exact (hfsep i hi j hj (fun h => htt (by rw [h]))).1
  have hmemT : ∀ t ∈ s.image f, m ≤ t ∧ t + δ ≤ m + 1 := by
    intro t ht
    refine ⟨Finset.min'_le _ _ ht, ?_⟩
    by_cases htm : t = m
    · rw [htm]; linarith
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨j, hj, hjm⟩ := Finset.mem_image.mp hmmem
      have hij : i ≠ j := fun h => htm (by rw [← hjm, h])
      have h2 := (hfsep i hi j hj hij).2
      have hle : m ≤ f i := Finset.min'_le _ _ ht
      rw [← hjm] at hle ⊢
      rw [abs_of_nonneg (by linarith)] at h2
      linarith
  have key := gap_sum_le G hG hnn δ hδ (s.image f) m (m + 1) (by linarith) hmemT hsepT
  refine key.trans (le_of_eq ?_)
  have := hper.intervalIntegral_add_eq m 0
  rw [zero_add] at this
  exact this

end PsiQ2
