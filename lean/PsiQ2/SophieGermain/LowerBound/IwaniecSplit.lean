import PsiQ2.SophieGermain.LowerBound.IwaniecWeights
import PsiQ2.SophieGermain.LowerBound.WellFactorableHyp
import PsiQ2.SophieGermain.LowerBound.ChenMainTerms

/-!
# Iwaniec's Lemma 1 and the bilinear form of the boxed remainder (Brief 105, WS2)

**Unconditional file.** This is the combinatorial part of §3 of H. Iwaniec, *A new form of the
error term in the linear sieve*, Acta Arith. 37 (1980), 307–320, p. 312, applied to the boxed
weights of `IwaniecWeights.lean` (notes §60). Nothing here concerns the distribution of any
sequence, and no obligation changes status: in particular `wellFactorableLevel_obligation`
stays open, and nothing here is a count.

* **Lemma 1** (p. 312). A sequence `D₁ ⩾ ⋯ ⩾ D_r` with `D₁⋯D_{m−1}D_m² ⩽ D` for every `m`
  (`c2`) splits into two subsequences with products at most `M` and at most `N`, whenever
  `MN ⩾ D` (`lemma1_list`). Rosser's conditions on the interval endpoints give that hypothesis
  (`c2_of_admL`), with `D₁ < D^{1/2}` used for the untested first position of the lower sieve.
* **The count** (p. 311). A signature satisfying the hypothesis has at most `⌊ε⁻²⌋` entries,
  each at most `⌊ε⁻¹¹⌋`, so there are at most `(⌊ε⁻¹¹⌋ + 2)^{⌊ε⁻²⌋}` of them
  (`card_sigSet_le`), a bound depending only on `ε`; `card_sigSet_lt_exp` gives Iwaniec's
  `exp(8ε⁻³)`.
* **The bilinear form** (p. 312). The remainder `Σ_S λ(S) R(∏S)` of the boxed weights is a sum,
  over the signatures, of bilinear forms `Σ_{(m,n)=1} a_m b_n R(mn)` with `|a_m|, |b_n| ⩽ 1`
  (`boxRemainder_eq_sum_bilinear_gen`; for the Sophie Germain sequence,
  `boxedRemainder_eq_sum_bilinear`).

**Our completion** (notes §60.2). The source states Lemma 1 for admissible sequences and
leaves the rest of the passage to the bilinear form implicit. Written out here:
(i) the hypothesis `D₁⋯D_{m−1}D_m² ⩽ D` is derived from Rosser's conditions position by
position (`c2_of_admL`); (ii) the split is done once per signature, and the sets of primes with
a given signature are regrouped with the normalisation `N_σ`, the number of sub-multisets of
`σ` equal to its `M`-part (`regroup`), so that the coefficients depend on `m` and on `n`
separately; (iii) the pre-sifting factor `d < D^ε` goes into the `m` variable, as on p. 315, so
the lengths are `M' = ⌊D^ε M^{1+η}⌋ + 1` and `N' = ⌊N^{1+η}⌋ + 1` (`lenM`, `lenN`). The
admissibility of the two parts is not needed and is not proved.
-/

namespace PsiQ2

open Finset

namespace IwaniecSplit

attribute [local instance] Classical.propDecidable

open IwaniecWeights

/-! ### Lemma 1 on lists -/

/-- The hypothesis of Lemma 1 on a list read from the top: `m·x² ⩽ D'` at every position,
`m` the product of the earlier entries. -/
def c2 (Dl : ℝ) : ℝ → List ℝ → Prop
  | _, [] => True
  | m, x :: L => m * x ^ 2 ≤ Dl ∧ c2 Dl (m * x) L

theorem c2_mono {Dl Dl' : ℝ} (h : Dl ≤ Dl') : ∀ (L : List ℝ) (m : ℝ), c2 Dl m L → c2 Dl' m L
  | [], _, _ => trivial
  | _ :: L, _, ⟨h1, h2⟩ => ⟨h1.trans h, c2_mono h L _ h2⟩

/-- **Our completion**: Rosser's conditions (`admL`, level `D' ⩽ D''`) on a decreasing list of
entries `⩾ 1` give the hypothesis of Lemma 1 at level `D''`. A tested position has
`m·x³ < D'`; an untested one follows a tested one with a larger entry, except the first
position of the lower sieve, which needs `x² ⩽ D''` (Iwaniec's `D₁ < D^{1/2}`). -/
theorem c2_of_admL {Dl D' : ℝ} (hDl : Dl ≤ D') : ∀ (L : List ℝ) (k : ℕ) (m : ℝ),
    L.Pairwise (· ≥ ·) → (∀ x ∈ L, 1 ≤ x) → 0 ≤ m → admL Dl k m L →
    (k % 2 = 0 → ∀ x ∈ L, m * x ^ 2 ≤ D') → c2 D' m L
  | [], _, _, _, _, _, _, _ => trivial
  | x :: L, k, m, hpw, h1, hm, hadm, hhead => by
    obtain ⟨hx, hL⟩ := List.pairwise_cons.mp hpw
    obtain ⟨ha1, ha2⟩ := hadm
    have hx1 : 1 ≤ x := h1 x (by simp)
    have hmx : 0 ≤ m * x := mul_nonneg hm (by linarith)
    refine ⟨?_, c2_of_admL hDl L (k + 1) (m * x) hL (fun y hy => h1 y (List.mem_cons_of_mem _ hy))
      hmx ha2 ?_⟩
    · rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · exact hhead hk x (by simp)
      · have h3 := ha1 (by omega)
        have h4 : x ^ 2 ≤ x ^ 3 := by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx1)]
        have := mul_le_mul_of_nonneg_left h4 hm
        linarith
    · intro hk y hy
      have h3 := ha1 hk
      have hy1 : 1 ≤ y := h1 y (List.mem_cons_of_mem _ hy)
      have hyx : y ≤ x := hx y hy
      have h4 : y ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (by linarith) hyx 2
      have := mul_le_mul_of_nonneg_left h4 hmx
      have e : m * x * x ^ 2 = m * x ^ 3 := by ring
      linarith

/-- **Lemma 1** (Iwaniec, p. 312), on lists: under the hypothesis `c2` at level `MN`, the
entries split into two parts with products at most `M` and at most `N`. Proved by the
source's induction: `P_M P_N x² ⩽ MN` forces `P_M x ⩽ M` or `P_N x ⩽ N`. -/
theorem lemma1_list (g : ℕ → ℝ) (hg : ∀ n, 0 ≤ g n) {M N : ℝ} (hM : 0 < M) (hN : 0 < N) :
    ∀ (L : List ℕ) (PM PN : ℝ), 0 ≤ PM → 0 ≤ PN → PM ≤ M → PN ≤ N →
      c2 (M * N) (PM * PN) (L.map g) →
      ∃ σM σN : Multiset ℕ, σM + σN = (L : Multiset ℕ) ∧
        PM * (σM.map g).prod ≤ M ∧ PN * (σN.map g).prod ≤ N
  | [], _, _, _, _, hPM, hPN, _ => ⟨0, 0, by simp, by simpa using hPM, by simpa using hPN⟩
  | x :: L, PM, PN, h0M, h0N, hPM, hPN, hc => by
    simp only [List.map_cons] at hc
    obtain ⟨h1, h2⟩ := hc
    by_cases hcase : PM * g x ≤ M
    · obtain ⟨σM, σN, hs, hm, hn⟩ := lemma1_list g hg hM hN L (PM * g x) PN
        (mul_nonneg h0M (hg x)) h0N hcase hPN (by rwa [show PM * g x * PN = PM * PN * g x by ring])
      refine ⟨x ::ₘ σM, σN, ?_, ?_, hn⟩
      · rw [Multiset.cons_add, hs, Multiset.cons_coe]
      · rw [Multiset.map_cons, Multiset.prod_cons, ← mul_assoc]; exact hm
    · have hcase' : PN * g x ≤ N := by
        by_contra hc'
        push_neg at hcase hc'
        have := mul_lt_mul'' hcase hc' hM.le hN.le
        have e : PM * g x * (PN * g x) = PM * PN * g x ^ 2 := by ring
        linarith
      obtain ⟨σM, σN, hs, hm, hn⟩ := lemma1_list g hg hM hN L PM (PN * g x) h0M
        (mul_nonneg h0N (hg x)) hPM hcase' (by rwa [show PM * (PN * g x) = PM * PN * g x by ring])
      refine ⟨σM, x ::ₘ σN, ?_, hm, ?_⟩
      · rw [Multiset.add_cons, hs, Multiset.cons_coe]
      · rw [Multiset.map_cons, Multiset.prod_cons, ← mul_assoc]; exact hn

theorem c2_sq_le {D' : ℝ} : ∀ (L : List ℝ) (m : ℝ), c2 D' m L → (∀ x ∈ L, 1 ≤ x) → 1 ≤ m →
    ∀ x ∈ L, x ^ 2 ≤ D'
  | [], _, _, _, _, x, hx => by simp at hx
  | y :: L, m, ⟨h1, h2⟩, hL, hm, x, hx => by
    have hy : 1 ≤ y := hL y (by simp)
    rcases List.mem_cons.mp hx with rfl | hx
    · nlinarith [sq_nonneg x]
    · exact c2_sq_le L (m * y) h2 (fun z hz => hL z (List.mem_cons_of_mem _ hz)) (by nlinarith) x hx

theorem c2_pow_le {D' u : ℝ} (hu : 1 ≤ u) : ∀ (L : List ℝ) (m : ℝ), c2 D' m L →
    (∀ x ∈ L, u ≤ x) → 0 ≤ m → L ≠ [] → m * u ^ L.length ≤ D'
  | [], _, _, _, _, h => absurd rfl h
  | [x], m, ⟨h1, _⟩, hL, hm, _ => by
    have hx : u ≤ x := hL x (by simp)
    have hx2 : x ≤ x ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left (hx.trans hx2) hm
    simp only [List.length_singleton, pow_one]
    linarith
  | x :: y :: L, m, ⟨_, h2⟩, hL, hm, _ => by
    have hx : u ≤ x := hL x (by simp)
    have ih := c2_pow_le hu (y :: L) (m * x) h2 (fun z hz => hL z (List.mem_cons_of_mem _ hz))
      (mul_nonneg hm (by linarith)) (List.cons_ne_nil _ _)
    have hp : 0 ≤ u ^ (y :: L).length := pow_nonneg (by linarith) _
    have := mul_le_mul_of_nonneg_left hx (mul_nonneg hm hp)
    calc m * u ^ (x :: y :: L).length = m * u ^ (y :: L).length * u := by
          rw [List.length_cons, pow_succ, mul_assoc]
      _ ≤ m * u ^ (y :: L).length * x := this
      _ = m * x * u ^ (y :: L).length := by ring
      _ ≤ D' := ih

/-! ### Signatures as multisets: the regrouping -/

theorem powerset_map_eq {α β : Type*} (f : α → β) (s : Multiset α) :
    Multiset.powerset (s.map f) = s.powerset.map (Multiset.map f) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp [Multiset.powerset_cons, ih, Multiset.map_map]

theorem map_val_powerset (T : Finset ℕ) : T.powerset.val.map Finset.val = T.val.powerset := by
  simp [Finset.powerset, Multiset.map_pmap, Multiset.pmap_eq_map]

/-- The number of subsets of `T` with signature `μ` is the number of sub-multisets of the
signature of `T` equal to `μ`: it depends on `T` only through its signature. -/
theorem card_filter_sig_eq_count (b : ℕ → ℕ) (T : Finset ℕ) (μ : Multiset ℕ) :
    (T.powerset.filter (fun A => sig b A = μ)).card = (sig b T).powerset.count μ := by
  rw [sig, powerset_map_eq, ← map_val_powerset, Multiset.map_map, Multiset.count_map,
    Finset.card_def, Finset.filter_val]
  congr 1
  exact Multiset.filter_congr fun A _ => by simp [sig, eq_comm]

theorem sig_union (b : ℕ → ℕ) {A B : Finset ℕ} (h : Disjoint A B) :
    sig b (A ∪ B) = sig b A + sig b B := by
  unfold sig
  rw [← Finset.disjUnion_eq_union A B h]
  exact Multiset.map_add b A.val B.val

theorem card_split_eq (b : ℕ → ℕ) (Pl T : Finset ℕ) (hT : T ⊆ Pl) (μ ν : Multiset ℕ) :
    (Pl.powerset.filter (fun A => A ⊆ T ∧ sig b A = μ ∧ sig b (T \ A) = ν)).card =
      if sig b T = μ + ν then (μ + ν).powerset.count μ else 0 := by
  have hsplit : ∀ A ⊆ T, sig b T = sig b A + sig b (T \ A) := fun A hA => by
    rw [← sig_union b disjoint_sdiff, union_sdiff_of_subset hA]
  split_ifs with hσ
  · rw [← hσ, ← card_filter_sig_eq_count]
    congr 1
    ext A
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨_, hA, hμ, _⟩; exact ⟨hA, hμ⟩
    · rintro ⟨hA, hμ⟩
      refine ⟨hA.trans hT, hA, hμ, ?_⟩
      have := hsplit A hA
      rw [hσ, hμ] at this
      exact (add_left_cancel this).symm
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro A - ⟨hA, hμ, hν⟩
    exact hσ (by rw [hsplit A hA, hμ, hν])

/-- **The regrouping** (our completion): summing over disjoint pairs `(A, B)` with signatures
`μ`, `ν` counts every set `T` of signature `μ + ν` exactly `N_σ` times, `N_σ` the number of
sub-multisets of `μ + ν` equal to `μ`. -/
theorem regroup (b : ℕ → ℕ) (Pl : Finset ℕ) (μ ν : Multiset ℕ) (F : Finset ℕ → ℝ) :
    ∑ A ∈ Pl.powerset, ∑ B ∈ Pl.powerset,
      (if Disjoint A B ∧ sig b A = μ ∧ sig b B = ν then F (A ∪ B) else 0) =
    ((μ + ν).powerset.count μ : ℝ) *
      ∑ T ∈ Pl.powerset, (if sig b T = μ + ν then F T else 0) := by
  rw [← sum_product', ← sum_filter]
  have hmid : ∑ x ∈ (Pl.powerset ×ˢ Pl.powerset).filter
      (fun x => Disjoint x.1 x.2 ∧ sig b x.1 = μ ∧ sig b x.2 = ν), F (x.1 ∪ x.2) =
      ∑ y ∈ (Pl.powerset ×ˢ Pl.powerset).filter
        (fun y => y.2 ⊆ y.1 ∧ sig b y.2 = μ ∧ sig b (y.1 \ y.2) = ν), F y.1 := by
    refine sum_nbij' (fun x => (x.1 ∪ x.2, x.1)) (fun y => (y.2, y.1 \ y.2)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨A, B⟩ h
      simp only [mem_filter, mem_product, mem_powerset] at h ⊢
      obtain ⟨⟨hA, hB⟩, hd, hμ, hν⟩ := h
      exact ⟨⟨union_subset hA hB, hA⟩, subset_union_left, hμ, by rw [union_sdiff_cancel_left hd]; exact hν⟩
    · rintro ⟨T, A⟩ h
      simp only [mem_filter, mem_product, mem_powerset] at h ⊢
      obtain ⟨⟨hT, _⟩, hAT, hμ, hν⟩ := h
      exact ⟨⟨hAT.trans hT, sdiff_subset.trans hT⟩, disjoint_sdiff, hμ, hν⟩
    · rintro ⟨A, B⟩ h
      simp only [mem_filter, mem_product, mem_powerset] at h
      simp only [union_sdiff_cancel_left h.2.1]
    · rintro ⟨T, A⟩ h
      simp only [mem_filter, mem_product, mem_powerset] at h
      simp only [union_sdiff_of_subset h.2.1]
    · intro x _; rfl
  rw [hmid, sum_filter, sum_product, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  dsimp only
  rw [← sum_filter, sum_const, card_split_eq b Pl T (mem_powerset.mp hT) μ ν, nsmul_eq_mul]
  split_ifs <;> simp

/-! ### Sets of primes -/

theorem prod_inj_of_prime {S S' : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (hS' : ∀ p ∈ S', p.Prime)
    (h : ∏ p ∈ S, p = ∏ p ∈ S', p) : S = S' := by
  rw [← Nat.primeFactors_prod hS, ← Nat.primeFactors_prod hS', h]

theorem coprime_prod_iff_disjoint {S B : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hB : ∀ p ∈ B, p.Prime) : Nat.Coprime (∏ p ∈ S, p) (∏ p ∈ B, p) ↔ Disjoint S B := by
  rw [Nat.coprime_prod_left_iff, Finset.disjoint_left]
  refine forall₂_congr fun p hp => ?_
  rw [Nat.coprime_prod_right_iff]
  constructor
  · intro h hpB; exact (Nat.coprime_primes (hS p hp) (hB p hpB)).mp (h p hpB) rfl
  · intro h q hq
    exact (Nat.coprime_primes (hS p hp) (hB q hq)).mpr fun e => h (by rw [e]; exact hq)

/-- A sum `Σ_S [m = ∏ S] w(S)` over sets of primes has at most one nonzero term. -/
theorem abs_sum_ite_prod_le {X : Finset (Finset ℕ)} (hX : ∀ S ∈ X, ∀ p ∈ S, p.Prime)
    (w : Finset ℕ → ℝ) (hw : ∀ S ∈ X, |w S| ≤ 1) (m : ℕ) :
    |∑ S ∈ X, if m = ∏ p ∈ S, p then w S else 0| ≤ 1 := by
  rw [← sum_filter]
  have hcard : (X.filter (fun S => m = ∏ p ∈ S, p)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro S hS S' hS'
    rw [mem_filter] at hS hS'
    exact prod_inj_of_prime (hX S hS.1) (hX S' hS'.1) (hS.2.symm.trans hS'.2)
  calc _ ≤ ∑ S ∈ X.filter (fun S => m = ∏ p ∈ S, p), |w S| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ S ∈ X.filter (fun S => m = ∏ p ∈ S, p), (1 : ℝ) :=
        sum_le_sum fun S hS => hw S (mem_filter.mp hS).1
    _ = ((X.filter (fun S => m = ∏ p ∈ S, p)).card : ℝ) := by rw [sum_const, nsmul_one]
    _ ≤ 1 := by exact_mod_cast hcard

theorem exists_of_sum_ite_ne_zero {X : Finset (Finset ℕ)} {w : Finset ℕ → ℝ} {m : ℕ}
    (h : (∑ S ∈ X, if m = ∏ p ∈ S, p then w S else 0) ≠ 0) :
    ∃ S ∈ X, m = ∏ p ∈ S, p ∧ w S ≠ 0 := by
  obtain ⟨S, hS, hne⟩ := exists_ne_zero_of_sum_ne_zero h
  by_cases hm : m = ∏ p ∈ S, p
  · rw [if_pos hm] at hne; exact ⟨S, hS, hm, hne⟩
  · rw [if_neg hm] at hne; exact absurd rfl hne

/-- A product of odd primes below `z` is a positive squarefree number with odd prime factors
below `z`. -/
theorem prod_primes_props {S : Finset ℕ} {z : ℝ} (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z) :
    1 ≤ ∏ p ∈ S, p ∧ Squarefree (∏ p ∈ S, p) ∧
      ∀ q : ℕ, q.Prime → q ∣ ∏ p ∈ S, p → q ≠ 2 ∧ (q : ℝ) < z := by
  have hpr : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have hpos : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hpr p hp).pos
  refine ⟨hpos, ?_, fun q hq hdvd => ?_⟩
  · have := Nat.squarefree_prod_primeFactors (∏ p ∈ S, p)
    rwa [Nat.primeFactors_prod hpr] at this
  · have hmem : q ∈ S := by
      rw [← Nat.primeFactors_prod hpr]; exact Nat.mem_primeFactors.mpr ⟨hq, hdvd, hpos.ne'⟩
    exact (hS q hmem).2

/-! ### Large and small parts -/

/-- The box index of a prime. -/
noncomputable abbrev bI (D ε : ℝ) : ℕ → ℕ := fun p => boxIdx D ε p

variable {D ε : ℝ}

theorem disjoint_large_small (D ε : ℝ) (S : Finset ℕ) :
    Disjoint (largePart D ε S) (smallPart D ε S) :=
  disjoint_filter_filter_not S S _

theorem prod_large_mul_small (D ε : ℝ) (S : Finset ℕ) :
    (∏ p ∈ largePart D ε S, p) * (∏ p ∈ smallPart D ε S, p) = ∏ p ∈ S, p := by
  rw [← prod_union (disjoint_large_small D ε S)]
  unfold largePart smallPart
  rw [filter_union_filter_not_eq]

theorem largePart_union {P T d : Finset ℕ} (hT : T ⊆ largePart D ε P)
    (hd : d ⊆ smallPart D ε P) : largePart D ε (T ∪ d) = T := by
  ext p
  simp only [largePart, mem_filter, mem_union]
  constructor
  · rintro ⟨hp | hp, hge⟩
    · exact hp
    · exact absurd hge (mem_filter.mp (hd hp)).2
  · intro hp; exact ⟨Or.inl hp, (mem_filter.mp (hT hp)).2⟩

theorem smallPart_union {P T d : Finset ℕ} (hT : T ⊆ largePart D ε P)
    (hd : d ⊆ smallPart D ε P) : smallPart D ε (T ∪ d) = d := by
  ext p
  simp only [smallPart, mem_filter, mem_union]
  constructor
  · rintro ⟨hp | hp, hge⟩
    · exact absurd (mem_filter.mp (hT hp)).2 hge
    · exact hp
  · intro hp; exact ⟨Or.inr hp, (mem_filter.mp (hd hp)).2⟩

/-- A sum over the subsets of `P` as a double sum over the large and the small part. -/
theorem sum_powerset_split (D ε : ℝ) (P : Finset ℕ) (f : Finset ℕ → ℝ) :
    ∑ S ∈ P.powerset, f S =
      ∑ T ∈ (largePart D ε P).powerset, ∑ d ∈ (smallPart D ε P).powerset, f (T ∪ d) := by
  rw [← sum_product']
  refine sum_nbij' (fun S => (largePart D ε S, smallPart D ε S)) (fun x => x.1 ∪ x.2)
    ?_ ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_powerset, mem_product] at hS ⊢
    exact ⟨filter_subset_filter _ hS, filter_subset_filter _ hS⟩
  · rintro ⟨T, d⟩ h
    simp only [mem_powerset, mem_product] at h ⊢
    exact union_subset (h.1.trans (filter_subset _ _)) (h.2.trans (filter_subset _ _))
  · intro S _
    exact filter_union_filter_not_eq _ _
  · rintro ⟨T, d⟩ h
    simp only [mem_powerset, mem_product] at h
    simp only [largePart_union h.1 h.2, smallPart_union h.1 h.2]
  · intro S _
    simp only [largePart, smallPart, filter_union_filter_not_eq]

/-- The size of the large part (p. 312): primes in boxes with endpoint product at most `M`
have product at most `M^{1+η}`. -/
theorem prod_large_le (hD : 1 < D) (hε : 0 < ε) {A : Finset ℕ}
    {μ : Multiset ℕ} (hsig : sig (bI D ε) A = μ) {M : ℝ}
    (hμ : (μ.map (gridPt D ε)).prod ≤ M) :
    ((∏ p ∈ A, p : ℕ) : ℝ) ≤ M ^ (1 + eta ε) := by
  have hθ : 0 ≤ 1 + eta ε := by linarith [eta_pos hε]
  have hg0 : ∀ p ∈ A, 0 ≤ gridPt D ε (boxIdx D ε p) := fun p _ =>
    (gridPt_pos (by linarith) _).le
  have h1 : ((∏ p ∈ A, p : ℕ) : ℝ) ≤ ∏ p ∈ A, gridPt D ε (boxIdx D ε p) ^ (1 + eta ε) := by
    push_cast
    exact Finset.prod_le_prod₀ (fun p _ => Nat.cast_nonneg p)
      fun p _ => (lt_gridPt_boxIdx_rpow hD hε p).le
  rw [Real.finsetProd_rpow A _ hg0] at h1
  have h2 : ∏ p ∈ A, gridPt D ε (boxIdx D ε p) = (μ.map (gridPt D ε)).prod := by
    rw [← hsig, sig, Multiset.map_map, Finset.prod_eq_multiset_prod]; rfl
  rw [h2] at h1
  have h3 : 0 ≤ (μ.map (gridPt D ε)).prod := Multiset.prod_nonneg fun x hx => by
    obtain ⟨n, -, rfl⟩ := Multiset.mem_map.mp hx
    exact (gridPt_pos (by linarith) n).le
  exact h1.trans (Real.rpow_le_rpow h3 hμ hθ)

/-! ### Signatures with the hypothesis of Lemma 1, and their number -/

/-- The hypothesis of Lemma 1 for a signature, at level `D`, on the interval endpoints. -/
def sigC2 (D ε : ℝ) (σ : Multiset ℕ) : Prop := c2 D 1 ((σ.sort (· ≥ ·)).map (gridPt D ε))

theorem sort_map_pairwise (hD : 1 < D) (hε : 0 < ε) (σ : Multiset ℕ) :
    ((σ.sort (· ≥ ·)).map (gridPt D ε)).Pairwise (· ≥ ·) :=
  List.pairwise_map.mpr ((Multiset.pairwise_sort σ (· ≥ ·)).imp fun h =>
    (gridPt_strictMono hD hε).monotone h)

/-- Rosser's conditions on a signature at a level `D' ⩽ D` give the hypothesis of Lemma 1,
when every endpoint has square at most `D`. -/
theorem sigC2_of_sigAdm (hD : 1 < D) (hε : 0 < ε) {Dl : ℝ} (hDl : Dl ≤ D) {k : ℕ}
    {σ : Multiset ℕ} (hsq : ∀ n ∈ σ, gridPt D ε n ^ 2 ≤ D)
    (h : sigAdm Dl (gridPt D ε) k σ) : sigC2 D ε σ := by
  refine c2_of_admL hDl _ k 1 (sort_map_pairwise hD hε σ) ?_ zero_le_one h ?_
  · intro x hx
    obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
    exact one_le_gridPt hD.le hε n
  · intro _ x hx
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hx
    rw [one_mul]
    exact hsq n ((Multiset.mem_sort _).mp hn)

theorem one_le_of_mem_sort_map (hD : 1 < D) (hε : 0 < ε) {σ : Multiset ℕ} :
    ∀ x ∈ (σ.sort (· ≥ ·)).map (gridPt D ε), 1 ≤ x := fun x hx => by
  obtain ⟨n, -, rfl⟩ := List.mem_map.mp hx
  exact one_le_gridPt hD.le hε n

/-- A signature with the hypothesis of Lemma 1 has at most `⌊ε⁻²⌋` entries: every endpoint is at
least `D^{ε²}` and their product is at most `D`. -/
theorem sigC2_card_le (hD : 1 < D) (hε : 0 < ε) {σ : Multiset ℕ} (h : sigC2 D ε σ) :
    Multiset.card σ ≤ ⌊1 / ε ^ 2⌋₊ := by
  rcases Multiset.empty_or_exists_mem σ with rfl | ⟨n, hn⟩
  · simp
  have hu : 1 ≤ gridPt D ε 0 := one_le_gridPt hD.le hε 0
  have hne : (σ.sort (· ≥ ·)).map (gridPt D ε) ≠ [] := by
    intro h0
    have : gridPt D ε n ∈ (σ.sort (· ≥ ·)).map (gridPt D ε) :=
      List.mem_map_of_mem ((Multiset.mem_sort _).mpr hn)
    rw [h0] at this; simp at this
  have hge : ∀ x ∈ (σ.sort (· ≥ ·)).map (gridPt D ε), gridPt D ε 0 ≤ x := fun x hx => by
    obtain ⟨m, -, rfl⟩ := List.mem_map.mp hx
    exact (gridPt_strictMono hD hε).monotone (Nat.zero_le m)
  have key := c2_pow_le hu _ 1 h hge zero_le_one hne
  rw [List.length_map, Multiset.length_sort, one_mul, gridPt_zero, ← Real.rpow_natCast,
    ← Real.rpow_mul (by linarith)] at key
  have h1 : ε ^ 2 * (Multiset.card σ : ℝ) ≤ 1 :=
    (Real.rpow_le_rpow_left_iff hD).mp (by rwa [Real.rpow_one])
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_comm (ε ^ 2) (Multiset.card σ : ℝ)]

/-- Every entry of a signature with the hypothesis of Lemma 1 is at most `⌊ε⁻¹¹⌋`: its endpoint
`D^{ε²(1+η)^n}` has square at most `D`, and `(1+η)^n ⩾ nη`. -/
theorem sigC2_mem_le (hD : 1 < D) (hε : 0 < ε) {σ : Multiset ℕ} (h : sigC2 D ε σ) :
    ∀ n ∈ σ, n ≤ ⌊1 / ε ^ 11⌋₊ := by
  intro n hn
  have hsq := c2_sq_le _ 1 h (one_le_of_mem_sort_map hD hε) le_rfl (gridPt D ε n)
    (List.mem_map_of_mem ((Multiset.mem_sort _).mpr hn))
  unfold gridPt at hsq
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)] at hsq
  have h1 : ε ^ 2 * (1 + eta ε) ^ n * ((2 : ℕ) : ℝ) ≤ 1 :=
    (Real.rpow_le_rpow_left_iff hD).mp (by rwa [Real.rpow_one])
  have hη := eta_pos hε
  have h2 : 1 + (n : ℝ) * eta ε ≤ (1 + eta ε) ^ n := one_add_mul_le_pow (by linarith) n
  have h4 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ε)
  have e : ε ^ 2 * (1 + (n : ℝ) * eta ε) = ε ^ 2 + (n : ℝ) * ε ^ 11 := by unfold eta; ring
  push_cast at h1
  have h3 : (n : ℝ) * ε ^ 11 ≤ 1 := by nlinarith [sq_nonneg ε]
  apply Nat.le_floor
  rw [le_div_iff₀ (by positivity)]
  exact h3

/-- The signatures of the large subsets of `P` that satisfy the hypothesis of Lemma 1. -/
noncomputable def sigSet (D ε : ℝ) (P : Finset ℕ) : Finset (Multiset ℕ) :=
  ((largePart D ε P).powerset.image (sig (bI D ε))).filter (sigC2 D ε)

theorem sigC2_of_mem_sigSet {P : Finset ℕ} {σ : Multiset ℕ} (h : σ ∈ sigSet D ε P) :
    sigC2 D ε σ := (mem_filter.mp h).2

/-- **The count** (Iwaniec p. 311, with an explicit bound of the same kind): at most
`(⌊ε⁻¹¹⌋ + 2)^{⌊ε⁻²⌋}` signatures, a bound depending only on `ε`. -/
theorem card_sigSet_le (hD : 1 < D) (hε : 0 < ε) (P : Finset ℕ) :
    (sigSet D ε P).card ≤ (⌊1 / ε ^ 11⌋₊ + 2) ^ ⌊1 / ε ^ 2⌋₊ := by
  set R := ⌊1 / ε ^ 2⌋₊
  set K := ⌊1 / ε ^ 11⌋₊
  have hT : (Fintype.piFinset fun _ : Fin R => (range (K + 1)).insertNone).card =
      (K + 2) ^ R := by
    rw [Fintype.card_piFinset, prod_const, card_insertNone, card_range, card_univ,
      Fintype.card_fin]
  rw [← hT]
  refine card_le_card_of_injOn (fun σ (i : Fin R) => (σ.sort (· ≥ ·))[i.val]?) ?_ ?_
  · intro σ hσ
    have h := (mem_filter.mp hσ).2
    rw [mem_coe, Fintype.mem_piFinset]
    intro i
    rw [mem_insertNone]
    intro n hn
    have hmem : n ∈ σ := (Multiset.mem_sort _).mp (List.mem_of_getElem? hn)
    exact mem_range.mpr (Nat.lt_succ_of_le (sigC2_mem_le hD hε h n hmem))
  · intro σ hσ τ hτ he
    have hσc := sigC2_card_le hD hε (mem_filter.mp hσ).2
    have hτc := sigC2_card_le hD hε (mem_filter.mp hτ).2
    rw [← Multiset.sort_eq (s := σ) (r := (· ≥ ·)), ← Multiset.sort_eq (s := τ) (r := (· ≥ ·))]
    congr 1
    apply List.ext_getElem?
    intro i
    by_cases hi : i < R
    · exact congrFun he ⟨i, hi⟩
    · rw [List.getElem?_eq_none (by rw [Multiset.length_sort]; omega),
        List.getElem?_eq_none (by rw [Multiset.length_sort]; omega)]

/-- **Iwaniec's form of the count** (p. 311: `|𝒟^ν| < exp(8ε⁻³)`), for `0 < ε ⩽ 1`, from
`card_sigSet_le`: `(ε⁻¹¹ + 2)^{ε⁻²} ⩽ (3ε⁻¹¹)^{ε⁻²}`, `log 3 ⩽ 2` and `log t ⩽ t/e`. -/
theorem card_sigSet_lt_exp (hD : 1 < D) (hε : 0 < ε) (hε1 : ε ≤ 1) (P : Finset ℕ) :
    ((sigSet D ε P).card : ℝ) < Real.exp (8 / ε ^ 3) := by
  set t := 1 / ε with ht_def
  have ht : 1 ≤ t := by rw [ht_def, le_div_iff₀ hε]; linarith
  have ht0 : 0 < t := by linarith
  have hinv : ∀ n : ℕ, 1 / ε ^ n = t ^ n := fun n => by rw [ht_def, one_div, one_div, inv_pow]
  have hK : (((⌊1 / ε ^ 11⌋₊ + 2 : ℕ)) : ℝ) ≤ 3 * t ^ 11 := by
    have h1 : ((⌊1 / ε ^ 11⌋₊ : ℕ) : ℝ) ≤ 1 / ε ^ 11 := Nat.floor_le (by positivity)
    have h3 : 1 ≤ t ^ 11 := one_le_pow₀ ht
    push_cast
    linarith [hinv 11]
  have hR : ((⌊1 / ε ^ 2⌋₊ : ℕ) : ℝ) ≤ t ^ 2 := by
    have h1 : ((⌊1 / ε ^ 2⌋₊ : ℕ) : ℝ) ≤ 1 / ε ^ 2 := Nat.floor_le (by positivity)
    exact h1.trans (hinv 2).le
  have hB : (1 : ℝ) ≤ 3 * t ^ 11 := by nlinarith [one_le_pow₀ ht (n := 11)]
  calc ((sigSet D ε P).card : ℝ) ≤ (((⌊1 / ε ^ 11⌋₊ + 2) ^ ⌊1 / ε ^ 2⌋₊ : ℕ) : ℝ) := by
        exact_mod_cast card_sigSet_le hD hε P
    _ ≤ (3 * t ^ 11) ^ (⌊1 / ε ^ 2⌋₊ : ℕ) := by
        rw [Nat.cast_pow]; exact pow_le_pow_left₀ (by positivity) hK _
    _ = (3 * t ^ 11) ^ ((⌊1 / ε ^ 2⌋₊ : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (3 * t ^ 11) ^ (t ^ 2) := Real.rpow_le_rpow_of_exponent_le hB hR
    _ = Real.exp (t ^ 2 * Real.log (3 * t ^ 11)) := by
        rw [Real.rpow_def_of_pos (by positivity), mul_comm]
    _ < Real.exp (8 / ε ^ 3) := by
        apply Real.exp_lt_exp.mpr
        have hlog : Real.log (3 * t ^ 11) = Real.log 3 + 11 * Real.log t := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
        have hl3 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
        have hlt : Real.log t ≤ t / Real.exp 1 := by
          have h := Real.log_le_sub_one_of_pos (div_pos ht0 (Real.exp_pos 1))
          rw [Real.log_div ht0.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
          linarith
        have he : (27 / 10 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
        have hte : t / Real.exp 1 ≤ t / (27 / 10) :=
          div_le_div_of_nonneg_left ht0.le (by norm_num) he.le
        have h8 : 8 / ε ^ 3 = 8 * t ^ 3 := by rw [← hinv, mul_one_div]
        rw [hlog, h8]
        have hX : Real.log 3 + 11 * Real.log t ≤ 2 * t + 11 * (t / (27 / 10)) := by linarith
        have ht2 : 0 < t ^ 2 := by positivity
        have ht3 : 0 < t ^ 3 := by positivity
        have e : t ^ 2 * (2 * t + 11 * (t / (27 / 10))) = (164 / 27) * t ^ 3 := by ring
        calc t ^ 2 * (Real.log 3 + 11 * Real.log t)
            ≤ t ^ 2 * (2 * t + 11 * (t / (27 / 10))) := mul_le_mul_of_nonneg_left hX ht2.le
          _ = (164 / 27) * t ^ 3 := e
          _ < 8 * t ^ 3 := by linarith

/-! ### Lemma 1 once per signature, and the coefficients -/

/-- Lemma 1 applied to a signature: a split `σ = σ_M + σ_N` with endpoint products at most `M`
and `N` (chosen; `(0, σ)` if there is none). -/
noncomputable def splitPair (D ε M N : ℝ) (σ : Multiset ℕ) : Multiset ℕ × Multiset ℕ :=
  if h : ∃ q : Multiset ℕ × Multiset ℕ, q.1 + q.2 = σ ∧ (q.1.map (gridPt D ε)).prod ≤ M ∧
      (q.2.map (gridPt D ε)).prod ≤ N then Classical.choose h else (0, σ)

/-- **Lemma 1 for a signature** (Iwaniec p. 312): under the hypothesis `c2` at level `D ⩽ MN`,
with `M, N ⩾ 1`, the split exists. -/
theorem splitPair_spec (hD : 1 < D) (_hε : 0 < ε) {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hMN : D ≤ M * N) {σ : Multiset ℕ} (hσ : sigC2 D ε σ) :
    (splitPair D ε M N σ).1 + (splitPair D ε M N σ).2 = σ ∧
      ((splitPair D ε M N σ).1.map (gridPt D ε)).prod ≤ M ∧
      ((splitPair D ε M N σ).2.map (gridPt D ε)).prod ≤ N := by
  have hex : ∃ q : Multiset ℕ × Multiset ℕ, q.1 + q.2 = σ ∧ (q.1.map (gridPt D ε)).prod ≤ M ∧
      (q.2.map (gridPt D ε)).prod ≤ N := by
    obtain ⟨σM, σN, hs, hm, hn⟩ := lemma1_list (gridPt D ε)
      (fun n => (gridPt_pos (by linarith) n).le) (by linarith) (by linarith)
      (σ.sort (· ≥ ·)) 1 1 zero_le_one zero_le_one hM hN
      (by rw [one_mul]; exact c2_mono hMN _ _ hσ)
    refine ⟨(σM, σN), ?_, by simpa using hm, by simpa using hn⟩
    rw [hs, Multiset.sort_eq]
  unfold splitPair
  rw [dif_pos hex]
  exact Classical.choose_spec hex

/-- `N_σ`: the number of sub-multisets of `σ` equal to its `M`-part. -/
noncomputable def normN (D ε M N : ℝ) (σ : Multiset ℕ) : ℕ :=
  σ.powerset.count (splitPair D ε M N σ).1

theorem one_le_normN (hD : 1 < D) (hε : 0 < ε) {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hMN : D ≤ M * N) {σ : Multiset ℕ} (hσ : sigC2 D ε σ) : (1 : ℝ) ≤ normN D ε M N σ := by
  obtain ⟨hsum, -, -⟩ := splitPair_spec hD hε hM hN hMN hσ
  have hle : (splitPair D ε M N σ).1 ≤ σ :=
    calc (splitPair D ε M N σ).1 ≤ (splitPair D ε M N σ).1 + (splitPair D ε M N σ).2 :=
          Multiset.le_add_right _ _
      _ = σ := hsum
  have : 1 ≤ normN D ε M N σ := Multiset.count_pos.mpr (Multiset.mem_powerset.mpr hle)
  exact_mod_cast this

/-- The weight of a set `S ⊆ P` in the `m` variable: `Λ(σ, d)/N_σ` if the large part of `S`
has the `M`-part of `σ` as signature, `d` the small part of `S`. -/
noncomputable def wA (D ε M N : ℝ) (Λ : Multiset ℕ → Finset ℕ → ℝ) (σ : Multiset ℕ)
    (S : Finset ℕ) : ℝ :=
  if sig (bI D ε) (largePart D ε S) = (splitPair D ε M N σ).1 then
    Λ σ (smallPart D ε S) / (normN D ε M N σ : ℝ) else 0

/-- The weight of a set `B` of large primes in the `n` variable: `1` if its signature is the
`N`-part of `σ`. -/
noncomputable def wB (D ε M N : ℝ) (σ : Multiset ℕ) (B : Finset ℕ) : ℝ :=
  if sig (bI D ε) B = (splitPair D ε M N σ).2 then 1 else 0

/-- The coefficient `a_m` of the bilinear form of signature `σ`. -/
noncomputable def coefA (D ε M N : ℝ) (P : Finset ℕ) (Λ : Multiset ℕ → Finset ℕ → ℝ)
    (σ : Multiset ℕ) (m : ℕ) : ℝ :=
  ∑ S ∈ P.powerset, if m = ∏ p ∈ S, p then wA D ε M N Λ σ S else 0

/-- The coefficient `b_n` of the bilinear form of signature `σ`. -/
noncomputable def coefB (D ε M N : ℝ) (P : Finset ℕ) (σ : Multiset ℕ) (n : ℕ) : ℝ :=
  ∑ B ∈ (largePart D ε P).powerset, if n = ∏ p ∈ B, p then wB D ε M N σ B else 0

/-- The length of the `m` variable: `M' = ⌊D^ε M^{1+η}⌋ + 1` (the pre-sifting factor `d < D^ε`
goes into `m`, as on p. 315). -/
noncomputable def lenM (D ε M : ℝ) : ℕ := ⌊D ^ ε * M ^ (1 + eta ε)⌋₊ + 1

/-- The length of the `n` variable: `N' = ⌊N^{1+η}⌋ + 1`. -/
noncomputable def lenN (ε N : ℝ) : ℕ := ⌊N ^ (1 + eta ε)⌋₊ + 1

theorem wA_ne_zero {M N : ℝ} {Λ : Multiset ℕ → Finset ℕ → ℝ} {σ : Multiset ℕ} {S : Finset ℕ}
    (h : wA D ε M N Λ σ S ≠ 0) :
    sig (bI D ε) (largePart D ε S) = (splitPair D ε M N σ).1 ∧ Λ σ (smallPart D ε S) ≠ 0 := by
  unfold wA at h
  by_cases h1 : sig (bI D ε) (largePart D ε S) = (splitPair D ε M N σ).1
  · rw [if_pos h1] at h
    exact ⟨h1, fun h0 => h (by rw [h0, zero_div])⟩
  · rw [if_neg h1] at h; exact absurd rfl h

theorem wB_ne_zero {M N : ℝ} {σ : Multiset ℕ} {B : Finset ℕ} (h : wB D ε M N σ B ≠ 0) :
    sig (bI D ε) B = (splitPair D ε M N σ).2 := by
  unfold wB at h
  by_contra h1; rw [if_neg h1] at h; exact h rfl

theorem prod_lt_lenM (hD : 1 < D) (hε : 0 < ε) {M : ℝ} (hM : 0 ≤ M) {S : Finset ℕ}
    {μ : Multiset ℕ} (hsig : sig (bI D ε) (largePart D ε S) = μ)
    (hμ : (μ.map (gridPt D ε)).prod ≤ M)
    (hd : ((∏ p ∈ smallPart D ε S, p : ℕ) : ℝ) < D ^ ε) : ∏ p ∈ S, p < lenM D ε M := by
  unfold lenM
  apply Nat.lt_succ_of_le
  apply Nat.le_floor
  rw [← prod_large_mul_small D ε S, Nat.cast_mul]
  have h1 := prod_large_le hD hε hsig hμ
  have h0 : (0 : ℝ) ≤ ((∏ p ∈ smallPart D ε S, p : ℕ) : ℝ) := Nat.cast_nonneg _
  calc ((∏ p ∈ largePart D ε S, p : ℕ) : ℝ) * ((∏ p ∈ smallPart D ε S, p : ℕ) : ℝ)
      ≤ M ^ (1 + eta ε) * D ^ ε := mul_le_mul h1 hd.le h0 (Real.rpow_nonneg hM _)
    _ = D ^ ε * M ^ (1 + eta ε) := mul_comm _ _

theorem prod_lt_lenN (hD : 1 < D) (hε : 0 < ε) {N : ℝ} {B : Finset ℕ} {ν : Multiset ℕ}
    (hsig : sig (bI D ε) B = ν) (hν : (ν.map (gridPt D ε)).prod ≤ N) :
    ∏ p ∈ B, p < lenN ε N := by
  unfold lenN
  exact Nat.lt_succ_of_le (Nat.le_floor (prod_large_le hD hε hsig hν))

/-! ### The bilinear form -/

theorem sum_sum_ite_eq (M' N' X Y : ℕ) (w v : ℝ) (Φ : ℕ → ℝ) :
    ∑ m ∈ range M', ∑ n ∈ range N',
      (if Nat.Coprime m n then (if m = X then w else 0) * (if n = Y then v else 0) * Φ (m * n)
        else 0) =
      if X < M' ∧ Y < N' ∧ Nat.Coprime X Y then w * v * Φ (X * Y) else 0 := by
  have : ∀ m n, (if Nat.Coprime m n then (if m = X then w else 0) * (if n = Y then v else 0) *
      Φ (m * n) else 0) =
      if n = Y then (if m = X then (if Nat.Coprime X Y then w * v * Φ (X * Y) else 0) else 0)
        else 0 := by
    intro m n
    by_cases hm : m = X <;> by_cases hn : n = Y <;> simp [hm, hn]
  simp_rw [this]
  by_cases hY : Y < N' <;> by_cases hX : X < M' <;> simp [Finset.sum_ite_eq', hX, hY]

theorem sum4_comm {α β γ δ : Type*} (a : Finset α) (b : Finset β) (c : Finset γ) (d : Finset δ)
    (f : α → β → γ → δ → ℝ) :
    ∑ x ∈ a, ∑ y ∈ b, ∑ z ∈ c, ∑ t ∈ d, f x y z t =
      ∑ z ∈ c, ∑ t ∈ d, ∑ x ∈ a, ∑ y ∈ b, f x y z t := by
  calc _ = ∑ x ∈ a, ∑ z ∈ c, ∑ y ∈ b, ∑ t ∈ d, f x y z t :=
        sum_congr rfl fun x _ => sum_comm
    _ = ∑ z ∈ c, ∑ x ∈ a, ∑ y ∈ b, ∑ t ∈ d, f x y z t := sum_comm
    _ = ∑ z ∈ c, ∑ x ∈ a, ∑ t ∈ d, ∑ y ∈ b, f x y z t :=
        sum_congr rfl fun z _ => sum_congr rfl fun x _ => sum_comm
    _ = _ := sum_congr rfl fun z _ => sum_comm

/-- Opening a bilinear form whose coefficients are sums `Σ_S [m = ∏ S] w(S)`. -/
theorem bilinear_expand (M' N' : ℕ) (X Y : Finset (Finset ℕ)) (w v : Finset ℕ → ℝ)
    (Φ : ℕ → ℝ) :
    ∑ m ∈ range M', ∑ n ∈ (range N').filter (fun n => Nat.Coprime m n),
      (∑ S ∈ X, if m = ∏ p ∈ S, p then w S else 0) *
        (∑ B ∈ Y, if n = ∏ p ∈ B, p then v B else 0) * Φ (m * n) =
    ∑ S ∈ X, ∑ B ∈ Y, if (∏ p ∈ S, p) < M' ∧ (∏ p ∈ B, p) < N' ∧
        Nat.Coprime (∏ p ∈ S, p) (∏ p ∈ B, p) then
      w S * v B * Φ ((∏ p ∈ S, p) * ∏ p ∈ B, p) else 0 := by
  have hL : ∀ m ∈ range M', ∑ n ∈ (range N').filter (fun n => Nat.Coprime m n),
      (∑ S ∈ X, if m = ∏ p ∈ S, p then w S else 0) *
        (∑ B ∈ Y, if n = ∏ p ∈ B, p then v B else 0) * Φ (m * n) =
      ∑ n ∈ range N', ∑ S ∈ X, ∑ B ∈ Y, (if Nat.Coprime m n then
        (if m = ∏ p ∈ S, p then w S else 0) * (if n = ∏ p ∈ B, p then v B else 0) * Φ (m * n)
        else 0) := by
    intro m _
    rw [sum_filter]
    refine sum_congr rfl fun n _ => ?_
    split_ifs
    · rw [sum_mul_sum, sum_mul]
      exact sum_congr rfl fun S _ => by rw [sum_mul]
    · simp
  rw [sum_congr rfl hL, sum4_comm]
  refine sum_congr rfl fun S _ => sum_congr rfl fun B _ => ?_
  exact sum_sum_ite_eq M' N' _ _ (w S) (v B) Φ

/-- **One signature** (our completion of p. 312): the bilinear form of signature `σ` is the part
of the remainder over the sets whose large part has signature `σ`. -/
theorem bilinear_sigma_eq (hD : 1 < D) (hε : 0 < ε) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : D ≤ M * N)
    (Λ : Multiset ℕ → Finset ℕ → ℝ)
    (hΛd : ∀ σ, ∀ d ⊆ smallPart D ε P, Λ σ d ≠ 0 → ((∏ p ∈ d, p : ℕ) : ℝ) < D ^ ε)
    (R : ℕ → ℝ) {σ : Multiset ℕ} (hσ : sigC2 D ε σ) :
    ∑ m ∈ range (lenM D ε M), ∑ n ∈ (range (lenN ε N)).filter (fun n => Nat.Coprime m n),
        coefA D ε M N P Λ σ m * coefB D ε M N P σ n * R (m * n) =
      ∑ T ∈ (largePart D ε P).powerset, ∑ d ∈ (smallPart D ε P).powerset,
        if sig (bI D ε) T = σ then Λ σ d * R (∏ p ∈ T ∪ d, p) else 0 := by
  obtain ⟨hsum, hμ, hν⟩ := splitPair_spec hD hε hM hN hMN hσ
  have hN1 := one_le_normN hD hε hM hN hMN hσ
  have hPl : ∀ p ∈ largePart D ε P, p.Prime := fun p hp => hP p (mem_filter.mp hp).1
  unfold coefA coefB
  rw [bilinear_expand]
  have step2 : ∀ S ∈ P.powerset, ∀ B ∈ (largePart D ε P).powerset,
      (if (∏ p ∈ S, p) < lenM D ε M ∧ (∏ p ∈ B, p) < lenN ε N ∧
          Nat.Coprime (∏ p ∈ S, p) (∏ p ∈ B, p) then
        wA D ε M N Λ σ S * wB D ε M N σ B * R ((∏ p ∈ S, p) * ∏ p ∈ B, p) else 0) =
      if Disjoint S B then
        wA D ε M N Λ σ S * wB D ε M N σ B * R ((∏ p ∈ S, p) * ∏ p ∈ B, p) else 0 := by
    intro S hS B hB
    have hSP := mem_powerset.mp hS
    have hBP := mem_powerset.mp hB
    have hcop := coprime_prod_iff_disjoint (fun p hp => hP p (hSP hp))
      (fun p hp => hPl p (hBP hp))
    by_cases ht : wA D ε M N Λ σ S * wB D ε M N σ B = 0
    · simp [ht]
    · obtain ⟨hsA, hΛ0⟩ := wA_ne_zero (left_ne_zero_of_mul ht)
      have hsB := wB_ne_zero (right_ne_zero_of_mul ht)
      have h1 := prod_lt_lenM hD hε (by linarith) hsA hμ
        (hΛd σ _ (filter_subset_filter _ hSP) hΛ0)
      have h2 := prod_lt_lenN hD hε hsB hν
      simp only [hcop, h1, h2, true_and]
  rw [sum_congr rfl fun S hS => sum_congr rfl fun B hB => step2 S hS B hB,
    sum_powerset_split D ε P]
  have step4 : ∀ A ∈ (largePart D ε P).powerset, ∀ d ∈ (smallPart D ε P).powerset,
      ∀ B ∈ (largePart D ε P).powerset,
      (if Disjoint (A ∪ d) B then wA D ε M N Λ σ (A ∪ d) * wB D ε M N σ B *
          R ((∏ p ∈ A ∪ d, p) * ∏ p ∈ B, p) else 0) =
      Λ σ d / (normN D ε M N σ : ℝ) *
        (if Disjoint A B ∧ sig (bI D ε) A = (splitPair D ε M N σ).1 ∧
            sig (bI D ε) B = (splitPair D ε M N σ).2 then R (∏ p ∈ A ∪ B ∪ d, p) else 0) := by
    intro A hA d hd B hB
    have hA' := mem_powerset.mp hA
    have hd' := mem_powerset.mp hd
    have hB' := mem_powerset.mp hB
    have hdB : Disjoint d B := (disjoint_large_small D ε P).symm.mono hd' hB'
    have hAd : Disjoint A d := (disjoint_large_small D ε P).mono hA' hd'
    have hdisj : Disjoint (A ∪ d) B ↔ Disjoint A B := by
      rw [disjoint_union_left]; simp [hdB]
    have hwA : wA D ε M N Λ σ (A ∪ d) = if sig (bI D ε) A = (splitPair D ε M N σ).1 then
        Λ σ d / (normN D ε M N σ : ℝ) else 0 := by
      unfold wA; rw [largePart_union hA' hd', smallPart_union hA' hd']
    by_cases hAB : Disjoint A B
    · have hprod : (∏ p ∈ A ∪ d, p) * ∏ p ∈ B, p = ∏ p ∈ A ∪ B ∪ d, p := by
        rw [prod_union hAd, prod_union (disjoint_union_left.mpr ⟨hAd, hdB.symm⟩),
          prod_union hAB]
        ring
      rw [if_pos (hdisj.mpr hAB), hwA, hprod]
      unfold wB
      by_cases h1 : sig (bI D ε) A = (splitPair D ε M N σ).1 <;>
        by_cases h2 : sig (bI D ε) B = (splitPair D ε M N σ).2 <;> simp [h1, h2, hAB]
    · rw [if_neg (fun h => hAB (hdisj.mp h))]
      simp [hAB]
  rw [sum_congr rfl fun A hA => sum_congr rfl fun d hd => sum_congr rfl fun B hB =>
    step4 A hA d hd B hB]
  simp_rw [← mul_sum]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have step6 : ∀ d ∈ (smallPart D ε P).powerset,
      Λ σ d / (normN D ε M N σ : ℝ) * ∑ A ∈ (largePart D ε P).powerset,
        ∑ B ∈ (largePart D ε P).powerset,
          (if Disjoint A B ∧ sig (bI D ε) A = (splitPair D ε M N σ).1 ∧
            sig (bI D ε) B = (splitPair D ε M N σ).2 then R (∏ p ∈ A ∪ B ∪ d, p) else 0) =
      ∑ T ∈ (largePart D ε P).powerset,
        if sig (bI D ε) T = σ then Λ σ d * R (∏ p ∈ T ∪ d, p) else 0 := by
    intro d _
    rw [regroup (bI D ε) (largePart D ε P) _ _ (fun T => R (∏ p ∈ T ∪ d, p)), hsum]
    have hN0 : (normN D ε M N σ : ℝ) ≠ 0 := by linarith
    rw [show (σ.powerset.count (splitPair D ε M N σ).1 : ℝ) = (normN D ε M N σ : ℝ) from rfl,
      ← mul_assoc, div_mul_cancel₀ _ hN0, mul_sum]
    refine sum_congr rfl fun T _ => ?_
    split_ifs <;> simp
  rw [sum_congr rfl step6]
  exact sum_comm

/-- **The remainder as a sum of bilinear forms** (Iwaniec p. 312, with our completion), for any
remainder function `R` and any weight `Λ(σ, d)` of the boxed shape: a function of the signature
`σ` of the large part and of the small part `d`, vanishing unless `σ` satisfies the hypothesis
of Lemma 1 and `d < D^ε`. Unconditional. -/
theorem boxRemainder_eq_sum_bilinear_gen (hD : 1 < D) (hε : 0 < ε) {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : D ≤ M * N)
    (Λ : Multiset ℕ → Finset ℕ → ℝ)
    (hΛc : ∀ T ⊆ largePart D ε P, ∀ d ⊆ smallPart D ε P,
      Λ (sig (bI D ε) T) d ≠ 0 → sigC2 D ε (sig (bI D ε) T))
    (hΛd : ∀ σ, ∀ d ⊆ smallPart D ε P, Λ σ d ≠ 0 → ((∏ p ∈ d, p : ℕ) : ℝ) < D ^ ε)
    (R : ℕ → ℝ) :
    ∑ S ∈ P.powerset, Λ (sig (bI D ε) (largePart D ε S)) (smallPart D ε S) * R (∏ p ∈ S, p) =
      ∑ σ ∈ sigSet D ε P, ∑ m ∈ range (lenM D ε M),
        ∑ n ∈ (range (lenN ε N)).filter (fun n => Nat.Coprime m n),
          coefA D ε M N P Λ σ m * coefB D ε M N P σ n * R (m * n) := by
  rw [sum_congr rfl fun σ (hσ : σ ∈ sigSet D ε P) => bilinear_sigma_eq hD hε hP hM hN hMN Λ
    hΛd R (sigC2_of_mem_sigSet hσ), sum_powerset_split D ε P]
  symm
  calc ∑ σ ∈ sigSet D ε P, ∑ T ∈ (largePart D ε P).powerset, ∑ d ∈ (smallPart D ε P).powerset,
        (if sig (bI D ε) T = σ then Λ σ d * R (∏ p ∈ T ∪ d, p) else 0)
      = ∑ T ∈ (largePart D ε P).powerset, ∑ d ∈ (smallPart D ε P).powerset,
          ∑ σ ∈ sigSet D ε P,
            (if sig (bI D ε) T = σ then Λ σ d * R (∏ p ∈ T ∪ d, p) else 0) := by
        rw [sum_comm]; exact sum_congr rfl fun T _ => sum_comm
    _ = _ := by
        refine sum_congr rfl fun T hT => sum_congr rfl fun d hd => ?_
        rw [largePart_union (mem_powerset.mp hT) (mem_powerset.mp hd),
          smallPart_union (mem_powerset.mp hT) (mem_powerset.mp hd), sum_ite_eq]
        split_ifs with hmem
        · rfl
        · by_cases hΛ0 : Λ (sig (bI D ε) T) d = 0
          · rw [hΛ0, zero_mul]
          · exact absurd (mem_filter.mpr ⟨mem_image_of_mem _ hT,
              hΛc T (mem_powerset.mp hT) d (mem_powerset.mp hd) hΛ0⟩) hmem

/-- **The coefficients are Iwaniec's** (`WellFactorableHyp.IwaniecCoeff`): `|a_m| ⩽ 1`, and
`a_m ≠ 0` only for squarefree `1 ⩽ m < M'` with odd prime factors below `z`. -/
theorem coefA_iwaniecCoeff (hD : 1 < D) (hε : 0 < ε) {P : Finset ℕ} {z : ℝ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z) {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hMN : D ≤ M * N) (Λ : Multiset ℕ → Finset ℕ → ℝ) (hΛ1 : ∀ σ d, |Λ σ d| ≤ 1)
    (hΛd : ∀ σ, ∀ d ⊆ smallPart D ε P, Λ σ d ≠ 0 → ((∏ p ∈ d, p : ℕ) : ℝ) < D ^ ε)
    {σ : Multiset ℕ} (hσ : sigC2 D ε σ) :
    WellFactorableHyp.IwaniecCoeff z (lenM D ε M) (coefA D ε M N P Λ σ) := by
  obtain ⟨-, hμ, -⟩ := splitPair_spec hD hε hM hN hMN hσ
  have hN1 := one_le_normN hD hε hM hN hMN hσ
  intro m
  refine ⟨?_, fun hm => ?_⟩
  · refine abs_sum_ite_prod_le (fun S hS p hp => (hP p (mem_powerset.mp hS hp)).1) _
      (fun S _ => ?_) m
    unfold wA
    split_ifs
    · rw [abs_div, Nat.abs_cast]
      exact div_le_one_of_le₀ ((hΛ1 _ _).trans hN1) (by linarith)
    · simp
  · unfold coefA at hm
    obtain ⟨S, hS, rfl, hw⟩ := exists_of_sum_ite_ne_zero hm
    have hSP := mem_powerset.mp hS
    obtain ⟨hsA, hΛ0⟩ := wA_ne_zero hw
    obtain ⟨h1, h2, h3⟩ := prod_primes_props (fun p hp => hP p (hSP hp))
    exact ⟨h1, prod_lt_lenM hD hε (by linarith) hsA hμ
      (hΛd σ _ (filter_subset_filter _ hSP) hΛ0), h2, h3⟩

theorem coefB_iwaniecCoeff (hD : 1 < D) (hε : 0 < ε) {P : Finset ℕ} {z : ℝ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z) {M N : ℝ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hMN : D ≤ M * N) {σ : Multiset ℕ} (hσ : sigC2 D ε σ) :
    WellFactorableHyp.IwaniecCoeff z (lenN ε N) (coefB D ε M N P σ) := by
  obtain ⟨-, -, hν⟩ := splitPair_spec hD hε hM hN hMN hσ
  have hPl : ∀ B ∈ (largePart D ε P).powerset, ∀ p ∈ B, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z :=
    fun B hB p hp => hP p (mem_filter.mp (mem_powerset.mp hB hp)).1
  intro n
  refine ⟨?_, fun hn => ?_⟩
  · refine abs_sum_ite_prod_le (fun B hB p hp => (hPl B hB p hp).1) _ (fun B _ => ?_) n
    unfold wB; split_ifs <;> simp
  · unfold coefB at hn
    obtain ⟨B, hB, rfl, hw⟩ := exists_of_sum_ite_ne_zero hn
    obtain ⟨h1, h2, h3⟩ := prod_primes_props (hPl B hB)
    exact ⟨h1, prod_lt_lenN hD hε (wB_ne_zero hw) hν, h2, h3⟩

/-! ### The boxed weights of `IwaniecWeights.lean` -/

/-- The upper boxed weight as a function of the signature `σ` of the large part and of the small
part `d` (Iwaniec (17) with Lemma 4). -/
noncomputable def lamUp (D ε : ℝ) (σ : Multiset ℕ) (d : Finset ℕ) : ℝ :=
  if 0 ≤ boxLam D (1 + eta ε) (gridPt D ε) 1 σ then
    boxLam D (1 + eta ε) (gridPt D ε) 1 σ * RosserWeights.rosserUpper (D ^ ε) d
  else boxLam D (1 + eta ε) (gridPt D ε) 1 σ * RosserWeights.rosserLower (D ^ ε) d

/-- The lower boxed weight as a function of the signature and the small part (Iwaniec (18) with
Lemma 4). -/
noncomputable def lamLow (D ε : ℝ) (σ : Multiset ℕ) (d : Finset ℕ) : ℝ :=
  if 0 ≤ boxLam D (1 + eta ε) (gridPt D ε) 0 σ then
    boxLam D (1 + eta ε) (gridPt D ε) 0 σ * RosserWeights.rosserLower (D ^ ε) d
  else boxLam D (1 + eta ε) (gridPt D ε) 0 σ * RosserWeights.rosserUpper (D ^ ε) d

theorem boxUpperW_eq_lamUp (D ε : ℝ) (S : Finset ℕ) :
    boxUpperW D ε S = lamUp D ε (sig (bI D ε) (largePart D ε S)) (smallPart D ε S) := rfl

theorem boxLowerW_eq_lamLow (D ε : ℝ) (S : Finset ℕ) :
    boxLowerW D ε S = lamLow D ε (sig (bI D ε) (largePart D ε S)) (smallPart D ε S) := rfl

theorem abs_lamUp_le (D ε : ℝ) (σ : Multiset ℕ) (d : Finset ℕ) : |lamUp D ε σ d| ≤ 1 := by
  have h1 := abs_boxLam_le D (1 + eta ε) (gridPt D ε) 1 σ
  unfold lamUp
  split_ifs <;> rw [abs_mul]
  · exact mul_le_one₀ h1 (abs_nonneg _) (RosserWeights.abs_rosserUpper_le _ _)
  · exact mul_le_one₀ h1 (abs_nonneg _) (RosserWeights.abs_rosserLower_le _ _)

theorem abs_lamLow_le (D ε : ℝ) (σ : Multiset ℕ) (d : Finset ℕ) : |lamLow D ε σ d| ≤ 1 := by
  have h1 := abs_boxLam_le D (1 + eta ε) (gridPt D ε) 0 σ
  unfold lamLow
  split_ifs <;> rw [abs_mul]
  · exact mul_le_one₀ h1 (abs_nonneg _) (RosserWeights.abs_rosserLower_le _ _)
  · exact mul_le_one₀ h1 (abs_nonneg _) (RosserWeights.abs_rosserUpper_le _ _)

theorem small_lt_rpow (hD : 1 < D) (hε1 : ε ≤ 1) (hε : 0 < ε) {P : Finset ℕ} :
    ∀ p ∈ smallPart D ε P, (p : ℝ) < D ^ ε := by
  intro p hp
  have h := (mem_filter.mp hp).2
  rw [not_le, gridPt_zero] at h
  exact h.trans_le (Real.rpow_le_rpow_of_exponent_le hD.le (by nlinarith))

/-- The fundamental-lemma factor has `d < D^ε` (Lemma 4: `φ_d = 0` for `d ⩾ D^ε`). -/
theorem prod_lt_of_rosser_ne_zero (hD : 1 < D) (hε : 0 < ε) (hε1 : ε ≤ 1) {P d : Finset ℕ}
    (hd : d ⊆ smallPart D ε P)
    (h : RosserWeights.rosserUpper (D ^ ε) d ≠ 0 ∨ RosserWeights.rosserLower (D ^ ε) d ≠ 0) :
    ((∏ p ∈ d, p : ℕ) : ℝ) < D ^ ε := by
  have h1 : 1 < D ^ ε := Real.one_lt_rpow hD hε
  rcases h with h | h
  · exact RosserWeights.rosserUpper_support h1 h
  · exact RosserWeights.rosserLower_support h1 (small_lt_rpow hD hε1 hε) hd h

/-- A nonzero boxed coefficient gives the hypothesis of Lemma 1, when every prime of `P` has
square at most `D` (Iwaniec's `z < D^{1/2}`). -/
theorem sigC2_of_boxLam_ne_zero (hD : 1 < D) (hε : 0 < ε) {k : ℕ} {P T : Finset ℕ}
    (hP2 : ∀ p ∈ P, (p : ℝ) ^ 2 ≤ D) (hT : T ⊆ largePart D ε P)
    (h : boxLam D (1 + eta ε) (gridPt D ε) k (sig (bI D ε) T) ≠ 0) :
    sigC2 D ε (sig (bI D ε) T) := by
  have hadm : sigAdm (if (Multiset.card (sig (bI D ε) T) + k) % 2 = 1 then D
      else D ^ (1 / (1 + eta ε))) (gridPt D ε) k (sig (bI D ε) T) := by
    by_contra hc; unfold boxLam at h; rw [if_neg hc] at h; exact h rfl
  have hη := eta_pos hε
  refine sigC2_of_sigAdm hD hε ?_ ?_ hadm
  · split_ifs
    · exact le_rfl
    · calc D ^ (1 / (1 + eta ε)) ≤ D ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hD.le
            (by rw [div_le_one (by linarith)]; linarith)
        _ = D := Real.rpow_one D
  · intro n hn
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hn
    have hpL := hT (Finset.mem_val.mp hp)
    have h1 := gridPt_boxIdx_le hD hε (mem_filter.mp hpL).2
    have h0 := (gridPt_pos (D := D) (ε := ε) (by linarith) (boxIdx D ε p)).le
    calc gridPt D ε (bI D ε p) ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ ≤ D := hP2 p (mem_filter.mp hpL).1

theorem lamUp_props (hD : 1 < D) (hε : 0 < ε) (hε1 : ε ≤ 1) {P : Finset ℕ}
    (hP2 : ∀ p ∈ P, (p : ℝ) ^ 2 ≤ D) :
    (∀ T ⊆ largePart D ε P, ∀ d ⊆ smallPart D ε P,
      lamUp D ε (sig (bI D ε) T) d ≠ 0 → sigC2 D ε (sig (bI D ε) T)) ∧
    (∀ σ, ∀ d ⊆ smallPart D ε P, lamUp D ε σ d ≠ 0 → ((∏ p ∈ d, p : ℕ) : ℝ) < D ^ ε) := by
  refine ⟨fun T hT d _ h => ?_, fun σ d hd h => ?_⟩
  · refine sigC2_of_boxLam_ne_zero hD hε hP2 hT (k := 1) ?_
    unfold lamUp at h
    split_ifs at h <;> exact left_ne_zero_of_mul h
  · refine prod_lt_of_rosser_ne_zero hD hε hε1 hd ?_
    unfold lamUp at h
    split_ifs at h
    · exact Or.inl (right_ne_zero_of_mul h)
    · exact Or.inr (right_ne_zero_of_mul h)

theorem lamLow_props (hD : 1 < D) (hε : 0 < ε) (hε1 : ε ≤ 1) {P : Finset ℕ}
    (hP2 : ∀ p ∈ P, (p : ℝ) ^ 2 ≤ D) :
    (∀ T ⊆ largePart D ε P, ∀ d ⊆ smallPart D ε P,
      lamLow D ε (sig (bI D ε) T) d ≠ 0 → sigC2 D ε (sig (bI D ε) T)) ∧
    (∀ σ, ∀ d ⊆ smallPart D ε P, lamLow D ε σ d ≠ 0 → ((∏ p ∈ d, p : ℕ) : ℝ) < D ^ ε) := by
  refine ⟨fun T hT d _ h => ?_, fun σ d hd h => ?_⟩
  · refine sigC2_of_boxLam_ne_zero hD hε hP2 hT (k := 0) ?_
    unfold lamLow at h
    split_ifs at h <;> exact left_ne_zero_of_mul h
  · refine prod_lt_of_rosser_ne_zero hD hε hε1 hd ?_
    unfold lamLow at h
    split_ifs at h
    · exact Or.inr (right_ne_zero_of_mul h)
    · exact Or.inl (right_ne_zero_of_mul h)

/-! ### The Sophie Germain sequence -/

open ChenMainTerms ChenPositiveCount LinearSieve WellFactorableHyp

theorem sq_le_of_lt {P : Finset ℕ} {z : ℝ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z)
    (hz : z ^ 2 ≤ D) : ∀ p ∈ P, (p : ℝ) ^ 2 ≤ D := fun p hp =>
  (pow_le_pow_left₀ (Nat.cast_nonneg p) (hP p hp).2.2.le 2).trans hz

/-- **The boxed upper remainder is a sum of Iwaniec bilinear forms** (Iwaniec 1980, p. 312, with
our completion; unconditional). For the sequence `2p + 1` (`seqA`), with `P` a set of odd primes
below `z ⩽ D^{1/2}` and `M, N ⩾ 1`, `MN ⩾ D`:
* the remainder `Σ_{S ⊆ P} λ⁺_box(S) r_S` is the sum over the signatures `σ ∈ sigSet` of
  `bilinearRemainder x M' N' a_σ b_σ`, with `M' = ⌊D^ε M^{1+η}⌋ + 1` and `N' = ⌊N^{1+η}⌋ + 1`;
* every `a_σ`, `b_σ` is an `IwaniecCoeff` coefficient: `|a|, |b| ⩽ 1`, supported on squarefree
  numbers below the length with odd prime factors below `z`;
* there are at most `(⌊ε⁻¹¹⌋ + 2)^{⌊ε⁻²⌋}` signatures.
Nothing is assumed about the distribution of primes, and nothing here bounds the remainder:
that is the open `wellFactorableLevel_obligation`. -/
theorem boxedRemainder_eq_sum_bilinear (x : ℕ) {z M N : ℝ} (hD : 1 < D) (hε : 0 < ε)
    (hε1 : ε ≤ 1) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z)
    (hz : z ^ 2 ≤ D) (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : D ≤ M * N) :
    (∑ S ∈ P.powerset, boxUpperW D ε S *
        sieveRemainder (seqA x) (NChen x) (msLogWeightSum x) gInst S =
      ∑ σ ∈ sigSet D ε P, bilinearRemainder x (lenM D ε M) (lenN ε N)
        (coefA D ε M N P (lamUp D ε) σ) (coefB D ε M N P σ)) ∧
    (∀ σ ∈ sigSet D ε P, IwaniecCoeff z (lenM D ε M) (coefA D ε M N P (lamUp D ε) σ) ∧
      IwaniecCoeff z (lenN ε N) (coefB D ε M N P σ)) ∧
    (sigSet D ε P).card ≤ (⌊1 / ε ^ 11⌋₊ + 2) ^ ⌊1 / ε ^ 2⌋₊ := by
  have hPr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨hc, hd⟩ := lamUp_props hD hε hε1 (sq_le_of_lt hP hz)
  refine ⟨?_, fun σ hσ => ⟨coefA_iwaniecCoeff hD hε hP hM hN hMN _ (abs_lamUp_le D ε) hd
    (sigC2_of_mem_sigSet hσ), coefB_iwaniecCoeff hD hε hP hM hN hMN (sigC2_of_mem_sigSet hσ)⟩,
    card_sigSet_le hD hε P⟩
  rw [sum_congr rfl fun S hS => by
    rw [sieveRemainder_seqA x S fun q hq => hPr q (mem_powerset.mp hS hq),
      boxUpperW_eq_lamUp]]
  exact boxRemainder_eq_sum_bilinear_gen hD hε hPr hM hN hMN _ hc hd (msRemainder x)

/-- **The boxed lower remainder is a sum of Iwaniec bilinear forms**: the same statement for
the lower weights `λ⁻_box`, the side on which the 3/11 route needs a level above `1/2`
(notes §59.1). Unconditional. -/
theorem boxedRemainderLower_eq_sum_bilinear (x : ℕ) {z M N : ℝ} (hD : 1 < D) (hε : 0 < ε)
    (hε1 : ε ≤ 1) {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) < z)
    (hz : z ^ 2 ≤ D) (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : D ≤ M * N) :
    (∑ S ∈ P.powerset, boxLowerW D ε S *
        sieveRemainder (seqA x) (NChen x) (msLogWeightSum x) gInst S =
      ∑ σ ∈ sigSet D ε P, bilinearRemainder x (lenM D ε M) (lenN ε N)
        (coefA D ε M N P (lamLow D ε) σ) (coefB D ε M N P σ)) ∧
    (∀ σ ∈ sigSet D ε P, IwaniecCoeff z (lenM D ε M) (coefA D ε M N P (lamLow D ε) σ) ∧
      IwaniecCoeff z (lenN ε N) (coefB D ε M N P σ)) ∧
    (sigSet D ε P).card ≤ (⌊1 / ε ^ 11⌋₊ + 2) ^ ⌊1 / ε ^ 2⌋₊ := by
  have hPr : ∀ p ∈ P, p.Prime := fun p hp => (hP p hp).1
  obtain ⟨hc, hd⟩ := lamLow_props hD hε hε1 (sq_le_of_lt hP hz)
  refine ⟨?_, fun σ hσ => ⟨coefA_iwaniecCoeff hD hε hP hM hN hMN _ (abs_lamLow_le D ε) hd
    (sigC2_of_mem_sigSet hσ), coefB_iwaniecCoeff hD hε hP hM hN hMN (sigC2_of_mem_sigSet hσ)⟩,
    card_sigSet_le hD hε P⟩
  rw [sum_congr rfl fun S hS => by
    rw [sieveRemainder_seqA x S fun q hq => hPr q (mem_powerset.mp hS hq),
      boxLowerW_eq_lamLow]]
  exact boxRemainder_eq_sum_bilinear_gen hD hε hPr hM hN hMN _ hc hd (msRemainder x)

end IwaniecSplit

end PsiQ2
