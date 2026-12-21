import PsiQ2.SophieGermain.LowerBound.Basic

/-!
# The well-factorable interface (Brief 48, WS2)

A reusable formal framework for Iwaniec's well-factorable coefficients — the
shape in which the linear sieve remainder must be controlled for the Chen
application. **This file is an interface and its finite algebra only.** Explicitly
out of scope (never proved, never hypothesized away here): the bilinear/type-II
estimates themselves, the large sieve, Siegel–Walfisz, and any proof of a
distribution estimate. The interface is the deliverable; the estimates are later
programmes.

## Fidelity to the literature (line-by-line, per `docs/sg_chen_bridge.md` §5)

The definition is primitive in the **[FI2010] shape** (Definition 12.1,
snippet-verified at page 255, equation (12.90)):

  `λ` well-factorable of level `D` ⟺ for **any** `M, N ≥ 1` with `MN = D` there
  are 1-bounded `α, β` supported on `m ≤ M`, `n ≤ N` with
  `λ(d) = Σ_{mn = d} α(m)β(n)`.

- **Level versus order are separate parameters.** The level `D` is the size of
  the factorized modulus product. No "order" parameter exists in the binary
  form in any of the three read sources; the count `L(ε)` of coefficient
  *systems* in the remainder is a separate object (see `wfLevelCount` naming
  discipline — it is never called "order"). Should a `k`-fold generalization
  ever enter this project, its order parameter must be added explicitly; it is
  never conflated with the level here.
- **The factorisation property is universal in the decomposition**: the
  quantifier is *for every* `(M, N)` with `MN = D` — exactly as [FI2010]
  Definition 12.1, [MS2017] inline, and the substance of [Iwaniec1980]
  Remark 2/(14). This is the content that makes the remainder controllable by
  bilinear estimates at *every* split point simultaneously.
- **Uniformity**: the factors `α, β` depend on the decomposition `(M, N)` —
  there is no uniformity across decompositions in any source, and none is
  imposed here.
- **Weights**: sign unrestricted within `[−1, 1]` (the factors are real-valued,
  absolutely bounded by `1`); support exactly `m ≤ M`, `n ≤ N` as in FI
  (Iwaniec's original remainder uses strict `m < M`, `n < N` — the difference
  is the off-by-one documented in §5(b) of the bridge document; the inclusive
  FI form is primitive here); no boundedness of `λ` itself is imposed — none is
  needed, because the degenerate split makes it automatic
  (`wellFactorable_pointwise_le_one`); see `MSWellFactorable` for the
  redundant strengthening MS2017 writes explicitly.

The **[MS2017] strengthening** — `|λ(d)| ≤ 1` pointwise on `[1, R]` — is kept
as a separate marked predicate (`MSWellFactorable`), because the obligations
quote MS2017 verbatim and fidelity to the source text requires retaining it.
It is, however, **redundant**: the quantification over *all* decompositions
includes the degenerate split `M = D`, `N = 1`, at which the witnesses are
pinned — `β` vanishes at every `n ≥ 2`, the convolution collapses to
`λ(d) = α(d)·β(1)`, and the pointwise bound follows. (The large-convolution
scenario — `2^{ω(d)}` factorisations at squarefree `d` — is real for a *given*
convolution but is never realized by a well-factorable system, precisely
because the same `λ` must also factor at the degenerate split. The contrary
claim this comment formerly made was mathematically incorrect as reasoning
about these definitions; see `docs/sg_chen_bridge.md` §8 for the literature
resolution.) The trivial direction (MS ⟹ FI) is machine-checked below, and the
equivalence `MSWellFactorable ↔ WellFactorable` is machine-checked as
`msWellFactorable_iff_wellFactorable`.

## Usage audit (Brief 48a)

`MSWellFactorable` is never instantiated anywhere in the library — it is an
unproved hypothesis shape, not a proved construction. Its only direct
occurrences are the obligation quantifications of `AnalyticObligations.lean`
(lines quoting Hypothesis 6.3 verbatim); it reaches the L4 bundle and the
chain only through those obligations. Since `msWellFactorable_iff_wellFactorable`
machine-checks the equivalence of the two predicates at every level `R ≥ 1` —
and every level the chain uses is `x^{1/2−ε}`-scale, hence `≥ 1` eventually —
**the strength of the hypotheses the chain assumes is exactly unchanged** by
the definitional decision: the predicates are coextensive, so quantifying over
one is quantifying over the other. What changes is only the documentation of
*why*: the MS pointwise conjunct is not an additional constraint the paper
imposes beyond the convolution form but a consequence of it, and the
hypothesis quoting MS verbatim therefore assumes neither more nor less than
the primitive form would.

## What is proved here unconditionally

Finite algebra only — no analytic content is smuggled in: every theorem in this
file is a finite identity or finite inequality about explicit weights. The
remainder rearrangement (`weighted_remainder_factorisation`) is the algebraic
heart: it is exactly the step that lets a distribution estimate of bilinear
shape control a sieve remainder — and it is a finite identity, proved here with
no distribution input of any kind.
-/

namespace PsiQ2

open Finset

noncomputable section

/-- **Dirichlet convolution** at the granularity the sieve uses:
`(α ⊛ β)(d) = Σ_{m | d} α(m)·β(d/m)`. For `d = 0` the divisor set is empty and
the convolution is `0` — arithmetic functions here are understood as supported
on positive integers, matching every source. -/
def dirichletConv (α β : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ m ∈ d.divisors, α m * β (d / m)

/-- **Well-factorable of level `D`** — the primitive definition, faithful to
[FI2010] Definition 12.1 with real-parameter levels so that the quantifier
structure of the source is preserved exactly: for *every* decomposition of the
level into real factors `M·N = D` with `M, N ≥ 1`, there exist 1-bounded real
coefficient functions supported below the respective factors whose convolution
is `λ`.

Two consequences of the quantifier structure worth stating plainly:
- the witness factors may depend on the decomposition (no cross-decomposition
  uniformity anywhere in the literature, so none here);
- taking `M = D, N = 1` pins the pointwise structure completely
  (`wellFactorable_degenerate_collapse`): the collapse `λ(d) = α(d)·β(1)` at
  the degenerate split is what makes the pointwise bound automatic. The
  analytic force of the definition is the *simultaneous* factorizability at
  every non-degenerate split point, which is what the type-I/type-II
  machinery consumes. -/
def WellFactorable (lam : ℕ → ℝ) (D : ℝ) : Prop :=
  ∀ M N : ℝ, 1 ≤ M → 1 ≤ N → M * N = D →
    ∃ α β : ℕ → ℝ,
      (∀ m : ℕ, |α m| ≤ 1) ∧
      (∀ n : ℕ, |β n| ≤ 1) ∧
      (∀ m : ℕ, M < (m : ℝ) → α m = 0) ∧
      (∀ n : ℕ, N < (n : ℝ) → β n = 0) ∧
      ∀ d : ℕ, lam d = dirichletConv α β d

/-- **The [MS2017] strengthening**: well-factorable *and* pointwise 1-bounded on
`[1, R]`. The MS inline definition is exactly this conjunction — but the
conjunction is redundant: the pointwise bound follows from the primitive
definition by the degenerate-split pinning (`wellFactorable_pointwise_le_one`),
and the two predicates are machine-checked equivalent at every level `R ≥ 1`
(`msWellFactorable_iff_wellFactorable`). Kept as a marked predicate because the
obligations quote MS2017 verbatim; the redundancy is documented, never hidden. -/
def MSWellFactorable (lam : ℕ → ℝ) (R : ℝ) : Prop :=
  WellFactorable lam R ∧ ∀ d : ℕ, (d : ℝ) ≤ R → |lam d| ≤ 1

/-- The trivial direction: the MS strengthening implies the FI primitive.
The converse also holds — the pointwise bound is automatic by the
degenerate-split pinning — and the full equivalence is machine-checked as
`msWellFactorable_iff_wellFactorable`. -/
theorem MSWellFactorable.wellFactorable {lam : ℕ → ℝ} {R : ℝ}
    (h : MSWellFactorable lam R) : WellFactorable lam R :=
  h.1

/-- **The trivial coefficient system**: the unit mass at `1` is well-factorable
of every level `D ≥ 1` — the factors are the unit masses themselves. This is
the `λ` for which the weighted remainder sum is the single remainder `r(A, 1)`,
and it is the base case of every coefficient-system construction in the
literature. Unconditional finite algebra. -/
theorem wellFactorable_one (D : ℝ) (_hD : 1 ≤ D) :
    WellFactorable (fun d => if d = 1 then (1 : ℝ) else 0) D := by
  intro M N hM hN hMN
  refine ⟨fun m => if m = 1 then (1 : ℝ) else 0,
          fun n => if n = 1 then (1 : ℝ) else 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    by_cases h : m = 1 <;> simp [h]
  · intro n
    by_cases h : n = 1 <;> simp [h]
  · intro m hm
    by_cases hm1 : m = 1
    · subst hm1
      exfalso
      rw [Nat.cast_one] at hm
      linarith
    · simp [hm1]
  · intro n hn
    by_cases hn1 : n = 1
    · subst hn1
      exfalso
      rw [Nat.cast_one] at hn
      linarith
    · simp [hn1]
  · intro d
    unfold dirichletConv
    by_cases hd1 : d = 1
    · subst hd1
      simp
    · have : ∑ m ∈ d.divisors, (if m = 1 then (1 : ℝ) else 0) *
          (if d / m = 1 then (1 : ℝ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro m hm
        by_cases h1 : m = 1
        · subst h1
          simp only [ite_true]
          rw [Nat.div_one]
          simp [hd1]
        · simp [h1]
      rw [this]
      simp [hd1]

/-- **The degenerate-split collapse** — the machine-checked heart of the
Brief-48a resolution. Instantiating the well-factorability quantifier at the
degenerate decomposition `M = D`, `N = 1` (admissible because the definition
quantifies over *all* `M, N ≥ 1`, exactly as the literature does — see
`docs/sg_chen_bridge.md` §8) pins the coefficient system: `β` vanishes at
every `n ≥ 2`, so the convolution collapses to the single divisor term
`m = d`, giving `lam d = α d * β 1` for every `d ≥ 1`. Finite algebra — the
content is that the degenerate split, far from showing nothing, shows
everything about the pointwise size of `lam`. -/
theorem wellFactorable_degenerate_collapse {lam : ℕ → ℝ} {D : ℝ}
    (h : WellFactorable lam D) (hD : 1 ≤ D) :
    ∃ α : ℕ → ℝ, ∃ c : ℝ,
      (∀ m : ℕ, |α m| ≤ 1) ∧ (∀ m : ℕ, D < (m : ℝ) → α m = 0) ∧ |c| ≤ 1 ∧
        ∀ d : ℕ, 1 ≤ d → lam d = α d * c := by
  obtain ⟨α, β, hα1, hβ1, hαsupp, hβsupp, hconv⟩ := h D 1 hD le_rfl (mul_one D)
  refine ⟨α, β 1, hα1, hαsupp, hβ1 1, ?_⟩
  intro d hd1
  have hdpos : 0 < d := hd1
  rw [hconv d]
  unfold dirichletConv
  have hdmem : d ∈ d.divisors := Nat.mem_divisors.mpr ⟨Nat.dvd_refl d, hdpos.ne'⟩
  have hvanish : ∀ m ∈ d.divisors, m ≠ d → α m * β (d / m) = 0 := by
    intro m hm hmd
    rw [Nat.mem_divisors] at hm
    obtain ⟨hmdiv, _hdne⟩ := hm
    have hdvdm1 : d / m ≠ 1 := by
      intro hcontra
      have hc := Nat.div_mul_cancel hmdiv
      rw [hcontra, one_mul] at hc
      exact hmd hc
    have hge1 : 1 ≤ d / m := by
      by_contra hlt
      have hz : d / m = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hlt)
      have hc := Nat.div_mul_cancel hmdiv
      rw [hz, zero_mul] at hc
      exact absurd hc.symm hdpos.ne'
    have hge2 : 2 ≤ d / m := by omega
    have hlt1 : (1 : ℝ) < ((d / m : ℕ) : ℝ) := by
      exact_mod_cast (show 1 < d / m by omega)
    have hβ0 := hβsupp (d / m) hlt1
    rw [hβ0, mul_zero]
  rw [Finset.sum_eq_single d hvanish (fun hnmem => absurd hdmem hnmem),
    Nat.div_self hdpos]

/-- **The pointwise bound is automatic** — the resolution theorem of Brief
48a: any well-factorable coefficient system of level `D ≥ 1` is pointwise
1-bounded everywhere, with no separate hypothesis. At `d = 0` the empty
divisor sum forces `lam 0 = 0`; at `d ≥ 1` the degenerate-split collapse
writes `lam d` as a product of two 1-bounded quantities. This machine-checks
the review finding: under the primitive definition as formalized — faithful
to the literature as written (`docs/sg_chen_bridge.md` §8) — the MS-pointwise
condition is redundant. -/
theorem wellFactorable_pointwise_le_one {lam : ℕ → ℝ} {D : ℝ}
    (h : WellFactorable lam D) (hD : 1 ≤ D) (d : ℕ) : |lam d| ≤ 1 := by
  rcases Nat.eq_zero_or_pos d with hd0 | hdpos
  · subst hd0
    obtain ⟨α, β, _hα1, _hβ1, _hαsupp, _hβsupp, hconv⟩ := h D 1 hD le_rfl (mul_one D)
    rw [hconv 0, dirichletConv, Nat.divisors_zero, Finset.sum_empty]
    simp
  · obtain ⟨α, c, hα1, _hαsupp, hc1, hcollapse⟩ := wellFactorable_degenerate_collapse h hD
    rw [hcollapse d hdpos]
    calc |α d * c| = |α d| * |c| := abs_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (hα1 d) hc1 (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1

/-- **The support bound is automatic**, likewise: a well-factorable `lam` of
level `D ≥ 1` vanishes at every `d > D`. The degenerate collapse writes
`lam d = α d * c` and the factor support `α` is already cut off at `M = D`. -/
theorem wellFactorable_support {lam : ℕ → ℝ} {D : ℝ}
    (h : WellFactorable lam D) (hD : 1 ≤ D) {d : ℕ} (hd1 : 1 ≤ d) (hdD : D < (d : ℝ)) :
    lam d = 0 := by
  obtain ⟨α, c, _hα1, hαsupp, _hc1, hcollapse⟩ := wellFactorable_degenerate_collapse h hD
  rw [hcollapse d hd1, hαsupp d hdD, zero_mul]

/-- **The machine-checked equivalence** — the exact relationship between the
primitive and strengthened predicates under the definitions as formalized:
they coincide at every level `R ≥ 1`. The reverse direction is
`wellFactorable_pointwise_le_one` restricted to `[1, R]`; the forward
direction is the trivial projection. `MSWellFactorable` is kept as a marked
predicate — the obligations quote MS2017 verbatim, so fidelity to the source
text requires retaining it — but the strengthening is redundant, and this
equivalence is the machine-checked proof of that redundancy. The erroneous
claim formerly in this file's comments (that the converse is false because
convolutions of 1-bounded factors can exceed 1 at highly composite `d`) was
mathematically incorrect as reasoning about these definitions: the degenerate
split pins the factors, so the large-convolution scenario is never realized
by a well-factorable system — which is exactly the point of the concept. -/
theorem msWellFactorable_iff_wellFactorable {lam : ℕ → ℝ} {R : ℝ} (hR : 1 ≤ R) :
    MSWellFactorable lam R ↔ WellFactorable lam R := by
  constructor
  · exact fun h => h.1
  · intro h
    exact ⟨h, fun d _hd => wellFactorable_pointwise_le_one h hR d⟩

end

/-- The convolution rewritten over the antidiagonal of factorisation pairs —
the form in which the rearrangement flattens. Finite algebra. -/
theorem dirichletConv_eq_antidiagonal (α β : ℕ → ℝ) (d : ℕ) :
    dirichletConv α β d = ∑ pair ∈ d.divisorsAntidiagonal, α pair.1 * β pair.2 := by
  unfold dirichletConv
  exact (Nat.sum_divisorsAntidiagonal (f := fun m n => α m * β n) (n := d)).symm

/-- **The weighted-remainder factorisation** — the algebraic heart of the
interface, and the exact point where the sieve remainder becomes consumable by
bilinear estimates: a remainder sum weighted by a convolution factorises into
the rectangular double sum over the factor supports. This is a **finite
identity** — no distribution estimate is assumed anywhere in its proof; the
analytic content it will eventually interface with enters only when the
rectangular sum is *bounded*, never when it is rearranged.

The set `S` is the modulus set of the sieve remainder (in applications, the
squarefree divisors of `P(z)` below the level); the hypothesis `hS` is its
positivity. The supports are integer intervals `[0, M]`, `[0, N]` — the
conversion from the real-parameter support conditions of `WellFactorable` is
the trivial floor conversion at the use site. -/
theorem weighted_remainder_factorisation
    (S : Finset ℕ) (hS : ∀ d ∈ S, d ≠ 0)
    (α β r : ℕ → ℝ) (M N : ℕ)
    (hα : ∀ m : ℕ, M < m → α m = 0) (hβ : ∀ n : ℕ, N < n → β n = 0) :
    ∑ d ∈ S, r d * dirichletConv α β d =
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        (if m * n ∈ S then α m * β n * r (m * n) else 0) := by
  classical
  -- the pair-level weight
  set F : ℕ × ℕ → ℝ := fun pair => α pair.1 * β pair.2 * r (pair.1 * pair.2) with hF
  -- step 1: the rectangular double sum is the pair sum over the filtered rectangle
  have hstep1 : ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        (if m * n ∈ S then α m * β n * r (m * n) else 0) =
      ∑ pair ∈ (Finset.range (M + 1) ×ˢ Finset.range (N + 1)).filter (fun pair => pair.1 * pair.2 ∈ S), F pair := by
    rw [Finset.sum_filter, Finset.sum_product]
  -- step 2: the fiber sum at fixed `d` is `r d * conv`
  have hfiber : ∀ d ∈ S,
      r d * dirichletConv α β d =
        ∑ pair ∈ ((Finset.range (M + 1) ×ˢ Finset.range (N + 1)).filter (fun pair => pair.1 * pair.2 ∈ S)).filter
          (fun pair => pair.1 * pair.2 = d), F pair := by
    intro d hd
    have hd0 : d ≠ 0 := hS d hd
    -- the fiber is a subset of the antidiagonal, and the missing terms vanish
    have hsub : ((Finset.range (M + 1) ×ˢ Finset.range (N + 1)).filter (fun pair => pair.1 * pair.2 ∈ S)).filter
        (fun pair => pair.1 * pair.2 = d) ⊆ d.divisorsAntidiagonal := by
      intro pair hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨hp.2, hd0⟩
    have hvinish : ∀ pair ∈ d.divisorsAntidiagonal,
        pair ∉ ((Finset.range (M + 1) ×ˢ Finset.range (N + 1)).filter (fun pair => pair.1 * pair.2 ∈ S)).filter
          (fun pair => pair.1 * pair.2 = d) → F pair = 0 := by
      intro pair hpDA hpnot
      rw [Nat.mem_divisorsAntidiagonal] at hpDA
      obtain ⟨hmn, -⟩ := hpDA
      have hmnS : pair.1 * pair.2 ∈ S := hmn ▸ hd
      by_cases hmM : pair.1 < M + 1
      · by_cases hnN : pair.2 < N + 1
        · -- both in range, so the pair is in the fiber — contradiction
          exfalso
          apply hpnot
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨⟨hmM, hnN⟩, hmnS⟩, hmn⟩
        · have hNlt : N < pair.2 := by omega
          have hβ0 : β pair.2 = 0 := hβ pair.2 hNlt
          simp only [hF, hβ0]
          ring
      · have hMlt : M < pair.1 := by omega
        have hα0 : α pair.1 = 0 := hα pair.1 hMlt
        simp only [hF, hα0]
        ring
    rw [Finset.sum_subset hsub hvinish]
    -- on the antidiagonal, mn = d, so r factors out
    have hcongr : ∑ pair ∈ d.divisorsAntidiagonal, F pair =
        r d * ∑ pair ∈ d.divisorsAntidiagonal, α pair.1 * β pair.2 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro pair hp
      rw [Nat.mem_divisorsAntidiagonal] at hp
      obtain ⟨hmn, -⟩ := hp
      simp only [hF]
      rw [hmn]
      ring
    rw [hcongr, ← dirichletConv_eq_antidiagonal]
  -- step 3: assemble through the fiberwise partition
  have hmaps : ∀ pair ∈ (Finset.range (M + 1) ×ˢ Finset.range (N + 1)).filter (fun pair => pair.1 * pair.2 ∈ S),
      (fun pair : ℕ × ℕ => pair.1 * pair.2) pair ∈ S := by
    intro pair hp
    simp only [Finset.mem_filter] at hp
    exact hp.2
  have hfib := Finset.sum_fiberwise_of_maps_to (s := (Finset.range (M + 1) ×ˢ Finset.range (N + 1)).filter
      (fun pair => pair.1 * pair.2 ∈ S)) (t := S)
      (g := fun pair : ℕ × ℕ => pair.1 * pair.2) hmaps F
  -- hfib : Σ j ∈ S, Σ i ∈ filtered with product = j, F i = Σ i ∈ filtered, F i
  rw [hstep1, ← hfib]
  apply Finset.sum_congr rfl
  intro d hd
  exact hfiber d hd

/-- **The triangle-inequality assembly**: the factored weighted remainder sum is
bounded by the rectangular bilinear sum of absolute remainders. This is the
exact shape the type-I/type-II machinery consumes: the inner sum over `n` at
fixed `m` is a distribution-in-APs quantity along the sequence indexed by `m`,
and the outer sum is the second bilinear variable. Finite algebra — the only
inputs are the rearrangement and the triangle inequality. -/
theorem abs_weighted_remainder_le_bilinear
    (S : Finset ℕ) (hS : ∀ d ∈ S, d ≠ 0)
    (α β r : ℕ → ℝ) (M N : ℕ)
    (hα : ∀ m : ℕ, M < m → α m = 0) (hβ : ∀ n : ℕ, N < n → β n = 0)
    (hαb : ∀ m : ℕ, |α m| ≤ 1) (hβb : ∀ n : ℕ, |β n| ≤ 1) :
    |∑ d ∈ S, r d * dirichletConv α β d| ≤
      ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
        (if m * n ∈ S then |r (m * n)| else 0) := by
  rw [weighted_remainder_factorisation S hS α β r M N hα hβ]
  calc |∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
          (if m * n ∈ S then α m * β n * r (m * n) else 0)|
      ≤ ∑ m ∈ Finset.range (M + 1), |∑ n ∈ Finset.range (N + 1),
          (if m * n ∈ S then α m * β n * r (m * n) else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
          |(if m * n ∈ S then α m * β n * r (m * n) else 0)| := by
        apply Finset.sum_le_sum
        intro m _
        exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
          (if m * n ∈ S then |r (m * n)| else 0) := by
        apply Finset.sum_le_sum
        intro m _
        apply Finset.sum_le_sum
        intro n _
        by_cases hmn : m * n ∈ S
        · rw [ite_eq_left hmn, ite_eq_left hmn]
          rw [abs_mul, abs_mul]
          have h1 : |α m| * |β n| ≤ 1 * 1 :=
            mul_le_mul (hαb m) (hβb n) (abs_nonneg _) (by norm_num)
          calc |α m| * |β n| * |r (m * n)|
              ≤ 1 * 1 * |r (m * n)| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ = |r (m * n)| := by ring
        · rw [ite_eq_right hmn, ite_eq_right hmn]
          simp

/-- **The weighted remainder sum of the sieve literature**, as it appears in
the Chen application: coefficients `λ` applied to remainders `r` over the
divisors of the sieve product below the level — the shape of the Iwaniec error
term `Σ_{d|P(z), d<D} λ(d)·r(A, d)` written for finite sequences. The weight
`μ²` restriction to squarefree moduli of the literature is carried here by the
membership in the divisor finset of the sieve product, which is squarefree by
construction; no separate Möbius factor is needed. -/
noncomputable def weightedRemainder (r : ℕ → ℝ) (lam : ℕ → ℝ) (z D : ℕ) : ℝ :=
  ∑ d ∈ (sieveProduct z).divisors.filter (fun d => d ≤ D), lam d * r d

/-- The weighted remainder factorises through any well-factorable coefficient
system: the interface theorem connecting the definitions to the rearrangement.
Given the factorisation witnesses at a decomposition, the weighted remainder
over the divisor shape is a rectangular bilinear sum — the consumable form.
Finite algebra. -/
theorem weightedRemainder_factorised
    (r lam : ℕ → ℝ) (z D : ℕ) (α β : ℕ → ℝ)
    (hconv : ∀ d : ℕ, lam d = dirichletConv α β d) :
    weightedRemainder r lam z D =
      ∑ d ∈ (sieveProduct z).divisors.filter (fun d => d ≤ D),
        dirichletConv α β d * r d := by
  unfold weightedRemainder
  apply Finset.sum_congr rfl
  intro d _
  rw [hconv d]

/-- **The bilinear remainder sum** at decomposition `(M, N)` — the exact
quantity the type-I/type-II distribution estimates must control: remainders
along products `m * n` weighted by 1-bounded coefficients supported on the
factor ranges. In the literature this is the shape obtained after substituting
the well-factorable factorisation into the sieve error term; here it is a
definition, and its smallness is the analytic obligation — never proved in
this project, per the brief's hard constraint. -/
noncomputable def bilinearRemainderSum (r : ℕ → ℝ) (z D : ℕ) (α β : ℕ → ℝ)
    (M N : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (M + 1), ∑ n ∈ Finset.range (N + 1),
    (if m * n ∈ (sieveProduct z).divisors.filter (fun d => d ≤ D)
      then α m * β n * r (m * n) else 0)

/-- **The distribution-control interface** — the proposition schema the L4
analytic obligations must instantiate. Its quantifier structure is exactly
MS2017 Hypothesis 6.3(1) and Iwaniec 1980's bilinear remainder form: for
*every* decomposition of the level and *every* pair of 1-bounded supported
coefficient systems, the bilinear remainder sum is small. Nothing here is
proved or assumed; the definition exists so that the obligations of WS3 are
stated against a machine-checked shape rather than prose, and so that the
implication chain of WS4 can compose with it. The bound is a parameter: the
literature instantiates it at scales of order `x / (log x)^A`, but the
interface is scale-agnostic. -/
def BilinearRemainderControlled (r : ℕ → ℝ) (z D : ℕ) (bound : ℝ) : Prop :=
  ∀ M N : ℕ, M * N = D → ∀ α β : ℕ → ℝ,
    (∀ m : ℕ, M < m → α m = 0) → (∀ n : ℕ, N < n → β n = 0) →
    (∀ m : ℕ, |α m| ≤ 1) → (∀ n : ℕ, |β n| ≤ 1) →
      |bilinearRemainderSum r z D α β M N| ≤ bound

/-- **The connection theorem**: when the coefficient system is a single
convolution across the whole level — the strongest case of well-factorability —
distribution control at the corresponding decomposition controls the weighted
remainder. This is a proved implication: the interface in action, and the
template for the decomposition-wise assembly the sieve output layer requires
(the general well-factorable case, where the factorisation varies with the
decomposition, is the business of the WS3 decomposition algebra — the dyadic
dissection of the divisor sum is not in this file). Finite algebra plus the
rearrangement; no analytic input. -/
theorem weightedRemainder_le_of_bilinear_control
    (r lam : ℕ → ℝ) (z D : ℕ) (α β : ℕ → ℝ) (M N : ℕ) (bound : ℝ)
    (hconv : ∀ d : ℕ, lam d = dirichletConv α β d)
    (hα : ∀ m : ℕ, M < m → α m = 0) (hβ : ∀ n : ℕ, N < n → β n = 0)
    (hpos : ∀ d ∈ (sieveProduct z).divisors.filter (fun d => d ≤ D), d ≠ 0)
    (hctrl : |bilinearRemainderSum r z D α β M N| ≤ bound) :
    |weightedRemainder r lam z D| ≤ bound := by
  rw [weightedRemainder_factorised r lam z D α β hconv]
  -- the factorised weighted remainder *is* the bilinear remainder sum, by the
  -- rearrangement; no triangle-inequality expansion is involved, which is the
  -- entire point of the bilinear method — cancellation in `r` is preserved.
  have hrearr := weighted_remainder_factorisation
    ((sieveProduct z).divisors.filter (fun d => d ≤ D)) hpos α β r M N hα hβ
  have hcomm : ∀ d ∈ (sieveProduct z).divisors.filter (fun d => d ≤ D),
      dirichletConv α β d * r d = r d * dirichletConv α β d := by
    intro d _
    ring
  rw [Finset.sum_congr rfl hcomm, hrearr]
  exact hctrl

end PsiQ2
