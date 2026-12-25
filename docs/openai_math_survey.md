# Brief 106: a read-only survey of OpenAI's `openai/math` Lean release

A brief working document (point-in-time data, accurate as of Brief 106; `docs/INDEX.md`). It
records what the Lean source of one public repository states, at one commit, matched against
this project's open inputs. Nothing from that repository was imported, copied, built or run;
no `.lean` file of this project changed.

## Conclusion

- **Coverage.** All ten topics had at least one declaration in the release; Group A (the Job 2
  inputs) had hits in all five topics, but **every Group A hit is weaker than, or different
  from, what Job 2 needs**. There is a classical Kloosterman sum with twisted multiplicativity
  and the elementary bound `|S(h, k; N)| ≤ τ(N)²·N^{3/4}·(N, h, k)^{1/4}` (exponent `3/4`, not
  Weil's `1/2`); there are Hasse's bound `a_p² ≤ 4p` for elliptic curves over prime fields,
  weight-2 newforms with a Petersson pairing, a Euclidean-coordinate hyperbolic Laplacian and a
  cubic Eisenstein series on hyperbolic 3-space, and a `K`-Bessel function. There is **no** Weil
  bound for Kloosterman sums, no Riemann hypothesis for general curves, no Petersson or
  Kuznetsov trace formula, no Poincaré series, no Maass forms, no Selberg eigenvalue bound and
  no Deshouillers–Iwaniec bound (search terms in §1).
- **Candidates for open inputs.** One: `Ostmann.publishedAdditiveLargeSieve`, the additive large
  sieve with the constant `M + Q²`, which, re-indexed, **implies our open
  `largeSieve_obligation`** (§2, §3). No other open input or Job 2 node has a candidate that
  implies it; `wellFactorableLevel_obligation` (`H`) has nothing close.
- **Most promising pair:** that one, because the match is exact after re-indexing, the
  dependency closure is small (21 files, 1,349 lines, only Mathlib imports, all present in our
  pinned mathlib) and the licence is Apache-2.0. Its value to the project is small: no consumer
  of ours needs the constant `N + Q²` (STATUS: every consumer uses the proved `πN + Q²` form).
- **Effect on the Job 2 costing (notes §59.5): no change to the total** (roughly 35–80 briefs).
  At most the elementary part of node 3 (the Kloosterman sum, its twisted multiplicativity and
  prime-power reductions) has a counterpart; the Weil bound at primes, the spectral input
  (node 4) and Deligne (node 5) have none.
- **Honesty.** OpenAI's release states results that the community has not reviewed; a passing
  Lean build is a statement about the artifact, not about the mathematics. Nothing here
  discharges any obligation of this project, and the decision on any use is Alby's (§3).

## 0. The source (WS0)

| item | value |
|---|---|
| repository | `github.com/openai/math`, found by `gh search repos math --owner openai`; owner confirmed from the GitHub API: organisation `openai`, display name "OpenAI", `is_verified: true`, not a fork |
| commit read | `25d68c071b4859f800ddbe07a3d51f37830104d2` (committed 2026-12-19T17:19:35−08:00), default branch `main` |
| clone | shallow (`--depth 1`), blobless and sparse (`lean/` and top-level files only) into the gitignored `tmp/openai-math/`; `git status` of this repository shows nothing from it. The first full shallow clone broke off (early EOF); the blobless clone succeeded, and the `lean/` blobs were fetched in batches with `git backfill`. There is no `~/.ccr/` on this machine, so no proxy step applied |
| licence | Apache License 2.0: `LICENSE` at the root and `lean/LICENSE` (byte-identical); the release's `formalization.yaml` (in its `lean` folder) also states `license: "Apache-2.0"`. Some files carry their own Apache-2.0 header naming other authors (for example `OAI/NumberTheory/BSD/WeakBSD.lean`, "The Formal Conjectures Authors", marked as modified) |
| Lean toolchain | `leanprover/lean4:v4.34.1` (`lean/lean-toolchain`); ours is `v4.36.0` |
| mathlib pin | `d13f23b723b8a846827a245b89c10fc7d3f11612` (upstream `leanprover-community/mathlib4` URL in `lean/lake-manifest.json`, not a fork URL). Ours is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. In our local mathlib checkout (not shallow) their commit is present, dated 2026-09-24, ours 2026-11-16; theirs is **not an ancestor** of ours and is on no local branch. Gap recorded, not closed |
| other packages | the manifest lists 60 packages, among them `PrimeNumberTheoremAnd`, `StrongPNT`, `AINTLIB`, `ClassFieldTheory`, `carleson`, `elliptic-curves`, `heights`. They are fetched by Lake and are **not in the clone; they were not searched** |
| file count | 250,033 files in the tree at this commit, 235,902 of them `.lean`; 235,179 under the release's `lean` folder, subfolder `OAI` (the brief's figure of about 23,600 is a tenfold undercount at this commit) |
| what the repository says it is | its README describes a collection of manuscripts and Lean artifacts produced by an unreleased OpenAI model across many fields; its `history.md` entry of 19 December 2026 lists the four manuscripts on the Birch and Swinnerton-Dyer rank conjecture and related statements. These are OpenAI's claims; this survey takes no view on them |

**Method.** A scanner of our own (kept in the session scratchpad, run with `python -I`, reading
the clone as data only) listed every declaration line (`theorem`, `lemma`, `def`, `abbrev`,
`structure`, `class`, `instance`, `inductive`, `opaque`) whose name or file path matched each
topic's patterns; targeted text searches (`rg`) covered docstrings and phrases. Statements were
then read in the source. Proofs were read only where a statement's meaning depended on a
definition. No script, build target or tool from the clone was run, and no instruction found in
its files was followed. The release's Lean files contain no proof placeholders (the
placeholder keyword occurs only in prose comments, in 5 files) and no added axioms (the
declaration keyword occurs only at the start of prose lines, in 7 files).

**Status and Axioms columns.** *Status* `proved` means only: a `theorem` whose proof is present
in the source, in a tree with no placeholders. We did not build it. *Axioms* is filled from the
release's own comparator configurations (`lean/ComparatorChallenges/*.json`, each listing
`permitted_axioms` for named headline theorems) where we traced by name, through the source,
that the headline uses the declaration; otherwise "not determinable from source". A comparator
configuration says what would be checked, not that a check passed; we ran nothing.

## 1. The inventory (WS1)

**Hits per topic.** "Scanner" counts declaration lines matching the topic's patterns by name or
path (path matches inflate some counts, e.g. whole directories `SiegelZeros/`, `ZeroDensity/`,
`RiemannHypothesis/`); "rows" are the declarations recorded below. The inventory stays under the
brief's 60-row guard, so nothing was truncated beyond choosing the rows that bear on the topic.

| topic | scanner | rows | empty sub-topics (search terms tried) |
|---|---|---|---|
| A1 Kloosterman sums | 154 | 7 | **Weil bound**: `weil_bound`, `weilBound`, `WeilBound`, "Weil's bound", "Weil bound" (the one name hit, `RankCircuits/Harp/Book.lean` `weil_bound`, concerns Weil heights) |
| A2 RH for curves over finite fields | 110 (`Hasse`), 6040 (`riemann_hypothesis`, nearly all path matches) | 3 | **general curves, Stepanov, character sums from RH**: `Stepanov`, `stepanov`, `HasseWeil`, `hasse_weil`, `RiemannHypothesisCurve`, "Riemann hypothesis for curves" |
| A3 modular forms machinery | 2550 | 4 | **Hecke operators on `Γ₀(N)` forms, Petersson trace formula, Poincaré series, Rankin–Selberg, Deligne/Ramanujan–Petersson coefficient bounds**: `heckeOperator`, `hecke_op` (hits are Hecke actions in the Hodge-conjecture files), `poincare_series`, `PoincareSeries`, "Petersson formula", "Poincaré series", `RankinSelberg`; `rankin` hits are `RankInduction`-type names; `Deligne` hits are Hodge-theoretic; coefficient bounds searched as `‖… .a n‖ ≤` (only polynomial bounds found) |
| A4 spectral theory | 350 | 2 | **Maass forms, Kuznetsov, Selberg eigenvalue bounds, Deshouillers–Iwaniec, spectral decomposition of `L²(Γ₀(q)\ℍ)`**: `maass` (one false hit), `kuznetsov`, "Kuznetsov", `selberg_eigen`, `selbergTrace`, `deshouillers`; `spectral_decomposition` hits are finite-dimensional |
| A5 Bessel functions, transforms | 1064 (`bessel`), 36 (`besselK`) | 3 | **Kuznetsov transforms, `Y`-Bessel**: `kuznetsov`, `besselY`, "Bessel function of the second" |
| B6 Siegel–Walfisz, zero-free regions, Siegel | 4686 | 6 | none |
| B7 PNT in progressions, BV, Brun–Titchmarsh | 6 | 2 | **level of distribution beyond `½`**: `level_of_distribution`, `LevelOfDistribution` |
| B8 large sieve | 46 | 2 | none |
| B9 sieve weights | 176 | 2 | **Selberg sieve, Rosser weights, well-factorable or switched weights**: `selberg_sieve`, `rosser` (two false hits), `well_factor` (false hits), `beta_sieve`, "linear sieve" (no theorem: only the functions `f`, `F` are defined) |
| B10 explicit formulas, zero density | 1707 | 2 | none |

Every Lean block below is quoted from the release at commit `25d68c0`, statement only, for
identification; none of it is code of this repository. Paths are under `tmp/openai-math/lean/`.

### A1. Kloosterman sums

**A1.1** `OAI/NumberTheory/Jacobsthal/Estimates/PairCollisionCount.lean:23`, `OAI.Erdos970.ErdosKloosterman.sum` (def)
```lean
noncomputable def sum {R : Type*} [CommRing R] [Fintype R]
    (ψ : AddChar R ℂ) (a b : R) : ℂ :=
  ∑ u : Rˣ, ψ (a * (u : R) + b * (↑u⁻¹ : R))
```
- *In plain words:* the Kloosterman sum over a finite commutative ring for an additive character `ψ`.
- *Premises:* none. *Axioms:* not determinable from source. *Status:* definition.

**A1.2** same file `:27`, `OAI.Erdos970.ErdosKloosterman.standardSum` (def)
```lean
noncomputable def standardSum (N : ℕ) [NeZero N] (h k : ℤ) : ℂ :=
  sum ZMod.stdAddChar (h : ZMod N) (k : ZMod N)
```
- *In plain words:* the classical `S(h, k; N) = Σ_{u ∈ (ℤ/N)ˣ} e((h u + k ū)/N)` (`standardSum_exp`, `:53`, states this form).
- *Premises:* `NeZero N`. *Axioms:* not determinable. *Status:* definition.

**A1.3** `OAI/NumberTheory/Jacobsthal/Sieve/KloostermanCRT.lean:23`, `OAI.Erdos970.ErdosKloosterman.standardSum_crt`
```lean
theorem standardSum_crt (m n : ℕ) [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (h k : ℤ) :
    standardSum (m*n) h k =
      standardSum m (Nat.gcdB m n * h) (Nat.gcdB m n * k) *
        standardSum n (Nat.gcdA m n * h) (Nat.gcdA m n * k)
```
- *In plain words:* twisted multiplicativity for coprime moduli, with Bézout coefficients.
- *Premises:* `m`, `n` coprime and nonzero. *Axioms:* not determinable. *Status:* proved.

**A1.4** `OAI/NumberTheory/Jacobsthal/Primes/KloostermanPrimeBound.lean:49`, `OAI.Erdos970.ErdosKloosterman.fourth_norm_le`
```lean
theorem fourth_norm_le (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (a b : F) (hab : a ≠ 0 ∨ b ≠ 0) :
    ‖sum ψ a b‖^4 ≤ 3 * (Fintype.card F : ℝ)^3
```
- *In plain words:* over a finite field with `q` elements, `|K(a, b)|⁴ ≤ 3q³` (the elementary fourth-moment bound, from a count of solutions; no Riemann hypothesis for curves).
- *Premises:* `F` a finite field (section variables `[Field F] [Fintype F]`), `ψ` primitive, `(a, b) ≠ (0, 0)`. *Axioms:* not determinable. *Status:* proved.

**A1.5** `OAI/NumberTheory/Jacobsthal/Sieve/KloostermanPrimeExponent.lean:26`, `OAI.Erdos970.ErdosKloosterman.standardSum_prime_bound`
```lean
theorem standardSum_prime_bound (p : ℕ) [Fact p.Prime] (h k : ℤ)
    (hk : (h : ZMod p) ≠ 0 ∨ (k : ZMod p) ≠ 0) :
    ‖standardSum p h k‖ ≤ 2 * (p : ℝ)^((3 : ℝ)/4)
```
- *In plain words:* `|S(h, k; p)| ≤ 2p^{3/4}` unless `p | h` and `p | k`. Weil's bound is `2p^{1/2}`.
- *Premises:* `p` prime. *Axioms:* not determinable. *Status:* proved.

**A1.6** `OAI/NumberTheory/Jacobsthal/Estimates/ScalarErrorBudget.lean:233`, `OAI.Erdos970.ErdosKloosterman.standardSum_bound`
```lean
theorem standardSum_bound (N : ℕ) [NeZero N] (h k : ℤ) :
    ‖standardSum N h k‖ ≤
      (N.divisors.card : ℝ)^2 * (N : ℝ)^((3 : ℝ)/4) *
        ((Nat.gcd N (Int.gcd h k) : ℕ) : ℝ)^((1 : ℝ)/4)
```
- *In plain words:* for every modulus, `|S(h, k; N)| ≤ τ(N)²·N^{3/4}·(N, h, k)^{1/4}` (assembled from prime powers by `boundAt_all_of_prime_powers`, `:142`). A variant `standardSum_bound_half_gcd` (`:239`) has `(N, h, k)^{1/2}`.
- *Premises:* `N ≠ 0`. *Axioms:* not determinable (whether it lies in the closure of the comparator theorem `OAI.Erdos970.Erdos970Final.erdos_970_quadratic` was not traced). *Status:* proved.

**A1.7** `OAI/NumberTheory/CubicMoment/Theta/CubicThetaKloostermanWeight.lean:63`, `OAI.CubicFirstMoment.cubicThetaKloostermanSum` (def)
```lean
def cubicThetaKloostermanSum (h k c : Eisenstein) (hc : (3:Eisenstein)∣c) : ℂ :=
  ∑' x : Residues (3*c),cubicThetaKloostermanWeight h k c hc (residueRepresentative (3*c) x)
```
- *In plain words:* a cubic-theta "Kloosterman sum" over the Eisenstein integers (moduli divisible by 3); the 50 files of `CubicMoment/Theta/` concern this object, not the classical `S(m, n; c)`.
- *Premises:* `3 | c`. *Axioms:* not determinable. *Status:* definition.

### A2. The Riemann hypothesis for curves over finite fields

**A2.1** `OAI/NumberTheory/RankCircuits/EC/Hasse.lean:66`, `OAI.NumberTheory.RankCircuits.EC.Model.Good.hasse`
```lean
theorem hasse : E.tr p ^ 2 ≤ 4 * p.val
```
- *In plain words:* Hasse's bound `a_p² ≤ 4p` for an elliptic-curve model `E` (`y² = x³ + a x + b` over `ℤ` with a complex-analytic parametrisation, `RankCircuits/EC/Atlas.lean:28`) at a prime of good reduction, where `E.tr p = p + 1 − #E(𝔽_p)` (`tr_count`, `RankCircuits/EC/Fiber.lean:44`).
- *Premises:* section variables `{E : Model} {p : Nat.Primes} (h : E.Good p)` (good-reduction data; its definition was not read in detail). *Axioms:* not determinable. *Status:* proved.

**A2.2** `OAI/NumberTheory/Transcendence/Modularity/EC/Hasse.lean:63`, `OAI.NumberTheory.Transcendence.Modularity.EC.Hom.tr_bound`
```lean
lemma tr_bound (f : E.End) : f.tr^2 ≤ 4 * f.degree
```
- *In plain words:* for an endomorphism of an elliptic curve over an algebraically closed field, `tr(f)² ≤ 4 deg(f)`; applied to Frobenius this is Hasse's bound.
- *Premises:* section variables `[Field k] [IsAlgClosed k] {E : EC k}`, a prime `ℓ`, and the typeclass **`[WeilTheory]`** (`Transcendence/Modularity/EC/WeilTheory.lean:30`, a `Prop`-valued class asserting the Weil-pairing law for every curve and every `n` invertible in the field). This is a hypothesis of the formalisation carried as a typeclass. *Axioms:* not determinable. *Status:* proved (relative to `[WeilTheory]`).

**A2.3** `OAI/NumberTheory/BSD/AnalyticInput.lean:16`, `OAI.NumberTheory.BSD.frobTrace` (def)
```lean
def frobTrace (E : Geo) (p : Nat.Primes) : ℤ :=
  (p.val : ℤ) + 1 - (Nat.card (E.over (ZMod p.val)).toAffine.Point : ℤ)
```
- *In plain words:* the Frobenius trace `a_p = p + 1 − #E(𝔽_p)` used by the BSD files. No bound on it under this name was found.
- *Premises:* none. *Axioms:* not determinable. *Status:* definition.

### A3. Modular forms machinery

**A3.1** `OAI/NumberTheory/Transcendence/MixedTate/Modular/Newform.lean:72`, `OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform` (structure)
```lean
structure Newform where
  level : ℕ
  positive : 0 < level
  form : Forms level
  eps : DirichletCharacter ℂ level
  normalized : coeff form 1 = 1
  diamond : HasCharacter form eps
  hecke : Hecke eps (coeff form)
  isNew : IsNew level form
```
- *In plain words:* a normalised weight-2 cusp form on `Γ₁(N)` (`Forms N := CuspForm (Gamma1 N) 2`, `:30`) with nebentypus, whose coefficients satisfy Hecke relations (`Hecke`, `:66`, a condition on coefficients, not an operator) and which is new.
- *Premises:* none. *Axioms:* not determinable. *Status:* definition.

**A3.2** `OAI/NumberTheory/Transcendence/MixedTate/Modular/Pairing.lean:281`, `OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.petersson_new`
```lean
theorem petersson_new [NeZero N] [Γ.FiniteIndex] (hΓ : Γ ≤ Gamma1 N)
    (F : SiegelDomain Γ) (f : Forms m N) :
    IsNew m N f ↔ PeterssonNew m N F f
```
- *In plain words:* a form is new iff it is Petersson-orthogonal to the old forms, for the Petersson pairing defined in that file (`petersson`, with integrability lemmas `:53`–`:66`).
- *Premises:* `Γ ≤ Γ₁(N)` of finite index, a Siegel domain `F` for `Γ`. *Axioms:* not determinable. *Status:* proved.

**A3.3** `OAI/NumberTheory/Transcendence/Modularity/Aut/BridgeUnitary.lean:146`, `OAI.NumberTheory.Transcendence.Modularity.A.petersson_exists` (the namespace is `A`, `:20`)
```lean
theorem petersson_exists (k : ℕ) : ∃ B, Petersson k B
```
- *In plain words:* an adelic Petersson form exists on the representation `rep k`: definite, transforming by `|det|^{2−k}`, and agreeing with the classical pairing on `K₁(N)`-fixed vectors (structure `Petersson`, `:56`).
- *Premises:* none. *Axioms:* not determinable. *Status:* proved.

**A3.4** `OAI/NumberTheory/Transcendence/Modularity/Aut/BridgeClassical.lean:133`, `OAI.NumberTheory.Transcendence.MixedTate.Modular.Weight.Newform.norm_a_le`
```lean
theorem norm_a_le (f : Newform m) (n : ℕ) : ‖f.a n‖ ≤ (n:ℝ)^(m+2)
```
- *In plain words:* a polynomial bound on newform coefficients; the only coefficient bound found (no Deligne or Ramanujan–Petersson bound).
- *Premises:* none. *Axioms:* not determinable. *Status:* proved.

### A4. Spectral theory

**A4.1** `OAI/NumberTheory/DirichletL/CubicSieve/TwistedProfiles.lean:625`, `OAI.CubicEisenstein.hyperbolicLaplacian` (def)
```lean
def hyperbolicLaplacian (f : ℝ → ℝ → ℝ → ℂ) (x y v : ℝ) : ℂ :=
  (v:ℂ)^2 * (deriv (deriv (fun t => f t y v)) x +
    deriv (deriv (fun t => f x t v)) y + deriv (deriv (f x y)) v) -
    (v:ℂ)*deriv (f x y) v
```
- *In plain words:* the Laplace–Beltrami operator of hyperbolic 3-space in coordinates `(x, y, v)`, as a pointwise formula on functions; no operator theory, no self-adjointness, no spectral decomposition.
- *Premises:* none. *Axioms:* not determinable. *Status:* definition.

**A4.2** `OAI/NumberTheory/DirichletL/Eisenstein/RationalTranslations.lean:345`, `OAI.CubicEisenstein.continuedUnramifiedGauss_meromorphicOn_upper`
```lean
theorem continuedUnramifiedGauss_meromorphicOn_upper (h:Eis):
    MeromorphicOn (continuedUnramifiedGauss h) {s:ℂ|1<s.re ∧ 0<s.im}
```
- *In plain words:* part of a continuation of Fourier coefficients of a cubic (Kubota-type) Eisenstein series on hyperbolic 3-space over the Eisenstein integers, with `K`-Bessel Fourier expansions and scattering coefficients (the 82 files of `DirichletL/Eisenstein/`). It is a different group from `Γ₀(q)` acting on `ℍ`.
- *Premises:* none beyond `h : Eis`. *Axioms:* not determinable. *Status:* proved.

### A5. Bessel functions and integral transforms

**A5.1** `OAI/NumberTheory/DirichletL/Eisenstein/HyperbolicSpace.lean:569`, `OAI.CubicEisenstein.schlafliBesselK` (def)
```lean
def schlafliBesselK (ν : ℂ) (x : ℝ) : ℂ :=
  (1/2 : ℂ)*(x/2 : ℂ)^(-ν)*schlafliIntegral ν x
```
- *In plain words:* the `K`-Bessel function through Schläfli's integral, `schlafliIntegral ν x = ∫_0^∞ t^{ν−1} e^{−t − x²/(4t)} dt` (`:549`).
- *Premises:* none (integrability lemma `:553` needs `0 < Re ν`). *Axioms:* not determinable. *Status:* definition.

**A5.2** `OAI/NumberTheory/DirichletL/Eisenstein/ResidualFourierSeries.lean:102`, `OAI.CubicEisenstein.schlafliBesselK_cubic_upper_away`
```lean
lemma schlafliBesselK_cubic_upper_away (deltaLoss x : ℝ) (hδ : 0<deltaLoss) (hx : deltaLoss≤x) :
    ‖schlafliBesselK (1/3:ℂ) x‖≤cubicBesselUpperAway deltaLoss*Real.exp (-x/2)
```
- *In plain words:* exponential decay of `K_{1/3}(x)` away from `0`, with an explicit constant (`cubicBesselUpperAway`, `:95`). Only `ν = 1/3` is treated in this form.
- *Premises:* `0 < δ ≤ x`. *Axioms:* not determinable. *Status:* proved.

**A5.3** `OAI/NumberTheory/CubicMoment/Estimates/CubicBesselIntegral.lean:20`, `OAI.CubicFirstMoment.cubicBesselKernel` (def)
```lean
def cubicBesselKernel (x : ℝ) : ℝ :=
  x^(1/6:ℝ)*∫ t in Ioi (0:ℝ), cubicBesselHeat x t
```
- *In plain words:* a Bessel-type kernel for the cubic moment problem, with decay and derivative bounds in the neighbouring files. No Kuznetsov-transform pair (`J`-, `K`-transforms of a test function) was found.
- *Premises:* none. *Axioms:* not determinable. *Status:* definition.

### B6. Siegel–Walfisz, zero-free regions, Siegel's theorem

**B6.1** `OAI/NumberTheory/Jacobsthal/Estimates/SiegelWalfisz.lean:94`, `OAI.Erdos970.Erdos970Dependency.SiegelWalfisz.siegel_walfisz`
```lean
theorem siegel_walfisz (A M : ℝ) (hA : 0 < A) (hM : 0 < M) :
    ∃ C X₀ : ℝ, 0 < C ∧ 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ (q : ℕ) (r : ℤ), 0 < q → IsCoprime r (q:ℤ) →
      (q:ℝ) ≤ (Real.log X)^A →
      |((intervalPrimes 0 X q r).card:ℝ)-logarithmicIntegral X/(q.totient:ℝ)| ≤
        C*X/(Real.log X)^M
```
- *In plain words:* Siegel–Walfisz with a log-power saving: for `q ≤ (log X)^A` and `(r, q) = 1`, `|π(X; q, r) − li(X)/φ(q)| ≤ C X/(log X)^M`, real `X ≥ X₀`. `intervalPrimes 0 X q r` is the primes `0 < p ≤ X`, `p ≡ r (mod q)` (`Jacobsthal/Primes/IntervalPrimesDefinition.lean`); `logarithmicIntegral x = ∫_2^x dt/log t` (`Jacobsthal/Primes/PrimeCountAbel.lean:117`).
- *Premises:* `0 < A`, `0 < M`. *Axioms:* not determinable. *Status:* proved.

**B6.2** `OAI/NumberTheory/Jacobsthal/Sieve/LargeModulusSiegelWalfisz.lean:718`, `OAI.Erdos970.Erdos970Dependency.SiegelWalfisz.large_modulus_siegel_walfisz`
```lean
theorem large_modulus_siegel_walfisz :
    ∃ c C X₀ : ℝ, 0 < c ∧ 0 < C ∧ 3 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      ∀ (q : ℕ) (r : ℤ), 0 < q → IsCoprime r (q:ℤ) →
      (q:ℝ) ≤ Real.exp (c*(Real.log X)^((1:ℝ)/3)) →
      |((intervalPrimes 0 X q r).card:ℝ)-logarithmicIntegral X/(q.totient:ℝ)| ≤
        C*X*Real.exp (-c*(Real.log X)^((1:ℝ)/3))
```
- *In plain words:* the same count for moduli up to `exp(c (log X)^{1/3})`, with error `X exp(−c (log X)^{1/3})`; a wider range of moduli than B6.1's `(log X)^A`, with a smaller saving.
- *Premises:* none. *Axioms:* not determinable. *Status:* proved.

**B6.3** `OAI/NumberTheory/PrimeGaps/ConductorBounds.lean:222`, `OAI.LargePrimeGaps.SiegelWalfisz` (def), and `OAI/NumberTheory/PrimeGaps/Main.lean:142`, `OAI.LargePrimeGaps.siegelWalfisz`
```lean
def SiegelWalfisz : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B → ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x → ∀ d : ℕ, 0 < d → (d:ℝ) ≤ (Real.log x)^B →
      ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ‖primeCharacterError x χ‖ ≤ M*x*(Real.log x)^(-A)

theorem siegelWalfisz : SiegelWalfisz
```
- *In plain words:* the character form, `|Σ_{n ≤ x} χ(n)Λ(n) − [χ = 1]x| ≤ M x (log x)^{−A}` for primitive `χ` of conductor `d ≤ (log x)^B` (`primeCharacterError`, `PrimeGaps/CharacterErrors.lean:30`).
- *Premises:* none. *Axioms:* the comparator configuration `PrimeGaps.json` permits `propext`, `Quot.sound`, `Classical.choice` for `OAI.Problem344.large_gaps_and_ratio_density`, which uses `LargePrimeGaps.main` → `bombieriVinogradov` → `siegelWalfisz` (traced by name in `RatioCorollary.lean:24, 35` and `Main.lean:158–165`). *Status:* proved.

**B6.4** `OAI/NumberTheory/SiegelZeros/Conclusions/Theorem.lean:11`, `OAI.SiegelZeros.WeightedTorusJets.exists_absolute_real_zero_gap`
```lean
theorem exists_absolute_real_zero_gap :
    ∃ c : ℝ, 0 < c ∧
      ∀ (q : ℕ) [NeZero q], 3 ≤ q →
      ∀ χ : DirichletCharacter ℂ q,
        χ.IsPrimitive → χ ≠ 1 → (∀ a : ZMod q, (χ a).im = 0) →
        ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
          c ≤ (1 - β) * Real.log (q : ℝ)
```
- *In plain words:* OpenAI's release states a uniform exclusion of Landau–Siegel zeros: every real zero `β ∈ (0, 1)` of a primitive real Dirichlet `L`-function mod `q ≥ 3` has `1 − β ≥ c/log q`, with an absolute `c`. The claim is unrefereed; this survey takes no view on it and makes no comparison with the literature (no source was opened for this brief).
- *Premises:* none. *Axioms:* `SiegelZeros.json` permits the standard three for this theorem (it is itself a comparator theorem). *Status:* proved (as an artifact; see §3's caveat).

**B6.5** `OAI/NumberTheory/DirichletL/Nonvanishing.lean:19`, `OAI.DirichletCharacter.LFunction_ne_zero_of_seven_eighths_lt_re`
```lean
theorem LFunction_ne_zero_of_seven_eighths_lt_re
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ}
    (hs : (7 / 8 : ℝ) < s.re) (hpole : ¬ (χ = 1 ∧ s = 1)) :
    _root_.DirichletCharacter.LFunction χ s ≠ 0
```
- *In plain words:* OpenAI's release states that no Dirichlet `L`-function vanishes in `Re s > 7/8` (and `riemannZeta_ne_zero_of_seven_eighths_lt_re`, `:29`, the same for `ζ`). The claim is unrefereed; this survey takes no view on it and makes no comparison with the literature.
- *Premises:* none. *Axioms:* `DirichletSevenEighths.json` permits the standard three. *Status:* proved (as an artifact).

**B6.6** `OAI/NumberTheory/Ostmann/ZeroDensity/SiegelBoundProof.lean:15`, `OAI.Ostmann.publishedSiegelBound`, of the `Prop` at `OAI/NumberTheory/Ostmann/ZeroDensity/PublishedRealZeros.lean:69`
```lean
def PublishedSiegelBound : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ e : PrimitiveRealZero,
    (1 - e.beta)⁻¹ ≤ C * (e.modulus : ℝ) ^ ε

theorem publishedSiegelBound : PublishedSiegelBound
```
- *In plain words:* Siegel's theorem in the form `1 − β ≫_ε q^{−ε}` for real zeros of primitive real characters (`PrimitiveRealZero`, `Ostmann/ZeroDensity/PublishedProgressionInputs.lean:27`).
- *Premises:* none. *Axioms:* `OstmannComplete.json` permits the standard three for `OAI.Ostmann.inverseGoldbach`, which uses it (`Complete.lean` → `MainWithoutQuadraticSieve` → `MainWithoutSiegel.lean:14, 20`). *Status:* proved.

### B7. PNT in progressions, Bombieri–Vinogradov, Brun–Titchmarsh

**B7.1** `OAI/NumberTheory/PrimeGaps/MangoldtBounds.lean:101`, `OAI.LargePrimeGaps.BombieriVinogradov` (def), and `OAI/NumberTheory/PrimeGaps/Main.lean:158`, `OAI.LargePrimeGaps.bombieriVinogradov`
```lean
def BombieriVinogradov : Prop :=
  ∀ A : ℝ, 0 < A → ∃ b : ℝ, 0 < b ∧ ∃ M : ℝ, 0 < M ∧ ∃ x₀ : ℝ, 1 < x₀ ∧
    ∀ x : ℝ, x₀ ≤ x →
      (∑ q ∈ Finset.Icc 1 ⌊x^(1/2:ℝ) * (Real.log x)^(-b)⌋₊,
        (endpointError x q : ℝ)) ≤ M*x*(Real.log x)^(-A)

theorem bombieriVinogradov : BombieriVinogradov :=
  bombieriVinogradov_of_siegelWalfisz siegelWalfisz
```
- *In plain words:* Bombieri–Vinogradov at level `x^{1/2}(log x)^{−b}`, where `endpointError x q = max_{(c, q) = 1} |ψ(x; q, c) − x/φ(q)|` **at the endpoint `x` only** (`:87`; no maximum over `y ≤ x`).
- *Premises:* none. *Axioms:* `PrimeGaps.json` (as B6.3; traced). *Status:* proved.

**B7.2** `OAI/NumberTheory/Jacobsthal/Sieve/PrimeFibreBrunBound.lean:71`, `OAI.Erdos970.ErdosPrimeInputs.BrunTitchmarshUpper.brun_titchmarsh_upper`
```lean
theorem brun_titchmarsh_upper : ∃ C B : ℝ, 0 < C ∧ 1 < B ∧
    ∀ (x H : ℝ) (q : ℕ) (r : ℤ), 0 < q → B ≤ H/q →
      ((intervalPrimes x H q r).card:ℝ) ≤ C*H/((q.totient:ℝ)*Real.log (H/q))
```
- *In plain words:* Brun–Titchmarsh with an unspecified constant: primes in `(x, x + H]` in a class mod `q` number `≤ C H/(φ(q) log(H/q))` once `H/q ≥ B`.
- *Premises:* none. *Axioms:* not determinable. *Status:* proved.

### B8. Large sieve inequalities

**B8.1** `OAI/NumberTheory/Ostmann/Preliminaries/AdditiveSieveProof.lean:59`, `OAI.Ostmann.publishedAdditiveLargeSieve`, of the `Prop` at `OAI/NumberTheory/Ostmann/Preliminaries/PublishedAdditiveSieve.lean:30`
```lean
def PublishedAdditiveLargeSieve : Prop :=
  ∀ M Q : ℕ, 1 ≤ M → 1 ≤ Q → ∀ J : ℤ, ∀ c : Fin M → ℂ,
    (∑ q ∈ Finset.Icc 1 Q, ∑ h ∈ reducedNumerators q, ‖additiveSieveSum c J q h‖ ^ 2) ≤
      ((M : ℝ) + (Q : ℝ) ^ 2) * ∑ n, ‖c n‖ ^ 2

theorem publishedAdditiveLargeSieve : PublishedAdditiveLargeSieve
```
with (same file) `reducedNumerators q = (Finset.range q).filter (fun h => h.Coprime q)`,
`additiveSieveSum c J q h = ∑ n, c n * sieveAdditivePhase q h (J + (n.val : ℤ))` and
`sieveAdditivePhase q h n = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((n : ℂ) * h / q))`.
- *In plain words:* the additive large sieve over reduced fractions `h/q`, `q ≤ Q`, for `M` consecutive integers starting at `J`, with the constant `M + Q²`. The file's docstring attributes it to Montgomery–Vaughan (1973), Theorem 1 (not opened here).
- *Premises:* `1 ≤ M`, `1 ≤ Q`. *Axioms:* `OstmannComplete.json` permits the standard three for `OAI.Ostmann.inverseGoldbach`, which uses it (`Complete.lean` → `MainWithoutQuadraticSieve` → `MainWithoutSiegel` → `MainWithoutSummandSize.lean:14, 21` → `MainWithoutAdditiveSieve.lean:16, 23`). *Status:* proved.

**B8.2** `OAI/NumberTheory/Ostmann/Preliminaries/MultiplicativeSieveProof.lean:16`, `OAI.Ostmann.primitive_multiplicative_large_sieve`
```lean
theorem primitive_multiplicative_large_sieve (M Q : ℕ) (hM : 1 ≤ M) (hQ : 1 ≤ Q)
    (J : ℤ) (c : Fin M → ℂ)
    (S : (q : ℕ) → Finset (DirichletCharacter ℂ q))
    (hS : ∀ q ∈ Finset.Icc 1 Q, ∀ χ ∈ S q, χ.IsPrimitive) :
    (∑ q ∈ Finset.Icc 1 Q, ∑ χ ∈ S q,
      ‖∑ n, c n * χ ((J + (n.val : ℤ) : ℤ) : ZMod q)‖ ^ 2) ≤
      ((M : ℝ) + (Q : ℝ) ^ 2) * ∑ n, ‖c n‖ ^ 2
```
- *In plain words:* the multiplicative large sieve over primitive characters, **without** the weight `q/φ(q)` of the classical form (so weaker than the classical inequality, which has `q/φ(q) ≥ 1` on the left).
- *Premises:* every `χ ∈ S q` primitive. *Axioms:* not determinable. *Status:* proved.

### B9. Sieve weights

**B9.1** `OAI/NumberTheory/Jacobsthal/Sieve/EulerProductRatio.lean:151`, `OAI.Erdos970.NumberTheoryLean.RealFundamentalSieve.fundamental_lemma`
```lean
theorem fundamental_lemma {α : Type*} (C : Finset α) (weight : α → ℝ)
    (hweight : ∀ x ∈ C, 0 ≤ weight x) (hit : ℕ → α → Prop)
    (v s : ℝ) (P : Finset ℕ) (X : ℝ) (g : ℕ → ℝ)
    (hv : 2 ≤ v) (hs : 480024 ≤ s) (hX : 0 ≤ X)
    (hprime : ∀ p ∈ P, p.Prime) (hsize : ∀ p ∈ P, (p : ℝ) ≤ v)
    (hg0 : ∀ p ∈ P, 0 ≤ g p) (hdim : ∀ p ∈ P, g p ≤ 2 / p)
    (htwo : 2 ∈ P → g 2 ≤ 1 / 2) :
    |(∑ x ∈ C, weight x * BonferroniBlocks.survives P (fun p => hit p x)) -
        X * (∏ p ∈ P, (1 - g p))| ≤
      X * (∏ p ∈ P, (1 - g p)) * Real.exp (-s / 96) +
        ∑ d ∈ levelDivisors P v s, |FundamentalBlockEstimate.integerRemainder C weight hit X g d|
```
- *In plain words:* a fundamental lemma of dimension at most 2 (`g(p) ≤ 2/p`), Brun-type, with relative error `e^{−s/96}` for `s ≥ 480024`, and remainders summed over a level set `levelDivisors P v s`.
- *Premises:* as displayed. *Axioms:* not determinable. *Status:* proved.

**B9.2** `OAI/NumberTheory/Jacobsthal/Sieve/LinearSieveFunctions.lean:21, 24`, `OAI.Erdos970.NumberTheoryLean.LinearSieveFunctions.f` and `.F` (defs)
```lean
noncomputable def f (A s : ℝ) : ℝ :=
  if s ≤ 2 then 0 else A * (plus (s - 1) - Dickman.rho (s - 1)) / (2 * s)

noncomputable def F (A s : ℝ) : ℝ :=
  A * (plus (s - 1) + Dickman.rho (s - 1)) / (2 * s)
```
- *In plain words:* the linear-sieve functions written through a delay-equation solution `plus` and Dickman's `ρ`; no linear sieve inequality using them was found (`BuchstabBridge.lean` relates them to Buchstab-type equations; not read).
- *Premises:* none. *Axioms:* not determinable. *Status:* definition.

**B9.3** — Rosser weights, Selberg's `Λ²` sieve, well-factorable or switched weights: **none**
(terms in the table above).

### B10. Explicit formulas and zero density

**B10.1** `OAI/NumberTheory/Ostmann/Dirichlet/SmoothedExplicitFormula.lean:34`, `OAI.Ostmann.Dirichlet.exists_smoothed_explicit_formula`
```lean
theorem exists_smoothed_explicit_formula (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (A : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q]
      (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (X T : ℝ),
      Real.exp 2 ≤ X → 2 ≤ T →
      ‖Ostmann.ZeroDensity.smoothError χ φ X‖ ≤
        C*(upperZeroWeight χ hχ (T+1) X A +
          Real.sqrt X*((q:ℝ)*(T+2))^7 +
          X*((q:ℝ)*(T+2))^7/T^A*(1+Real.log X)^7)
```
- *In plain words:* a smoothed, truncated explicit formula for a non-principal character: the smoothed prime sum's error is bounded by a weighted sum over zeros up to height `T + 1` plus explicit terms polynomial in `qT`. `upperZeroWeight` was not unfolded: **unclear** in detail.
- *Premises:* `φ` smooth with compact support. *Axioms:* not determinable. *Status:* proved.

**B10.2** `OAI/NumberTheory/Ostmann/ZeroDensity/Density.lean:15`, `OAI.Ostmann.ZeroDensity.exists_actual_zero_density_constant`
```lean
theorem exists_actual_zero_density_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q H : ℕ) (exception : Option (PrimitiveFamily Q)) (σ : ℝ),
      0 < Q → 0 < H → 1/2 ≤ σ → σ ≤ 1 →
      (totalZeroCount Q exception σ (H : ℝ) : ℝ) ≤
        C*((Q^2*H : ℕ) : ℝ)^(10*(1-σ))*(1+Real.log (Q*H : ℕ))^11
```
- *In plain words:* a zero-density estimate `N(σ, Q, H) ≪ (Q²H)^{10(1−σ)}(log QH)^{11}` for the zeros retained after an optional exceptional family is set aside (`totalZeroCount`, `Ostmann/ZeroDensity/ActualZeros.lean:40`; the retention rule was not read: **unclear** in detail).
- *Premises:* none. *Axioms:* not determinable. *Status:* proved.

## 2. Matching against the project's open inputs (WS2)

**The list, from the source.** `lean/PsiQ2/OBLIGATIONS_baseline.txt` has exactly eight lines with
`status=open`, the eight the brief names. Notes on the list:
- `largeSieve_obligation` is the `N + Q²` form; the `πN + Q²` form `largeSieveUniform_obligation`
  is proved (Brief 50) and is what every consumer uses (STATUS).
- `typeIICharacterSum_obligation` is the superseded Brief-60 shape (`√(MQ)`, `√(NQ)` terms); the
  corrected shape `typeIICharacterSumCorrected_obligation` (`Q√M`, `Q√N`) is proved (Brief 62).
- `SGDyadic` is essentially the Sophie Germain statement: **out of scope**, not searched for.
- `Thm9Statement` is the group-theoretic Theorem 9 (`psiRatio` for non-cyclic groups); searched
  as `psiRatio`, "sum of element orders", `∑ g : G, orderOf`: no hit.
- `chenL3MissingSpan` is an internal span of this project's Chen chain (`ChenDistributionInputs →
  Nonempty ChenSieveOutputInput`); it has no analogue outside the project.

Added: the Job 2 nodes of notes §59.5.

| item | closest declaration | relation |
|---|---|---|
| `wellFactorableLevel_obligation` (`H`, level `θ`, Iwaniec coefficients, class `−2̄`) | none (the release's only level-of-distribution statement is B7.1, at level `½`) | **None** |
| `SGDyadic` | out of scope | — |
| `Thm9Statement` | none | **None** |
| `chenL3MissingSpan` | none | **None** |
| `RestrictionAwareSmallConductorInput c` (windowed restricted maximum of a general sequence `c`, small conductors) | B6.3 `LargePrimeGaps.siegelWalfisz` (primes only) | **Different** |
| `largeSieve_obligation` | B8.1 `Ostmann.publishedAdditiveLargeSieve` | **Implies ours** |
| `typeIICharacterSum_obligation` (superseded) | B8.2 `primitive_multiplicative_large_sieve` | **Different** |
| `bilinearDistribution_obligation` | none | **None** |
| Job 2: Weil bound `|S(m, n; c)| ≤ τ(c)(m, n, c)^{1/2}c^{1/2}` | A1.6 `standardSum_bound` | **Weaker** |
| Job 2: Kuznetsov formula | none (A4.2 is an Eisenstein series on another group) | **None** |
| Job 2: Deshouillers–Iwaniec bounds | none | **None** |
| Job 2: a BFI-type distribution theorem (level above `½`, well-factorable weights) | B7.1 `bombieriVinogradov` (level `½`) | **Weaker** |

**Per pair.**

*`largeSieve_obligation` ← B8.1 (implies ours).* Ours
(`AnalyticObligations.lean`): for `1 ≤ N`, `1 ≤ Q` and `a : ℕ → ℂ` vanishing off
`Ico M (M + N)`, `Σ_{q ≤ Q} Σ_{h < q, (h, q) = 1} |Σ_{n ∈ Ico M (M+N)} a n · exp(2πi h n/q)|² ≤
(N + Q²) Σ ‖a n‖²`. Instantiate theirs with their `M := N`, `J := (M : ℤ)` and
`c i := a (M + i)` for `i : Fin N`; the map `i ↦ M + i` is a bijection `Fin N → Ico M (M + N)`,
so the inner sums, the right-hand sums and the index sets `q ∈ Icc 1 Q`,
`h ∈ (range q).filter (Coprime · q)` coincide, and the phases agree:
`exp(2πi·((M + i : ℤ) : ℂ)·h/q) = exp((2π h (M + i)/q : ℝ)·i)` (a cast identity; `q ≥ 1`
throughout). Our support hypothesis is not needed.
- *Quantifier order:* both are universally quantified with no constants: nothing to order.
- *Ranges:* both natural `N`, `Q`, `M` (theirs `J : ℤ`, more general); both `≤`, no `x₀`.
- *Effectivity:* the constant is the explicit `N + Q²` on both sides.
- *Definitions:* exponentials and reduced residues as displayed; no division by zero (`q ≥ 1`); no
  `tsum`, no logarithm; `h = 0` for `q = 1` is included on both sides (`Coprime 0 1`).
- *Formalisation's own hypotheses:* `publishedAdditiveLargeSieve` takes no arguments; the
  release has no added axioms or placeholders (§0). Its closure was not built here.

*`RestrictionAwareSmallConductorInput` ↔ B6.3 (different).* Ours bounds
`windowedMaxRestricted q x c χ r` for an arbitrary sequence `c`, every character mod `q` and
every restriction modulus `r ≤ x`, by `K x/(log x)^A` for `q ≤ (log x)^C`. Theirs bounds only the
prime sum `Σ χ(n)Λ(n)` at the endpoint `x` for primitive characters. Neither implies the other
as stated (ours is a hypothesis on `c`, theirs a theorem about `Λ`).
- *Quantifier order:* theirs chooses `M`, `x₀` after `A`, `B`, as ours chooses `K`, `x₀` after
  `A`, `C`. *Ranges:* real `x` (theirs) against natural `x` (ours). *Effectivity:* both `∃`.

*`typeIICharacterSum_obligation` ↔ B8.2 (different).* Ours bounds a sum over primitive characters
of a maximum over truncations of a Dirichlet convolution `f ∗ g`, weighted by `q/φ(q)`, by a
bilinear bound with `√(MN)`, `√(MQ)`, `√(NQ)`, `Q²`. Theirs is a mean-square large sieve for one
sequence, without truncation and without the weight `q/φ(q)`. It is an ingredient of such a bound,
not an implication of it.

*Job 2, the Weil bound ↔ A1.6 (weaker).* Theirs gives `τ(N)²·N^{3/4}·(N, h, k)^{1/4}` (or
`^{1/2}` in the variant); the Weil bound is `τ(c)·(m, n, c)^{1/2}·c^{1/2}`. Missing: the exponent
`1/2` at primes, which notes §59.5 records as needing the Riemann hypothesis for the curves
involved (Stepanov's method named there without an opened source); the release's prime bound A1.5 comes from a fourth-moment count. The divisor factor is
`τ²` against `τ`. *Definitions:* `standardSum N h k` is the classical `S(h, k; N)` with
`e(x) = exp(2πix)` (`standardSum_exp`); `N ≠ 0` is a typeclass argument, so no junk value at `0`.
*Quantifiers:* none (the bound is explicit).

*Job 2, a BFI-type theorem ↔ B7.1 (weaker).* Theirs reaches level `x^{1/2}(log x)^{−b}` for `Λ` in
all classes, with the error at the endpoint only. A BFI-type theorem needs a level above `½` for
well-factorable weights in a fixed class. Missing: the level, the weights, and the maximum over
`y ≤ x`. *Quantifier order:* theirs chooses `b` after `A` (as in the classical statement).
*Ranges:* real `x`, explicit `⌊·⌋₊` on the level. *Effectivity:* `∃ b M x₀`, not explicit.

**Cross-checks against inputs the project already has (Group B; recorded, not matched).**
- *Siegel–Walfisz.* Ours, `siegelWalfisz_obligation` (proved, Brief 90), has the error
  `C x exp(−c√log x)` for natural `x ≥ x₀` and `q ≤ (log x)^A`, with `logIntegral = ∫_2^x` and
  `primeCountAP x q a` the primes `p ≤ x`, `p ≡ a (mod q)`. B6.1 has the log-power error
  `C X/(log X)^M` for real `X`, with the same `li` normalisation (`∫_2^x`) and the same count
  (`intervalPrimes 0 X q r`). **Ours implies B6.1** (apply ours with `A + 1` in place of `A` at `x = ⌊X⌋`, so that
  `q ≤ (log X)^A ≤ (log ⌊X⌋)^{A+1}` for large `X`; reduce `r : ℤ` to `a = r mod q`; then
  `exp(−c√log x) ≪ (log x)^{−M}`, `π(X; q, r) = π(⌊X⌋; q, a)` and `li(X) − li(⌊X⌋) ≤ 1/log 2`). B6.2 has a different range
  and is not implied by ours.
- *Bombieri–Vinogradov.* Ours (`bombieriVinogradov_of_siegelWalfisz`, premise discharged since
  Brief 90) bounds `Σ_{q ≤ Q} maxDiscrepancy Λ x q`, which takes the maximum over `y ≤ x` and over
  reduced classes, with `B = A + 3` explicit. B7.1 takes no maximum over `y` and an unspecified `b`.
  **Ours is stronger** at the same level.
- *Large sieve.* Ours proved: `largeSieveUniform_obligation` (`πN + Q²`). B8.1 has `N + Q²`
  (stronger; see the pair above). B8.2 against our multiplicative large sieve: not compared in
  detail, as nothing open depends on it.
- *Sieve weights.* B9.1 is a dimension-2, Brun-type fundamental lemma with a huge threshold
  (`s ≥ 480024`); our fundamental lemma (Brief 76) and Rosser weights (Briefs 77–82) have no
  counterpart in the release; B9.2 defines the linear-sieve functions but states no sieve
  inequality.

## 3. Usability (WS3)

One pair qualifies (relation *implies ours* or *stronger*): **`largeSieve_obligation` ←
`OAI.Ostmann.publishedAdditiveLargeSieve`.**

1. **Dependency closure, by import lines only:** 21 files of the release, 1,349 lines in total,
   all under `OAI/NumberTheory/Ostmann/` (`Preliminaries/` 19 files; `Characters/SkewKernelSquare`;
   `Quadratic/KernelEigenvalueBound`), plus Mathlib. The Mathlib modules imported are
   `Algebra.BigOperators.Field`, `Analysis.CStarAlgebra.Matrix`, `Analysis.Complex.Basic`,
   `Analysis.Complex.Exponential`, `Analysis.Complex.Trigonometric`,
   `Analysis.InnerProductSpace.PiL2`, `Analysis.Matrix.Spectrum`, `Analysis.Real.Pi.Bounds`,
   `Analysis.SpecialFunctions.Trigonometric.Bounds`, `Data.Finset.Interval`, `Data.Finset.Sort`,
   `LinearAlgebra.Matrix.ConjTranspose`, `LinearAlgebra.Matrix.Diagonal`,
   `NumberTheory.ZetaValues`, `Tactic`. No other package of the release's manifest is imported.
2. **Compatibility, from reading only.** All 15 Mathlib modules exist as files in our pinned
   mathlib. None of the 21 files uses the `module` system (`module` / `public import`). Their
   toolchain (`v4.34.1`) is older than ours (`v4.36.0`), and their mathlib commit (2026-09-24) is
   not an ancestor of ours (2026-11-16): lemma renames or deprecations between the two cannot be
   ruled out without building, which this brief does not do.
3. **Licence.** Apache License, Version 2.0 (`LICENSE`, byte-identical to `lean/LICENSE`). The 21
   files carry no per-file header. Apache-2.0 permits reproduction and derivative works on
   conditions that include giving recipients a copy of the licence, stating changes in modified
   files, and retaining attribution notices; that is a reading of the licence text, not legal
   advice.
4. **Options** (unranked):
   - (a) *Cite it as an explicit `Prop` hypothesis.* Nothing to do in Lean: our
     `largeSieve_obligation` already is that `Prop`; the survey records that OpenAI's release
     states a proof of the same statement (after re-indexing). Cost: a sentence in the register.
   - (b) *Port the proof with attribution.* About 1,350 lines over 21 files, plus adaptation to our
     toolchain and mathlib and to our statement's indexing; perhaps one brief. It would move one
     open obligation to proved. No consumer of ours needs it, since every consumer uses the proved
     `πN + Q²` form.
   - (c) *Nothing:* the open obligation stays open and unused, as now.
5. **Effect on the Job 2 costing:** **no change.** This pair is not on the Job 2 tree. In Group A
   nothing implies or strengthens a Job 2 node; the nearest material (A1.2–A1.6) covers only the
   elementary part of node 3 (the sum, twisted multiplicativity, prime powers), which is the cheap
   part of its estimated 4–8 briefs; the Weil bound at primes, all of node 4 (25–60 briefs) and
   node 5 have no counterpart. The total stays at roughly 35–80 briefs.
6. **Caveat.** The release is unrefereed. That its Lean artifacts may replay with every check
   passing shows the artifacts are internally consistent with the Lean kernel and the stated
   axioms; it does not show that their statements say what the corresponding textbook or
   manuscript theorems say, this survey compares none of the release's statements with the literature. Anything this project took from it, as a hypothesis or as a ported proof,
   would keep the project's conditional framing: a named hypothesis remains a named hypothesis,
   and a port would be re-checked by our own build and gate. **The decision is Alby's; no port has
   been started.**
