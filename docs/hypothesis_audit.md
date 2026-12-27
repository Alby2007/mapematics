# Hypothesis audit (Brief 112)

**What this is.** One row for every hypothesis that `lean/PsiQ2/OBLIGATIONS_baseline.txt` records with
`status=open`, and for every other named hypothesis that is a premise of some headline theorem. The
question each row answers is the one the Brief 104 to 111 scoring never asked: *is the premise
satisfiable?* A conditional theorem whose premise is false proves nothing. The encoded
`wellFactorableLevel_obligation` was exactly that case (below).

**Method.** For each row: the quantifier prefix written out; a refutation attempt (choose the
universal variables to make an existential impossible, a range empty, or a bound unsatisfiable);
a witness where one is cheap; and a verdict. Attempts were made by reading the statement, and, where
a computation could decide the question, in scratch code under the gitignored `tmp/` (the
`Thm9Statement` row used `tmp/b112_thm9.py`; the level-1/2 witness is a library theorem). The
verdict "no refutation found by inspection" is **not** a proof that the statement is true. It says
only that this audit found no defect of the kind found in `H`: an empty range, an impossible
existential or a wrong quantifier order.

**Reading the machine status.** `#obligation_audit` derives a hypothesis's status from the head
constant of the conclusion of theorems that mention it: `open` if no theorem concludes it, `proved`
if one does with no premises, `reduced` otherwise. A `reduced` status means "implied by the named
premises", not "unproved". Most `reduced` rows below reduce to `siegelWalfisz_obligation`, which the
baseline records as `proved` (`siegelWalfisz_proved`). A `reduced` status can also record only a side
condition, as for `wellFactorableLevelBounded_obligation`.

## Findings

* **`wellFactorableLevel_obligation` is refuted** (`wellFactorableLevel_obligation_false`, no premise).
  It stays registered as `open`, because the tooling has no `refuted` status and the declaration is
  a frozen record of the defect. Every theorem that takes it as a premise is vacuously true as
  stated.
* **No other hypothesis was refuted.** No other row has an empty range, an existential that cannot
  be met, or a bound that cannot be satisfied.

## Rows

| Hypothesis | Quantifier prefix | Refutation attempt | Witness | Verdict |
|---|---|---|---|---|
| `wellFactorableLevel_obligation` | `∀ ε > 0, ∃ μ, 0 < μ < θ − ε ∧ ∀ A > 0, ∃ C, ∃ x₀, ∀ x ≥ x₀, ∀ z ≤ x^((θ−ε)/2), ∀ a b, …` (`θ` fixed) | take `ε = \|θ\| + 1`: then `θ − ε < 0` and no `μ` has `0 < μ < θ − ε` | none | **refuted**, for every `θ` (`wellFactorableLevel_obligation_false`). Superseded by the next row |
| `wellFactorableLevelBounded_obligation` | the same with `ε < θ →` added after `0 < ε →`, the corrected form (candidate C1, notes §66.1) | the range `0 < ε < θ` is non-empty only for `θ > 0`; for `θ ≤ 0` the statement is vacuously true, and `29/50 > 0`. No other defect found | true at every `θ ≤ 1/2` (`wellFactorableLevelBounded_of_le_half`, no assumption beyond the side condition) | satisfiable, witness at level `1/2`. **Open at `29/50`**: the level the `3/11` count needs is above `1/2`, and nothing here proves it. The machine status `reduced` records only the side condition `θ ≤ 1/2` |
| `siegelWalfisz_obligation` | `∀ A, ∃ constants, ∀ q ≤ (log x)^A, ∀ a coprime to q, …` | none attempted: the baseline records it `proved` | `siegelWalfisz_proved` | proved in the library (ineffective: the proof rests on Siegel's theorem) |
| `linearSieve_obligation` | `∀ N a P δ X y u C, LinearSieveHyp … → LinearSieveConcl …` | the hypothesis block `LinearSieveHyp` is non-empty: `LinearSieve.lean` exhibits one family satisfying every hypothesis (its "Non-vacuity" section) | that family | proved in the library (status `proved`) |
| `largeSieve_obligation` | `∀ N Q M ≥ …, ∀ a supported on [M, M+N), Σ_{q ≤ Q} Σ_{h coprime} \|Σ a_n e(hn/q)\|² ≤ (N + Q²) Σ\|a_n\|²` | the bound `N + Q²` is not smaller than the sharp constant `N − 1 + Q²`, so no choice of `a` violates it if the large sieve holds at that constant. **Source:** Montgomery's lecture notes (Math 775, chapter 19, Corollary 19.6, chapter page 9 by the running header; copy under `tmp/montgomery_ch19.txt`, opened) state `Σ_{q ≤ Q} Σ*_{a mod q} \|T(a/q)\|² ≤ (N + Q²) Σ \|c_n\|²` and prove it through `W(0) = N − 1 + 1/δ`. The constant is attributed to Montgomery–Vaughan (1973) in `docs/sg_large_sieve.md` §2.1 (via Jameson, Theorem LS1.1); the 1973 paper itself, *Mathematika* 20, was not opened in this brief | none | no refutation found; the statement agrees with the source's Corollary 19.6. **Superseded** as the live input by `largeSieveUniform_obligation` (`πN + Q²`, proved: `docs/STATUS.md` §3, `docs/corrections.md` precedent cited at Brief 62); `largeSieve_obligation` is implied by the sharp theorem, and nothing live depends on it. Open |
| `typeIICharacterSum_obligation` | `∃ C > 0, ∀ M N x Q ≥ …, ∀ f g supported on [1, M] and [1, N], Σ_q (q/φ(q)) Σ_{χ primitive} max … ≤ C(√(MN) + √(MQ) + √(NQ) + Q²) log x · ‖f‖ ‖g‖` | **a defect is already recorded.** `TypeIIBridge.lean` (Brief 62) and `docs/corrections.md` (2026-12-22, "the frozen type-II obligation misread the source bracket") record that the frozen bracket `√(MQ)` should be `Q√M` (and `√(NQ)` should be `Q√N`), by the glyph-level check of Koukoulopoulos' Theorem 26.6 (book page 283), the proof's expansion `√((M + Q²)(N + Q²))`, the book's Corollary 26.7, and the reviewer's numerical test (`review/independent_scoring/typeII-bracket-test.py`), whose rising ratios indicate **the frozen form is false for every constant**. The frozen form is strictly stronger than the theorem, since `√(MQ) ≤ Q√M` for `Q ≥ 1`. No Lean refutation exists | none | **believed false (Brief 62 numerical test), not refuted in Lean.** Superseded by `typeIICharacterSumCorrected_obligation`, which is proved (`typeIICharacterSumCorrected_holds`, constant 150). It is a premise only of `typeIICharacterSum_obligation_implies_corrected`, so nothing live depends on it. The Brief 112 row that read "no refutation found by inspection" was wrong to omit this. Open (as a frozen registration) |
| `RestrictionAwareSmallConductorInput` | `∀ c : ℕ → ℂ` fixed, `∀ A C ≥ 1, ∃ K > 0, ∃ x₀, ∀ x ≥ x₀, ∀ q ≤ (log x)^C, ∀ χ, ∀ r ≤ x, windowedMaxRestricted q x c χ r ≤ K x / (log x)^A` | the family is parameterised by `c`, and is **false for some `c`**: for `c ≡ 1`, `q = 1`, `r = 1` the windowed maximum is at least `x`, which exceeds `K x / (log x)^A` for large `x`. For the instance `c = Λ♭` no refutation was found | none | **a family, not a single statement**: it is false at `c ≡ 1` and must be read at a named `c`. No headline assumes it at a particular `c`; the live instance for `Λ♭` is `smallConductorInput_obligation`, which the baseline records `reduced` to Corollary 13.4. No refutation found at `Λ♭`; no witness. Open The library already records this: `docs/STATUS.md` §3.1 (row 715) says it is a predicate on a sequence, not a claim, and that its docstring notes it cannot hold for every sequence; its one instance is `smallConductorInput_obligation`. No corrections entry. |
| `smallConductorInput_obligation` | `∀ A C ≥ 1, ∃ K > 0, ∃ x₀, ∀ x ≥ x₀, ∀ U V, 1 ≤ U ≤ x, exp(√log x) ≤ V ≤ x, ∀ q ≤ (log x)^C, ∀ χ, ∀ r ≤ x, …` | the range `exp(√log x) ≤ V ≤ x` is non-empty for large `x`; `r = 0` is included and is handled in the proof (Brief 66) | none needed | reduced (to `corollary13_4_obligation`, hence to Siegel–Walfisz); the reduction is a theorem |
| `corollary13_4_obligation` | `∀ A C ≥ 1, ε ∈ (0, 1/2], ∃ K > 0, ∃ x₀, ∀ x ≥ x₀, ∀ q a m, q ≤ (log x)^C, ω(m) ≤ exp((log x)^{1−ε}) → \|Σ_{n ≤ x, n ≡ a (q), (n,m)=1} μ(n)\| ≤ K x/(log x)^A` | the hypothesis `ω(m) ≤ …` allows `m` to contain every prime up to about `exp((log x)^{1−ε})`; the sum is then over rough numbers, and Corollary 13.4 of the book covers exactly this (opened at page 135, Brief 66) | none | reduced (to Siegel–Walfisz, `corollary13_4_of_siegelWalfisz`); no refutation found |
| `theorem13_2_obligation` | `∀ ε J κ C, 0 < ε → 1 ≤ J → κ ∈ {0, −1} → ∃ K, ∀ f multiplicative, ∀ Q ≥ 2, ‖f‖ ≤ 1 → (prime-sum hypothesis for every A) → ∀ x ≥ exp((log Q)^{1+ε}), ‖Σ_{n ≤ x} f(n)‖ ≤ K x (log Q)^{J+1}/(log x)^{J+1−κ}` | the antecedent "prime-sum hypothesis for every `A`" is satisfiable by `f ≡ 0` and by `f = μ` at `κ = −1`, so the statement is not vacuous | `f = 0` (trivially) | reduced (to Siegel–Walfisz, `theorem13_2_obligation_of_siegelWalfisz`) |
| `primeInputForThm13_2` | `∀ M δ A > 0, ∃ C w₀, ∀ w ≥ w₀, ∀ q ≤ (log w)^M, ∀ χ, ∀ n₀ with ω(n₀) ≤ exp((log w)^{1−δ}), ‖Σ_{p ≤ w, (p,n₀)=1} χ(p) log p − 1_{χ=1} w‖ ≤ C w/(log w)^A` | no range is empty | none | reduced (to Siegel–Walfisz) |
| `pntLogPowerError` | `∀ A > 0, ∃ C, ∀ y ≥ 2, \|ψ(y) − y\| ≤ C y/(log y)^A` | none: the prime number theorem with log-power error | none | reduced (to Siegel–Walfisz, `pntLogPowerError_of_siegelWalfisz`) |
| `switchedDistribution_obligation` | `∀ j : Fin 2, ∀ A > 0, ∀ᶠ x, switchedRemSum j x ≤ x/(log x)^A` | no empty range; the bound is a remainder bound of the same kind as the proved Bombieri–Vinogradov | none | reduced (to Siegel–Walfisz, `switchedDistribution_of_siegelWalfisz`) |
| `switchedDistributionGen_obligation` | the same with parameters `(α, β)` | the statement holds only for some `(α, β)`: the proof carries the side condition `LE.le` (`switchedDistributionGen_of_siegelWalfisz`); the baseline's `other=[LE.le]` records it | none | machine status `proved` (a concluding theorem has no side condition: `switchedDistribution8_of_siegelWalfisz`); the general-`(α, β)` theorem carries the side condition `LE.le`, so the statement is **not** claimed for every `(α, β)` |
| `almostPrimeDistribution_obligation` | `∀ ε ∈ (0, 1/10), ∃ x₀, ∀ x ≥ x₀, ∀ lam well-factorable at level x^{1/2−ε}, \|msSwitchedWeightedRemSum …\| ≤ x/(log x)^{10}` (two parts) | no empty range | none | reduced (to Siegel–Walfisz) The stated difficulty is corrected in `docs/corrections.md` (Brief 71 entry): at level `x^{1/2−ε}` the reduced obligations follow from Siegel–Walfisz; the statement is unchanged. |
| `nonConcentration_obligation` | `∀ ε ∈ (0, 1/10), ∀ c > 0, ∃ x₀, ∀ x ≥ x₀, msBTotal ≤ (1 + c) msBValueCount` (two parts) | no empty range; the second factor is non-zero for large `x` | the proof itself | proved in the library (`nonConcentration_obligation_holds`, status `proved`) |
| `chenL3MissingSpan` | `ChenDistributionInputs → Nonempty ChenSieveOutputInput` | an implication; it would be vacuous only if `ChenDistributionInputs` were uninhabited, and its fields are the Brief 71 distribution inputs, which are proved from Siegel–Walfisz (so the antecedent is inhabited) | none | no refutation found by inspection; no witness. Open: its consequent is a structure of sieve outputs not constructed in the library |
| `ChenWeightedSieveInput` | `∃ z y : ℕ → ℕ, z ≤ y ∧ (eventually 2x + 1 < z(x) y(x)³) ∧ z → ∞ ∧ (eventually #exceptions < weighted sum)` | the first three conditions are jointly satisfiable (take `z(x) = ⌈x^{1/10}⌉`, `y(x) = x`); the fourth is the content | partial: first three conditions only | reduced (the baseline records it); no refutation found for the fourth |
| `SGDyadic` | `∃ c > 0, ∀ᶠ x, c x/(log x)² ≤ π_SG(2x) − π_SG(x)` | the statement is a lower bound for Sophie Germain primes in a dyadic interval, the form the Sophie Germain conjecture predicts; the quantifiers are in the correct order and no range is empty | none | no refutation found by inspection; no witness. **Not proved, and not known**: a witness would be a lower-bound theorem for Sophie Germain primes. Open |
| `Thm9Statement` | `∀ H group, ¬ Cyclic H → psiRatio H ≤ hlmF(minFac \|H\|)` | `tmp/b112_thm9.py` checks every non-cyclic abelian group of order at most 80 and every dihedral group `D_n`, `3 ≤ n ≤ 40`, in exact arithmetic: no counterexample, and equality at `Z₂ × Z₂` (`7/11`) and `Z₃ × Z₃` (`25/61`) | the equality cases | no refutation found; the extremal cases agree with the bound. Open as a formal statement (it is the paper's Theorem 9 input) |
| `bilinearDistribution_obligation` | `∃ C₁ C₂ C₃ > 0, ∀ U V Q R, 2 ≤ R ≤ Q, ∀ α β, (distribution hypothesis on β for r ≤ Q) → Σ_q max_a ‖bilinearDeviation‖ ≤ (C₁ Q + …) ‖α‖ ‖β‖` | the antecedent on `β` is satisfiable (`β = 0` satisfies it); the right-hand side is non-negative; for `U = 0` or `V = 0` both sides are `0` | `α = β = 0` | no refutation found by inspection; no witness beyond the trivial one. Open No library docstring or corrections entry records a defect (`CharacterObligations.lean`; `docs/STATUS.md` §3.1 (row 714) records that the project took the chapter-26 route instead, so nothing depends on it). |

## What this audit does not show

* A "no refutation found" row is not a verification. Each of those statements might still be false
  for a reason this audit did not look for.
* The corrected `wellFactorableLevelBounded_obligation` at `29/50` is the one that matters for
  the `3/11` count. It is true at `1/2` (so satisfiable), it would follow from an
  Elliott–Halberstam-type bound for `{2p + 1}` (our analysis, not a source), and it is stronger
  than the opened fixed-class single-split theorems (notes §66.1). It is open.
* None of this is evidence toward the Sophie Germain conjecture.
