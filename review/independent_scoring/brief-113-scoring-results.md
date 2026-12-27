# Brief 113: independent scoring results

Reviewer: Claude (independent instance). Fresh clone at `/tmp/mp`, `origin/master` = `6997785`.

## Verdict

**Full marks.** Theorem 42 now rests on H₂ (`wellFactorableWeights_obligation (29/50)`), the weakest of the project's three forms of the hypothesis. H₂ is satisfiable (true for θ ≤ ½), implied by H₁, and stated over weights that factor at every split in a window. The sieve's own pieces were shown to be such weights by repackaging existing lemmas, with no new combinatorics. The records say plainly that H₂ is open and above BFI's fixed-class 4/7.

## Checks

| Check | Result |
|---|---|
| History | linear from `e64205d`, 7 commits, 0 merges |
| T0 `e75452f` | spec and Brief 112 scoring byte-identical (`cmp`); paper md and docx sha256 identical to the device v59 (and the docx to the Downloads copy `… 59.docx`); paper unchanged after T0 |
| Lean changes | added `WellFactorableWeights.lean`, `WellFactorableWeightsChain.lean`, `ChenCount311WF.lean`, `Audit/ObligationAuditBrief113.lean`; modified only `AxiomAudit.lean`, `check.sh`, `scripts/obligation_audit.lean` (wiring) |
| `lake build` | 18845 jobs, OK |
| `check.sh` | `PsiQ2 integrity checks passed`, `CHECK_EXIT:0`; fidelity 56 items, 281 section-10 names, up to date |

## My own Lean checks (`/tmp/fx113.lean`)

- **Same conclusion:** `type_of% (chenCount311_lower_of_bounded h) = type_of% (chenCount311_lower_of_wf h2)` and the same for the Ω forms, both by `rfl`.
- **Satisfiable:** `theorem sat2 : wellFactorableWeights_obligation (1/2) := wellFactorableWeights_of_le_half le_rfl`, with the standard three axioms.
- **The class is not empty:** `λ = 0` is `WellFactorableAt` for every x, t, τ, z (proved in scratch).
- **Axioms** of `chenCount311_lower_of_wf` and `_omega`: the standard three.

## The margin τ, checked

H₂ is `∀ ε ∈ (0, θ), ∃ τ ∈ (0, (θ−ε)/2], ∀ A, ∃ C x₀, ∀ x ≥ x₀, ∀ z ≤ x^{(θ−ε)/2}, ∀ λ WellFactorableAt x (θ−ε) τ z, |Σ_{d<⌈x^{θ−ε}⌉} λ(d) r(d)| ≤ C·X/(log x)^A`. Because τ is chosen by the hypothesis, a small τ makes H₂ weaker (more splits demanded of λ). So the consumer must cope with any τ. I checked that it does: `chenMainGenWFW_lower` takes τ from H₂ first and then chooses the box parameter ε ≤ min(τ, εH)/(4θ′) through `boxMainError_small_cap`. Only then does it build the weights, so the sieve's pieces fit every split in [τ, θ − εH − τ]. This is legitimate, and the main-term error is still made smaller than η. `wellFactorableWeights_of_bounded` takes τ = min(μ, θ − ε − μ), which contains H₁'s μ. Correct.

## WS0 and WS4

- The `typeIICharacterSum_obligation` row now records the Brief 62 finding; three other rows gained citations. The large-sieve row is sourced to Montgomery (chapter 19, Corollary 19.6), with the original paper not opened. I did not reopen it.
- WS4's direction finding is right as I read the definitions: the window makes H₂'s class wider than BFI's, and the squarefree, odd, z-smooth support makes it narrower. So no theorem stated for BFI's class implies H₂ directly, even for a fixed class and before the level gap.
- The interval computation at θ = 4/7 (largest α about 0.267 on the formal grid, about 0.270 with exact densities, full budget) I did **not** recompute; it is labelled our analysis and floating point in the search. My holdout guess was 0.25 to 0.26: low by about 0.01.

## Against my expectations

| Prediction | Outcome |
|---|---|
| typeII row fixed (~85%); another row cited (~40%) | hit; hit (three) |
| Large-sieve constant sourced with a page (~60%) | hit (Montgomery, Cor. 19.6) |
| Non-BFI parametrisation needed (~70%) | hit: the window margin τ |
| H₁ ⇒ H₂ goes through (~85%) | hit |
| Per-piece lemma a repackaging (~65%) | hit, no new combinatorics |
| Full chain lands (~60%) | hit, 683 lines over three files |
| Fixed-class gap not settled (~85%) | hit |
| 4/7 exponent 0.25 to 0.26 | about 0.267 to 0.272, slightly above my range |

## Paper v60 (reviewer)

On the device, uncommitted for the next T0; Downloads `… 60.docx`; pp. 24–25 render-checked; 0 nested sub/sup, 0 em dashes.
- **Hypothesis (WF_θ)** restated as H₂: "factorable at the split μ" defined, the window τ ≤ μ ≤ t − τ, the sum over d < ⌈x^t⌉.
- **Proof sketch:** the weights do not depend on the split and are factorable at every split in the window.
- **Remark:** the single-split sentence replaced by "well factorable in the sense of [20], within a window and with squarefree support; [20, Theorem 10]'s x^{4/7−ε} is below x^{29/50}", plus the 4/7 computation (exponent about 0.267, by interval computation, not in Lean).
- **§10:** tag brief-113; Theorem 42 cites `chenCount311_lower_of_wf` and `_omega`, `wellFactorableWeights_obligation`, `wellFactorableWeights_of_le_half`, `piece_wf`, and `chenMainGenWFW_lower` in place of the old `chenMainGenWF_lower` (which takes the refuted H).
