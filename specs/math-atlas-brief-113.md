# Math Atlas: Brief 113

Restate H in the well-factorable form (candidate C2b) and re-derive the 3/11 count from it. The aim: H should ask only for what Iwaniec's sieve actually uses, so that Job 2, if it starts, aims at the weakest statement that suffices.

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

After Brief 112, Theorem 42 rests on `wellFactorableLevelBounded_obligation (29/50)` (call it **H₁**). H₁ is satisfiable (true for θ ≤ ½) but strong. It asks for **arbitrary** bounded coefficients at **one** split chosen in advance. Notes §66.1 found that, even for a fixed residue class, the published statements of that form stop at total levels 29/56 (BFI I Theorem 8, p. 208) and 11/21 (Maynard I Theorem 1.1, p. 3).

What the sieve consumes is narrower. `boxedRemainder_eq_sum_bilinear` and `boxRemainder_eq_sum_bilinear_gen` (`IwaniecSplit.lean`) write the boxed remainder as a sum over `σ ∈ sigSet D ε P` that does not depend on the split. Each σ-piece is a bilinear form at **any** split (M, N) with D ≤ MN, with coefficients `coefA`, `coefB` that depend on the split. A fixed weight with a factorisation at every split is the property BFI call **well factorable** (BFI I, definition p. 208). Their Theorem 10 (p. 209) is stated for such weights, at level x^{4/7−ε} for a fixed class.

**The restatement (C2b).** H₂ quantifies over weights λ that factor at every split, instead of over arbitrary coefficients at one split. Then:
- H₁ implies H₂ (a lemma in this brief), so H₂ is no stronger.
- The witness at θ ≤ ½ carries over.
- Theorem 42 is re-derived from H₂ using the per-piece factorisation the library already has.

**What it does not change, stated in advance.** For a fixed class, BFI's Theorem 10 reaches 4/7 ≈ 0.5714. The argument needs 0.5795 at θ = 29/50 (and about 0.578 at its computed minimum, notes §59.1). So **even H₂ for a fixed class is not covered by BFI Theorem 10.** It sits between BFI's 4/7 and the 7/12 and 3/5 of Maynard II, which concern narrower classes (Iwaniec's upper-bound weights; triply well-factorable weights). The records must say this plainly. H₂ is the right target shape, not a known theorem.

**Hard requirements:**
- **Additions only.** No frozen file edited. H₁ and its chain stay.
- **No new analytic mathematics.** The per-piece factorisation is the existing split lemma, re-packaged.
- H₂ stays **open** at 29/50. Nothing claims it is proved there.

## Read first

- `AGENTS.md`; notes §59.1, §66.1 (items 2 and 4, C2b), §67; `docs/hypothesis_audit.md`.
- `WellFactorableHypBounded.lean` (H₁), `WellFactorableHalf.lean` (the θ ≤ ½ witness), `ChenCount311Bounded.lean`.
- `IwaniecSplit.lean`: `bilinear_sigma_eq` (the per-σ identity), `boxRemainder_eq_sum_bilinear_gen`, `boxedRemainderLower_eq_sum_bilinear`, `lenM`, `lenN`, `card_sigSet_le`.
- `IwaniecInstance.lean`: the presift by the primes `Q₀` below w (the `shiftCoef` and `bilinear_shift` step, lengths `(∏Q₀)·lenM` and `lenN`); `ChenMainTermsWF.lean`: where the hypothesis is applied.
- BFI I, p. 208 (the definition of well factorable) and p. 209 (Theorem 10), from the Brief 103 copy under `tmp/`.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-112` tag** (at `e64205d`), and verify `master` and the tags `brief-65` to `brief-112` with `git ls-remote`. Create `brief-113` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-113.md`;
- `review/independent_scoring/brief-112-scoring-results.md`;
- the paper at v59 (md and docx, already modified in the working tree).

v59 re-points Theorem 42 at `chenCount311_lower_of_bounded` and Hypothesis (WF_θ) at H₁, with the bound 0 < ε < θ. The fidelity check should agree with it after T0. Report if it does not.

## WS0. Two records fixes from the Brief 112 scoring (own commit)

1. **`docs/hypothesis_audit.md`, the `typeIICharacterSum_obligation` row.** It says "no refutation found by inspection". But `TypeIIBridge.lean` (Brief 62) records that this frozen form misreads the source bracket and that a numerical test indicates it is false for every constant. Rewrite the verdict: believed false (Brief 62 numerical test), not refuted in Lean; superseded by `typeIICharacterSumCorrected_obligation`, which is proved; a premise only of `typeIICharacterSum_obligation_implies_corrected`. Also **search every other row** for a library docstring or a `docs/corrections.md` entry that already records a defect, and cite it.
2. **The `largeSieve_obligation` row** cites the Montgomery–Vaughan constant from memory. Source it: open Montgomery and Vaughan, "The large sieve", Mathematika 20 (1973), or a text that states their theorem with its constant (Iwaniec–Kowalski, *Analytic Number Theory*, Theorem 7.7; or the project's existing `docs/sg_large_sieve.md` if it already cites a page). Give the page. If no source opens, say so in the row.

## WS1. The well-factorable class and H₂ (own commit)

New file `lean/PsiQ2/SophieGermain/LowerBound/WellFactorableWeights.lean`:
1. **The class.** A predicate saying that λ : ℕ → ℝ is well factorable at level exponent `t` for `x`, with sifting limit `z`: for **every** μ with `0 ≤ μ ≤ t`, there are `a`, `b` with `IwaniecCoeff z ⌈x^μ⌉ a` and `IwaniecCoeff z ⌈x^{t−μ}⌉ b` such that for every d, λ d = Σ over m < ⌈x^μ⌉ and coprime n < ⌈x^{t−μ}⌉ with mn = d of a_m b_n. This is BFI's definition (p. 208) with real exponents, Iwaniec's support conditions and the coprimality filter of `bilinearRemainder`.
   - Choose the endpoint convention (closed `0 ≤ μ ≤ t`, or open) and the exact lengths so that WS3 can supply the factorisations. If the library's lengths (`lenM` carries a factor `D^ε` and the exponent `1 + η`; the presift multiplies by `∏Q₀`) force a different parametrisation, use one that fits, document the choice, and keep it as close to BFI as the fit allows.
2. **H₂ = `wellFactorableWeights_obligation (θ : ℝ) : Prop`.** For every ε with `0 < ε < θ` and every A > 0 there are C > 0 and x₀ such that for every x ≥ x₀, every `z ≤ x^{(θ−ε)/2}`, and every λ well factorable at level exponent `θ − ε` with sifting limit z,
   |Σ_d λ(d) · msRemainder x d| ≤ C · msLogWeightSum x / (log x)^A.
   - State the d-range explicitly (d below the product of the lengths), so that the sum is finite and matches the bilinear form.
   - The docstring cites BFI I (p. 208 definition, p. 209 Theorem 10). It says that the fixed-class analogue is known at 4/7 and that 29/50 is above it. It says H₂ is open.
3. Register H₂: `kind=obligation`, `status=open`, with a row in `docs/hypothesis_audit.md` (the `check_records` gate requires it).

## WS2. H₁ implies H₂, and the witness carries over (own commit)

1. `theorem wellFactorableWeights_of_bounded {θ : ℝ} (h : wellFactorableLevelBounded_obligation θ) : wellFactorableWeights_obligation θ`. Take the μ that H₁ provides, factor λ at that μ, and rewrite Σ λ r as the bilinear form. This is the machine-checked statement that H₂ is no stronger than H₁.
2. `theorem wellFactorableWeights_of_le_half {θ : ℝ} (hθ : θ ≤ 1 / 2) : wellFactorableWeights_obligation θ`, by composing with `wellFactorableLevelBounded_of_le_half`. As in Brief 112, keep the side condition so the audit does not read H₂ as proved.
3. If the endpoint or length conventions of WS1 make item 1 fail (for example if H₁'s μ is strictly inside (0, θ − ε) but the class's split range differs), adjust the WS1 convention, not the proof. If no convention serves both item 1 and WS3, **stop and report** which requirement conflicts.

## WS3. The sieve's weights are well factorable, and the count from H₂ (own commit)

1. **The per-piece lemma.** For each σ ∈ `sigSet D ε P`, the σ-piece of the lower boxed weight (after the presift by `Q₀` and the sign `(−1)^{|T|}`, exactly as `IwaniecInstance.lean` uses it) is well factorable in the WS1 sense at the level exponent the instance needs. Use `bilinear_sigma_eq` and the split lemma at each μ; the coefficients at each split are the existing `coefA`, `coefB`, shifted as in `bilinear_shift`. This is a re-packaging of proved lemmas. **If it needs a new combinatorial argument, stop and report what is missing before writing it.**
2. **The decomposition.** The presifted lower remainder of the instance equals a sum, over a finite index set whose size is bounded in terms of ε and w only, of Σ_d λ_i(d) · msRemainder x d with each λ_i well factorable. Use `card_sigSet_le` and the number of subsets T of `Q₀`.
3. **The chain.** New declarations ending in
   `chenCount311_lower_of_wf (hH : wellFactorableWeights_obligation (29 / 50)) : ∃ X₀, …`
   with **exactly** the conclusion of `chenCount311_lower_of_bounded`, plus `chenCount311_lower_of_wf_omega`. The bound on the remainder now applies H₂ once per λ_i and sums with the bounded count. Reuse every lemma that does not mention the hypothesis.
4. Check that the conclusions match by `rfl` in scratch, as in Brief 112. `#print axioms` for both headlines: only `propext`, `Classical.choice`, `Quot.sound`. Add them to `AxiomAudit`.
5. Report the line count. Expected: a few hundred lines for items 1–3. If it is far larger, stop and report before writing it.

## WS4. Fidelity of H₂ against the source (own commit)

Notes §68.1. Clause by clause, H₂ against BFI I (p. 208 definition, p. 209 Theorem 10, from the opened copy):
- the definition of well factorable: BFI's `Q₁Q₂ = Q` with real Q against our real exponents with ceilings, the bound |λᵢ| ≤ 1, the support on [1, Qᵢ], and our extra squarefree, odd and z-smooth support and coprimality;
- the remainder: BFI's Δ(x; q, a) for primes up to x in the class a against our `msRemainder` for {2p + 1} on (x, 2x];
- the error: x/(log x)^A against `C·msLogWeightSum/(log x)^A`;
- the level: x^{4/7−ε} against x^{θ−ε} at θ = 29/50.

Then state, for **a fixed class**, what H₂_fixed(a) at 29/50 would need beyond Theorem 10: the level gap from 4/7 to 0.5795. Say whether any opened source covers that gap for the **lower** linear-sieve weights; Maynard II Theorem 1.2 and Lichtman 2309.08522 cover only the cases they state, so cite pages. Expected verdict: not settled. **Our analysis, labelled:** what level the 3/11 argument would need if H₂ were only available at 4/7, that is, whether any exponent between 13/96 and 3/11 follows from H₂ at θ = 4/7. Do this by interval computation, as notes §59.1 did, not in Lean. Report the largest exponent at the full budget.

## WS5. Records and freeze

- **Notes §68:**
  - H₂;
  - H₁ ⇒ H₂;
  - the witness at θ ≤ ½;
  - the per-piece lemma;
  - the new chain;
  - WS4's fidelity, the fixed-class gap, and the 4/7 computation;
  - one paragraph on the state: Theorem 42 now rests on the weakest of the project's three forms of the hypothesis. That form is open, and above the published fixed-class level.
- **`docs/hypothesis_audit.md`:** the H₂ row (prefix, refutation attempt, witness `wellFactorableWeights_of_le_half`, verdict).
- **`README`, `STATUS`, `RELEASE_CANDIDATE.md`, the endpoint map, the fidelity map:**
  - the conditional headline is now `chenCount311_lower_of_wf`;
  - `chenCount311_lower_of_bounded` stays listed as valid but under a stronger premise;
  - `chenCount311_lower_of` stays listed as superseded and vacuous;
  - the fidelity map points Theorem 42 at the new headline and Hypothesis (WF_θ) at H₂.

  The paper's wording will then differ until v60. Report it; do not edit the paper.
- A new fingerprint file for the new declarations, wired into `check.sh`; the baseline is regenerated with additions only.
- `CHECK_EXIT:0`.
- Commit every records edit before the freeze. The local tag `brief-113`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.**

## Stop rules

- **No change** to any existing `.lean` file except `AxiomAudit.lean` (appended), the `check.sh` wiring and the obligation-audit import.
- **Never claim** that H₂ holds at 29/50, that it follows from a published theorem even for a fixed class, or that the 3/11 count is unconditional.
- Stop and report if WS2 and WS3 need incompatible conventions, if WS3 needs a new combinatorial argument, or if any new chain is far larger than expected.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. No apostrophe-suffixed names.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`. Never commit any copy of a paper.
- No posting, no emails to authors. Do not bump mathlib, and never build mathlib from source.

## Report

- WS0: the two rows as rewritten, and any other row that gained a citation.
- WS1: the class and H₂ (printed), and the conventions chosen, with reasons.
- WS2: both theorems (`#check` printed).
- WS3: the per-piece lemma, the decomposition, the new headlines (`#check` printed), line counts and axioms.
- WS4: the clause table, the fixed-class gap, and the interval computation at θ = 4/7 (the largest exponent).
- Freeze results, commit hashes, and the local tag.
