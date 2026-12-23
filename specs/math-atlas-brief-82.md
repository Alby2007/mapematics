# Math Atlas: Brief 82

The linear sieve, part 6: the assembly: `linearSieve_proved`, and Chen's argument for 2p + 1 on Siegel–Walfisz alone

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Briefs 77–81 proved, unconditionally:
- **the reduction** X·G⁻ − R ≤ S ≤ X·G⁺ + R (`siftedSum_le_rosser`, `siftedSum_ge_rosser`, `rosserRem_le_axiom3`);
- **the main terms:** G⁺ ≤ V(z)(𝔽(s) + 29600ε) for s ≥ 1, and G⁻ ≥ V(z)(𝕗(s) − 29600ε) for s ≥ 2 (`rosserG_upper_le`, `rosserG_lower_ge`). Their hypotheses: P primes below z; 0 ≤ δ < 1; 0 ≤ ε ≤ 1/150; and `Vb P δ u ≤ (1+ε)(log v/log u)·Vb P δ v` for all 1 < u ≤ v;
- **the identification:** 𝔽 = 2e^γ·`sieveF0` on [1, 5] and 𝕗 = 2e^γ·`sieveSmallF0` on [2, 6] (`FF_eq_sieveF0`, `ff_eq_sieveSmallF0`), with 𝔽 and 𝕗 continuous.

This brief is **Stage E**. It combines them into

```
theorem linearSieve_proved : linearSieve_obligation
```

and then into the corollary

```
theorem exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz
    (hSW : siegelWalfisz_obligation) :
    ∀ P₀ : ℕ, ∃ p, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1)
```

with premises exactly [siegelWalfisz_obligation]. `linearSieve_obligation` becomes **proved** in the registry.

**The honesty frame:**
- After this brief, Chen's argument for 2p + 1 is machine-checked conditional on the Siegel–Walfisz theorem alone. That theorem is not proved here, and it is ineffective.
- The result is known; the formalisation is the contribution.
- It is not about Sophie Germain primes. Brun's survivor bound remains the only unconditional lower bound.

## The assembly on paper (reviewer's outline; WS0 makes it complete)

Fix a family satisfying `LinearSieveHyp N a P δ X y u C`, and fix η > 0.

**E0. Choices, independent of x.**
- ε = min(1/150, η/K₀), for an absolute K₀ fixed in WS0 to absorb 29600, 2e^γ and the continuity and remainder slack.
- w = w(C, ε) ≥ 2, large enough that:
  - C/log w ≤ ε/3;
  - (1 + C/log y₁)·(log u/log y₁) ≤ 1 + ε whenever w ≤ u and u − 1 < y₁ < u (the boundary slack below).
- M = 4^w, which bounds ∏Q₀ by mathlib's `primorial_le_4_pow`.

**E1. Removing the small primes (finite algebra).** Let Q₀ = P(x) ∩ [1, w) and P′ = P(x) \ Q₀. Put:
- a′(n) = a(n)·1[(n, ∏Q₀) = 1];
- X′ = X·∏_{Q₀}(1 − δ);
- r′_S = Σ_{T⊆Q₀}(−1)^{|T|} r_{S∪T}, for S ⊆ P′.

Then:
- `siftedSum a N P = siftedSum a′ N P′`;
- the Axiom 1 identity holds for (a′, X′, r′);
- X′·V(P′) = X·V(P);
- for every level D′: Σ_{S⊆P′, ∏S<D′} |r′_S| ≤ Σ_{S′⊆P, ∏S′<D′·∏Q₀} |r_{S′}|, by inclusion–exclusion and the injectivity of (S, T) ↦ S ∪ T for disjoint S and T.

**E2. The (1 + ε) condition on P′, from (Ax2).** For 1 < u ≤ v: `Vb P′ δ u ≤ (1+ε)(log v/log u)·Vb P′ δ v`.
- **For u ≤ w:** Vb P′ δ u = 1. Reduce to u = w: Vb P′ δ w ≤ (1+ε)(log v/log w)·Vb P′ δ v, and log v/log w ≤ log v/log u.
- **For u ≥ w:** the primes of P′ in [u, v) lie in (y₁, v] for any y₁ ∈ (u − 1, u) with y₁ ≥ 3/2, since primes are integers. (Ax2) gives the product ≤ (1 + C/log y₁)·log v/log y₁, and E0's choice of w turns this into ≤ (1 + ε)·log v/log u. Adding primes only increases the product, since each factor (1 − δ)⁻¹ ≥ 1.

**E3. The level and the endpoints.** Take z = y + 1/2, so that every p ∈ P′ is below z, and D′ = y^u/M. Let s′ = log D′/log z. Then s′ < u and s′ → u. Eventually:
- D′ > 1;
- for the lower bound with u > 2, every p ∈ P′ is below D′ (since p ≤ y < D′).

The cases:
- **The upper bound for 1 < u ≤ 5:** eventually s′ ≥ 1. Apply the reduction and `rosserG_upper_le` to (a′, P′, D′), then the continuity of 𝔽 at u with `FF_eq_sieveF0`.
- **The upper bound at u = 1:** here s′ < 1 always. Sift only the primes of P′ below z₀ = D′, which only enlarges S. The main-term bound then applies with s = 1, so S ≤ X′·V(P′ ∩ [1, D′))·(𝔽(1) + 29600ε) + R′. E2 gives V(P′ ∩ [1, D′)) ≤ (1 + ε)(log z/log D′)·V(P′), and (log z/log D′) → 1, with 𝔽(1) = 2e^γ·`sieveF0 1`.
- **The lower bound for 2 < u ≤ 6:** eventually s′ ≥ 2. Apply the reduction and `rosserG_lower_ge`, then the continuity of 𝕗 with `ff_eq_sieveSmallF0`.
- **The lower bound at u = 2:** `sieveSmallF0 2` = 0, so the claim is X·V·(−η) ≤ S, which is trivial since S ≥ 0 and X·V ≥ 0 eventually.

**E4. The remainder.** By E1 and E3, R′ ≤ the (Ax3) sum over ∏S′ ≤ y^u, which is at most X/(log X)² eventually (A = 2). By (Ax2) from 3/2 to y, V(P) ≥ c_C/log y, with c_C = log(3/2)/(1 + C/log(3/2)). Since y^u ≤ X with u ≥ 1, log y ≤ log X. So R′/(X·V) ≤ 1/(c_C·log X) → 0. Also X → ∞, so X > 0 and X′ ≥ 0 eventually.

**E5. Collecting the errors.** In each case the difference from X·V·(2e^γF₀(u) ± η) is at most:
- X·V·29600ε, from the main terms, or (1 + ε) times it at u = 1;
- the continuity gap |𝔽(s′) − 𝔽(u)| (or the same for 𝕗), times X·V;
- R′.

Each is below (η/3)·X·V eventually.

**The honesty of the reductions.** This brief formalises the paper reductions 3–5 of the reviewer's hypothesis-fidelity audit. After it, those reductions are no longer paper arguments.

## Read first

- `AGENTS.md`.
- `review/independent_scoring/hypothesis-fidelity-audit.md` §1 (reductions 1–6).
- `review/independent_scoring/brief-81-scoring-results.md`, which records the reviewer's satisfiability check of the dimension hypothesis.
- §34.2 (E1–E4) and §38 of `docs/sg_character_large_sieve.md`.
- `LinearSieve.lean`: the obligation, `LinearSieveHyp`, `LinearSieveConcl`, `siftedSum`, `divSum`, `sieveRemainder`, `sieveV`.
- `RosserWeights.lean`, `LinearSieveMain.lean`, `LinearSieveFF.lean`, `LinearSieveConst.lean`.
- `SwitchedBV.lean`, for the Brief 76 endpoint `exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz`.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-81` tag** (at `5061df5`), and verify `master` and the tags `brief-65` to `brief-81` with `git ls-remote`. Create `brief-82` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (two commits)

1. **One commit, unchanged:**
   - `specs/math-atlas-brief-82.md`;
   - `review/independent_scoring/brief-81-scoring-results.md`;
   - the paper `.md` and `.docx` (version 44).
2. **A records commit.** In `docs/corrections.md` (Source notes), record that Lemma 7 of arXiv 2007.08774, the partial-summation inequality, as printed, omits the hypothesis Φ(w) ≥ 0. It fails for Φ ≡ −1; Brief 81 assumes the hypothesis, and it holds in every use. Skip this if it is already recorded, and say so.

## WS0. The paper proof (own commit, before any Lean)

In §39.1 of the notes, write E0–E5 above as a complete chain, with:
- K₀ fixed;
- the exact choice of w(C, ε), with the inequality for the boundary slack (log u/log y₁ for y₁ ∈ (u − 1, u), u ≥ w) proved on paper;
- the "eventually" thresholds for each case.

For each step, cite the Lean declarations it will use. If any step does not close, stop after WS0 and report.

## WS1. Removing the small primes (E1) (own commits)

New file `lean/PsiQ2/SophieGermain/LowerBound/LinearSieveProof.lean`. Earlier files are frozen.

Headlines, each with no premises beyond its stated hypotheses:
- the sifted-sum identity;
- the Axiom 1 identity for (a′, X′, r′);
- X′·V(P′) = X·V(P);
- the remainder comparison.

## WS2. The dimension condition on P′ (E2) (own commit)

From (Ax2), for the fixed w of E0, prove the exact hypothesis `hdim` of `rosserG_upper_le` and `rosserG_lower_ge` for P′. Make the boundary-slack step its own lemma.

## WS3. The cases (E3–E5) (own commits)

Four lemmas: the upper bound for 1 < u ≤ 5, the upper bound at u = 1, the lower bound for 2 < u ≤ 6, and the lower bound at u = 2. Each concludes the corresponding half of `LinearSieveConcl` for the family. Also prove the lower bound on V and the remainder-to-zero lemma (E4) as separate lemmas.

## WS4. The theorem and the corollary (own commit)

```
theorem linearSieve_proved : linearSieve_obligation

theorem exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz
    (hSW : siegelWalfisz_obligation) :
    ∀ P₀ : ℕ, ∃ p, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1) :=
  exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz linearSieve_proved hSW
```

Name and namespace them as you judge best, and report the names.

## WS5. Audit, records and freeze

**Audit.**
- `linearSieve_obligation` changes status from **open to proved**, with a `HYP_CONCLUDED_BY` line for `linearSieve_proved` with premises=[]. Follow the existing convention for obligations proved outright (for example `nonConcentration_obligation`, `characterLargeSieve_obligation`).
- New headlines: `linearSieve_proved` (premises=[]) and the corollary (premises exactly [siegelWalfisz_obligation]).
- The status change is the only change to an existing line of the baseline; report it exactly.
- Regenerate the baseline deliberately.

**Records.**
- §39 of the notes.
- `docs/linear_sieve_plan.md`: mark the programme complete.
- `docs/STATUS.md`: the registry; the honest status sentence ("Chen's argument for 2p + 1 is machine-checked conditional on the Siegel–Walfisz theorem alone, which is not proved here and is ineffective"); the paper map.
- `docs/chen_positivity_plan.md`: a final status.
- The notebook, the route note, `docs/INDEX.md`, `ARCHITECTURE.md`.
- **The README:** replace the Brief 76 sentence with one stating that Chen's argument for 2p + 1 is machine-checked conditional on the Siegel–Walfisz theorem alone, that the linear sieve is now proved in the library, and that the result is known (a formalisation, not a new theorem). Update the latest-frozen-brief line.

**Freeze.**
- `FINGERPRINT_brief82.txt`, wired into `check.sh`.
- The axiom audit extended (standard three only), with no apostrophe names.
- `CHECK_EXIT:0`.
- **Commit every records edit before the freeze.**
- The local tag `brief-82`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules and partial delivery

- **WS0:** a hard stop if any step fails on paper.
- **Order:** WS1 → WS2 → WS3 → WS4. If one stalls, freeze what compiles, with the obligation still open, and record the exact remaining goal. **Never edit, weaken or re-register `linearSieve_obligation`.** If the registered statement turns out unprovable as written, stop and report with the reason.
- **Never add a premise** to `linearSieve_proved`.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-82-stall.md` with the verbatim goal.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never edit fingerprint-pinned statements or frozen documents; errata go in `docs/corrections.md`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources.
- Nothing is called new, novel or a discovery. No posting. Do not bump mathlib.

## Out of scope

- Siegel–Walfisz.
- Effectivity.
- The paper (the reviewer updates it).

## Report

- WS0: K₀, w(C, ε), and the eventual thresholds.
- The headline statements of E1–E5, `linearSieve_proved` and the corollary, with premise lists.
- The obligation-baseline diff, including the status change verbatim.
- Line count against the estimate: 1500–2500.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
