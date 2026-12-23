# Math Atlas: Brief 65

The Bombieri–Vinogradov assembly, conditional on the small-conductor input

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

This is an **assembly brief**. Every piece of Koukoulopoulos' proof of the Bombieri–Vinogradov theorem (GSM 203, ch. 26) is now machine-checked, except the small-conductor input and the assembly itself:

- the type-II half for Λ♭: Corollary 26.7 (`corollary26_7_holds`, Brief 63);
- the type-I half for Λ♯ and Λ_{≤U}: Theorem 26.2 and Corollary 26.3, with the summed forms (26.7) and (26.9) (`TypeI.lean`, Brief 64);
- the small-conductor input, Theorem 26.4. This stays a **named, unproved obligation**, `smallConductorInput_obligation` (Brief 60, frozen in `KFrameInterface.lean`). Its proof needs Siegel–Walfisz-strength input and is ineffective.

This brief assembles them (book pp. 282–286) into **one conditional theorem**: the Bombieri–Vinogradov bound for Λ, assuming exactly `smallConductorInput_obligation` and nothing else.

**The honesty frame, stated in full for this brief:**

- The theorem is **conditional**. Its one hypothesis is a genuine analytic statement that the project has not proved and does not claim.
- It is a distribution statement about primes, *given* that hypothesis. Without it, nothing about primes in progressions is proved.
- It is **not** the Sophie Germain conjecture, and not evidence for it.
- It does **not** discharge `wellFactorableBV_obligation`, `typeI_obligation` or any Chen-chain input. Those are different shapes for a different sequence.
- The Brun survivor lower bound remains the project's only unconditional lower-bound result.

## Read first

- `AGENTS.md`.
- `docs/sg_character_large_sieve.md`:
  - §15.2 (Theorem 26.4 and the delegation chain);
  - §18.4 (the book's deduction, pp. 284–286, as already traced);
  - §19 (Brief 63) and §20 (Brief 64).
- The Lean files `KFrameInterface.lean`, `Vaughan.lean`, `TypeI.lean`, `ConductorReorganization.lean`, `CoprimeReduction.lean` and `DivisorArithmetic.lean`.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Push the preceding state

Verify `git status`. Only the T0 files may be uncommitted. Push `master` (never force); if the push is rejected, stop and report. Push the `brief-64` tag (at `3372b8d6415891e7a84ff81da2d187c4b73ce759`) and verify both with `git ls-remote`. Create this brief's tag `brief-65` locally at the end and **do not push it**. Push `master` at the end.

## T0. Housekeeping (own commit)

Commit these unchanged, in one commit:

- `specs/math-atlas-brief-65.md`;
- `review/independent_scoring/brief-64-scoring-results.md`;
- the reviewer's paper update `paper/Sophie Germain primes and the arithmetic input.md` and `.docx` (Theorem 27).

## WS0. Source extraction (own commit, before any Lean)

Record verbatim, with book page and PDF index, in a new §21.1 of the large-sieve notes:

1. **The Bombieri–Vinogradov theorem as the book states it.** Give its number, whether it is stated with Δ_Λ (the coprime mean) or with ψ(y)/φ(q) or y/φ(q), the range of Q (the exponent B in Q ≤ √x/(log x)^B), and whether the maximum is over y ≤ x.
2. **The reduction (26.5)–(26.6) and (26.10)–(26.13)**: how Δ_{Λ♭} is expanded in characters, how characters are reduced to primitive inducers with the coprimality restriction, where the conductor split at (log x)^C sits, how the small conductors use Theorem 26.4 (and the count of (d, χ) pairs), and how the large conductors are regrouped q = dm with φ(q) ≥ φ(d)φ(m) into T_m(x; Q/m).
3. **The parameter choice**: C = A + 4, U = V = e^{√log x}, and the final exponent.
4. **Whether the book's maximum over y uses [√x, x] for Λ♭**, and how it treats y < √x.

**The project formalises the Δ_Λ form.** If the book states the theorem with ψ(y)/φ(q) or y/φ(q), passing between the forms needs prime-number-theorem input that the project does not have. In that case prove the Δ_Λ form, record the difference, and **do not** add a PNT hypothesis. The book wins on every other detail.

## WS1. The character expansion and conductor reduction for Δ (own commits)

New file `lean/PsiQ2/SophieGermain/LowerBound/BVAssembly.lean`. Reuse `apDiscrepancy` and `maxDiscrepancy` from `TypeI.lean`, `lambdaFlat`, `windowedMaxRestricted` and `maxTruncatedCharSum` from `KFrameInterface.lean`, and the conductor machinery from Briefs 53–54. All Brief 60–64 files are frozen: add new declarations in the new file only.

1. **Linearity**:
   - Δ_{f+g} = Δ_f + Δ_g and Δ_{cf} = cΔ_f;
   - the decomposition Λ = Λ_{≤U} + `lambdaSharpBook` + `lambdaFlat`, using `vaughan_identity` and the definition of `lambdaSharpBook`;
   - hence |Δ_Λ| ≤ |Δ_{Λ_{≤U}}| + |Δ_{Λ♯}| + |Δ_{Λ♭}|.
2. **Character expansion**: for (a, q) = 1,

   Δ_f(y; q, a) = (1/φ(q)) Σ_{χ ≠ χ₀} χ̄(a) Σ_{n≤y} f(n)χ(n),

   so |Δ_f| ≤ (1/φ(q)) Σ_{χ ≠ χ₀} |Σ_{n≤y} f(n)χ(n)|. Use orthogonality; `character_expansion_at_unit` in `CoprimeReduction.lean` is close. The principal character's contribution is exactly the coprime mean.
3. **Reduction to primitive characters with the restriction inside.** A character χ mod q induced by the primitive χ* mod d gives Σ_{n≤y} f(n)χ(n) = Σ_{n≤y} f(n)χ*(n)1_{(n,q)=1}. Use `changeLevel_apply_eq_primitive_mul_detector`. Since χ* kills n with (n, d) > 1, the restriction can be taken as 1_{(n,m)=1} with q = dm. Record the exact form you use.
4. **Regrouping by conductor.** Summing over q ≤ Q and all non-principal χ mod q, regroup as a sum over m and over primitive characters of conductor d > 1 with dm ≤ Q, using φ(dm) ≥ φ(d)φ(m). The machine-checked `conductorReorganization_allQ` is the model, and it may be reusable directly.

## WS2. Small y, small conductors, large conductors (own commits)

Fix A ≥ 1. Let L = (log x)^C with C to be chosen.

1. **Small y (y < √x) for Λ♭.** Trivially |Δ_{Λ♭}(y; q, a)| ≤ 2 Σ_{n≤√x} |Λ♭(n)| ≤ 2√x·(log x)², since |Λ♭(n)| ≤ Σ_{kℓ=n} log k. Summed over q ≤ Q this gives ≤ 2Q√x(log x)². If the book handles this differently, follow the book.
2. **Small conductors (1 < d ≤ L).** For y ∈ [√x, x], apply **`smallConductorInput_obligation` as a hypothesis** at exponent A′ (to be chosen), with r = m ≤ Q ≤ x and modulus d ≤ L. There are at most L² pairs (d, χ*), and Σ_{m≤Q} 1/φ(m) ≤ e(1 + log Q) (Brief 54, `DivisorArithmetic.lean`). The total is ≤ K·L²·e(1 + log Q)·x/(log x)^{A′}. Choose A′ = A + 2C + 2.
3. **Large conductors (d > L).** Use dyadic shells d ∈ (2^{j−1}, 2^j] with 2^j > L. On a shell, 1/φ(d) ≤ (d/φ(d))/2^{j−1}. Apply `corollary26_7_holds` with Q replaced by 2^j and r = m, restricting to the shell since every term is nonnegative. Sum the shells using:
   - Σ 2^{−j} ≤ 2/L;
   - at most log₂ x shells;
   - Σ 2^j ≤ 4Q/m.

   Then sum over m with Σ 1/φ(m) ≤ e(1 + log Q). The result is ≤ C′·(x/L + x(log x)/√U + x(log x)/√V + Q√x)·(log x)^4·(1 + log Q).

   Cross-check against (26.13) as extracted in WS0. **Crude counting is fine** wherever the book uses a geometric sum, provided the final exponent still closes.

## WS3. The conditional theorem (own commits)

1. **Parameter choice and eventual inequalities.** Take U = V = e^{√log x} and C = A + 4 (or the book's choice), and B from WS0 or as needed. Prove the eventual inequalities as separate lemmas, each with an explicit x₀, using elementary bounds (exp dominates powers of log):
   - (log x)^k·e^{−√log x/2} ≤ (log x)^{−A}, for the given k, for large x;
   - UV = e^{2√log x} ≤ √x/(log x)^{B′}, for large x;
   - the Q√x terms are ≤ x/(log x)^A when Q ≤ √x/(log x)^B.
2. **`bombieriVinogradov_of_smallConductorInput`**. Expected shape:

   ```
   theorem bombieriVinogradov_of_smallConductorInput
       (h : smallConductorInput_obligation) :
       ∀ A : ℝ, 1 ≤ A → ∃ B K : ℝ, 0 < K ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
         ∀ Q : ℕ, (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B →
           ∑ q ∈ Finset.Icc 1 Q, maxDiscrepancy mangoldtSeq x q ≤
             K * x / (Real.log x) ^ A
   ```

   The hypothesis `h` is the **only** non-elementary input. Its docstring must say plainly that the theorem is conditional, name the hypothesis, and state the honesty frame above. If WS0 shows the book's B, use it. Otherwise choose B, and record it and why.
3. **Closure check.** The theorem's dependency closure must contain no obligation Prop other than `smallConductorInput_obligation`, used only as the hypothesis `h`. The reviewer will walk the closure, so check it yourself first.

## WS4. Records (own commit)

- Obligation register (the successor of §20): the Bombieri–Vinogradov assembly is done, conditional on `smallConductorInput_obligation`. That obligation is **not** discharged. `wellFactorableBV_obligation`, `typeI_obligation` and the Chen-chain inputs are unchanged; give one sentence each on why the shapes differ (the sequence, the weights, the level).
- The notebook Brief-65 section, opening with the conditional statement and the honesty frame.
- The next `4.5` route-pointer note, `docs/INDEX.md`, `ARCHITECTURE.md`, and one accurate README sentence. The sentence must say "conditional on the small-conductor input".

## WS5. Freeze (own commits)

`FINGERPRINT_brief65.txt` wired into `check.sh`. Extend the axiom audit to all new declarations; expected only the standard three. No apostrophe-suffixed names. Then `bash PsiQ2/check.sh`, requiring `CHECK_EXIT:0`. Create the local tag `brief-65` (not pushed), push `master`, and confirm with `ls-remote`.

## Stop rules

- **Per workstream.** If a WS1 or WS2 piece needs anything beyond the listed inputs plus elementary arguments, stop that piece. Record the exact missing statement and continue with what is independent. Examples: a different shape of the small-conductor input than the frozen obligation provides, or the window of `windowedMaxRestricted` not matching the reduction. **Never add a hypothesis to the final theorem** beyond `smallConductorInput_obligation`, and **never edit** the frozen obligation.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-65-stall.md` with the verbatim goal state.
- If the final theorem cannot be closed, the deliverable is every completed reduction lemma, frozen and documented, plus an exact statement of the remaining gap.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. Never edit fingerprint-pinned statements or frozen documents.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources; WS0 is done at the page.
- Nothing is called new, novel or a discovery. No posting.

## Out of scope

- Proving Theorem 26.4 or Siegel–Walfisz.
- The ψ(y)/φ(q) form (it needs PNT-strength input).
- The Chen chain and the well-factorable obligations.
- The paper (the reviewer updates it at review).

## Report

- WS0 extraction with page references, and any difference from the expected shape (especially the Δ versus ψ/φ form and B).
- Every endpoint with its exact statement.
- The closure check result.
- Line count against the estimate: 1000–2000.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
