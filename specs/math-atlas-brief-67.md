# Math Atlas: Brief 67

Corollary 13.4 from Theorem 13.2 and Siegel–Walfisz: making Siegel–Walfisz the only prime input

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

**Where the project stands.** Brief 66 proved the Bombieri–Vinogradov theorem for Λ conditional on one obligation, `corollary13_4_obligation` (Koukoulopoulos' Corollary 13.4, GSM 203, book p. 135). The book proves Corollary 13.4 on the same page (§22.1 of the large-sieve notes):

1. reduce a general class to a reduced one through d = (a, q);
2. expand in characters mod q/d, which is (13.13);
3. apply Theorem 13.2 (book p. 134) to f = 1_{(n,dm)=1} μ χ;
4. verify Theorem 13.2's hypothesis (13.1) for that f through Theorem 12.1, Siegel–Walfisz (book p. 118).

All main terms vanish because κ ∈ {0, −1} and Γ(κ − j) = ∞.

**Theorem 12.1 is already registered.** The book states it as π(x; q, a) = li(x)/φ(q) + O_A(x e^{−c√log x}) for q ≤ (log x)^A and (a, q) = 1. That is the shape of the project's existing `siegelWalfisz_obligation` (`AnalyticObligations.lean`, frozen).

**This brief formalises the book's proof of Corollary 13.4:**

1. Register Theorem 13.2, in the case κ ∈ {0, −1} that the proof uses, as a named, frozen obligation, `theorem13_2_obligation`.
2. Prove `corollary13_4_of_theorem13_2 : theorem13_2_obligation → siegelWalfisz_obligation → corollary13_4_obligation`.
3. Compose with Brief 66 to get `bombieriVinogradov_of_theorem13_2_and_siegelWalfisz`.

Afterwards the Bombieri–Vinogradov theorem rests on two named inputs:
- `siegelWalfisz_obligation`, which is about the distribution of primes;
- `theorem13_2_obligation`, a theorem about multiplicative functions in general.

So Siegel–Walfisz becomes the only assumption that mentions primes.

**The honesty frame, stated in full for this brief:**

- Everything remains **conditional**, now on two named inputs that the project has not proved. Siegel–Walfisz rests on Siegel's theorem, so **no constant is effective**.
- "The only prime input" is a statement about the hypotheses. It is **not** a claim that Theorem 13.2 is elementary or free of analytic input. WS0 records what the book's proof of Theorem 13.2 uses, and the register says so.
- `corollary13_4_obligation` is **reduced, not discharged**. It stays registered and frozen, as does `smallConductorInput_obligation`.
- This is not the Sophie Germain conjecture, and not evidence for it. It does not discharge `wellFactorableBV_obligation`, `typeI_obligation` or any Chen-chain input.
- Formalising a proof printed in a textbook is not new mathematics.

## Read first

- `AGENTS.md`.
- `docs/sg_character_large_sieve.md`: §22 (Brief 66), especially §22.1 items 1 and 4.
- `SmallConductor.lean` (Brief 66), `AnalyticObligations.lean` (`siegelWalfisz_obligation`, `primeCountAP`, `logIntegral`), and `CoprimeReduction.lean` (character orthogonality at units).
- `docs/corrections.md`, for the corrected page numbers. Corollary 13.4 is on p. 135, Theorem 13.2 on p. 134 and Theorem 12.1 on p. 118 (book pages; PDF index = book page + 10).

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Push the preceding state

Verify `git status`. Only the T0 files may be uncommitted. Push `master` (never force); if the push is rejected, stop and report. **Push the `brief-66` tag** (at `7d1487a`) and verify `master`, `brief-65` and `brief-66` with `git ls-remote`. Create this brief's tag `brief-67` locally at the end and **do not push it**. Push `master` at the end.

## T0. Housekeeping (own commit)

Commit these unchanged, in one commit:

- `specs/math-atlas-brief-67.md`;
- `review/independent_scoring/brief-66-scoring-results.md`;
- the reviewer's paper update `paper/Sophie Germain primes and the arithmetic input.md` and `.docx` (Hypothesis (M) and Theorem 29).

## WS0. Source extraction (own commit, before any Lean)

Record verbatim, with book page and PDF index, in a new §23.1 of the large-sieve notes. Read every page at the image.

1. **The setting of Theorem 13.2**: everything "as above" in "If f, c_j and c̃_j are as above". Give:
   - the hypotheses (13.1) and (13.2) exactly: every parameter (κ, k, Q, A, J or others), its range (real or complex κ, integer or real k), and for which x each hypothesis is assumed;
   - how c_j and c̃_j are defined;
   - the precise form of the conclusion (13.10)/(13.11): the main terms, the factor 1/Γ(κ − j) or its equivalent, and the error term with its dependence on parameters;
   - the range x ⩾ e^{(log Q)^{1+ε}}, and what the implied constant depends on.
2. **What the book's proof of Theorem 13.2 uses**: the numbered results it cites, and whether it uses the Prime Number Theorem, a zero-free region for ζ, or other analytic input. One paragraph, for the register; Theorem 13.2 is not proved here.
3. **The full proof of Corollary 13.4** (p. 135), step by step: the reduction through d = (a, q), the expansion (13.13), the choice of f and of κ for principal and non-principal characters, exactly how (13.1) and (13.2) are verified, how Theorem 12.1 enters, where the condition ω(m) ⩽ exp{(log x)^{1−ε}} is used, and how Q is chosen. If the proof cites Corollary 13.3 or any other numbered result, extract it too.
4. **Theorem 12.1 against `siegelWalfisz_obligation`.** Compare the printed statement with the registered one clause by clause: the quantifiers on A and c, the range of q, the condition on a, the definitions of π(x; q, a) and li(x) (the project's `logIntegral` integrates from 2), and the range of x. State whether the printed theorem **implies** the registered obligation.
   - If it does, this brief uses `siegelWalfisz_obligation` as its prime input.
   - If it does not (the registered one is stronger in some clause), **do not edit it**. Register `theorem12_1_obligation` as printed (or weaker) in the new file, use that instead, and record the reason in `docs/corrections.md`.

## WS1. Register the obligation (own commit)

New file `lean/PsiQ2/SophieGermain/LowerBound/MoebiusProgressions.lean`. Wire it into the library root, the axiom audit and `check.sh`, as Briefs 63–66 did. All Brief 60–66 files are frozen: add new declarations in the new file only.

Register `theorem13_2_obligation : Prop` with a docstring in the style of `AnalyticObligations.lean`: the source anchor, what it is, what consumes it, the inputs of its proof in the book (from WS0 item 2), and that it is not proved here.

**Fidelity rule, as in Brief 66.** The registered statement must be **implied by the printed Theorem 13.2**: equal to it, or weaker, never stronger. You may register a **specialisation**, and should if the general statement (with c_j defined through analytic continuation) is impractical to state. The specialisation must satisfy all of the following:

- It keeps every hypothesis of (13.1) and (13.2) as printed, with the same quantifiers. Only parameters may be fixed: κ ∈ {0, −1}, and a value of J or k if the proof fixes one.
- It keeps the range of x and the dependence of the implied constant exactly as printed. In particular the constant must not be uniform in anything the book lets it depend on.
- Its conclusion is what the printed conclusion says once the main terms vanish. **The docstring must give that derivation**: quote the printed expansion, show that every main term carries the factor 1/Γ(κ − j) (or its equivalent) and that this is zero for κ ∈ {0, −1} and every j ⩾ 0, and state the resulting bound. If the main terms do not literally carry such a factor, or c̃_j terms survive, register the statement with those terms kept, or stop and report.
- It is never more general than the book: no κ outside the printed range, no weakened hypothesis on f.

"For all x ⩾ x₀" in place of "for all x ⩾ 2", and natural x in place of real x, are allowed (both are weaker). Record each such choice. Add a fingerprint line for the obligation; after WS1 is committed it is frozen.

## WS2. The Möbius side, assuming the prime input (own commits)

Do this before WS3, so that the main reduction is delivered even if WS3 stalls. Define, as a **named Prop that is not an obligation** (no `_obligation` suffix), the exact form of the prime-sum hypothesis that the proof feeds into (13.1). Call it `primeInputForThm13_2`: presumably the asymptotic Σ_{n⩽x} Λ_f(n) = κx + error (or Σ_{p⩽x} f(p) log p = κx + error), for f = 1_{(n,dm)=1} μ χ, at the moduli and ranges the proof needs. WS3 proves it from Siegel–Walfisz. Its docstring must say that.

Then, following the book's proof as extracted in WS0:

1. **The reduction through d = (a, q).** With a = da₁ and q = dq₁, the sum equals μ(d) Σ_{r⩽x/d, (r,dm)=1, r≡a₁ (mod q₁)} μ(r), and it is empty unless (d, m) = 1. Check the effect on the ω condition: ω(dm) ⩽ ω(d) + ω(m), and ω(d) ⩽ log₂ q.
2. **The character expansion (13.13)** at the reduced class, by orthogonality mod q₁. Reuse `CoprimeReduction.lean`.
3. **The function f = 1_{(n,dm)=1} μ χ.** It is multiplicative. Prove the facts that (13.2) and (13.1) need, as WS0 records them. If (13.1) is stated through Λ_f (f·log = Λ_f ∗ f), prove Λ_f(n) = −Λ(n)χ(n)1_{(n,dm)=1}. Use that χ·1_{(·,dm)=1} is completely multiplicative, so pointwise multiplication by it respects Dirichlet convolution, together with mathlib's Λ ∗ ζ = log or log ∗ μ = Λ (search mathlib for the exact names). Then κ = −1 when χ is principal and κ = 0 otherwise.
4. **Apply `theorem13_2_obligation`** to each f, with `primeInputForThm13_2` supplying (13.1). Sum the characters, divide by φ(q₁), and collect the constants: uniform in x, q, a and m, depending only on (A, C, ε).
5. **Intermediate endpoint.**

   ```
   theorem corollary13_4_of_theorem13_2_and_primeInput
       (h₁ : theorem13_2_obligation) (h₂ : primeInputForThm13_2) :
       corollary13_4_obligation
   ```

   `corollary13_4_obligation` is the frozen Brief 66 statement, proved as stated. If the book's proof uses more than these two inputs plus elementary facts, stop this step and record the exact missing statement.

## WS3. The prime input from Siegel–Walfisz (own commits)

Prove `primeInputForThm13_2_of_siegelWalfisz : siegelWalfisz_obligation → primeInputForThm13_2`, or the `theorem12_1_obligation` version if WS0 item 4 required it. Expected pieces:

1. **From π to θ by partial summation.** θ(t; q, a) = π(t; q, a) log t − ∫_2^t π(u; q, a)/u du, and li(t) log t − ∫_2^t li(u)/u du = t − 2. So θ(t; q, a) = (t − 2)/φ(q) + E(t) log t − ∫_2^t E(u)/u du, with E the Siegel–Walfisz error. mathlib's Abel summation (`Mathlib/NumberTheory/AbelSummation.lean`) may serve; search before building your own.
2. **The range of u.** Siegel–Walfisz needs q ⩽ (log u)^A. Below √t use the trivial bound π(u; q, a) ⩽ u. Above √t, q ⩽ (log t)^A ⩽ (log u)^{A+1} for large t: apply the obligation with a larger exponent. Make these explicit eventual lemmas, as in Briefs 65 and 66.
3. **Prime powers** (if (13.1) is stated through Λ_f): their contribution is ⩽ √x (log x)², elementary.
4. **Characters and the condition (n, dm) = 1.** Σ_{p⩽x} χ(p) log p is Σ_{a mod q} χ(a) θ(x; q, a), whose main term is δ_χ (x − 2) by orthogonality. The primes dividing dm change the sum by at most ω(dm) log x. The ω condition makes that small at the scales the proof uses, which is what it is there for.
5. **Final endpoints** (WS3 closing):

   ```
   theorem corollary13_4_of_theorem13_2
       (h₁ : theorem13_2_obligation) (h₂ : siegelWalfisz_obligation) :
       corollary13_4_obligation

   theorem bombieriVinogradov_of_theorem13_2_and_siegelWalfisz
       (h₁ : theorem13_2_obligation) (h₂ : siegelWalfisz_obligation) :
       ∀ A : ℝ, 1 ≤ A → ∃ B K : ℝ, 0 < K ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
         ∀ Q : ℕ, (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B →
           ∑ q ∈ Finset.Icc 1 Q, maxDiscrepancy mangoldtSeq x q ≤
             K * x / (Real.log x) ^ A
   ```

   The second is the composition with `bombieriVinogradov_of_corollary13_4`. Docstrings state the honesty frame.

**Closure check.** The final endpoints' dependency closures must contain no obligation Prop other than the two hypotheses. `corollary13_4_obligation` and `smallConductorInput_obligation` should appear only as statements that are proved. Check this yourself before the reviewer does.

## WS4. Records (own commit)

- Obligation register (§23.2 onward):
  - `corollary13_4_obligation`: **reduced, not discharged**, implied by `theorem13_2_obligation` and `siegelWalfisz_obligation` (machine-checked). Still frozen.
  - `theorem13_2_obligation`: **open**. Say what it is (a mean-value theorem for multiplicative functions), what the book's proof of it uses (WS0 item 2), and that a specialisation is registered, if one is, with the derivation.
  - `siegelWalfisz_obligation`: **open**. It is now the only prime-distribution input behind the Bombieri–Vinogradov theorem. Record the WS0 item 4 comparison with Theorem 12.1.
  - `wellFactorableBV_obligation`, `typeI_obligation` and the Chen-chain inputs: unchanged.
- The notebook Brief-67 section, opening with the conditional statement and the honesty frame.
- The next `4.5` route-pointer note, `docs/INDEX.md`, `ARCHITECTURE.md`, and one accurate README sentence. The sentence must say that the theorem is conditional on Siegel–Walfisz and a mean-value theorem for multiplicative functions (Koukoulopoulos' Theorem 13.2), neither proved here.

## WS5. Freeze (own commits)

`FINGERPRINT_brief67.txt` wired into `check.sh`. Extend the axiom audit to all new declarations; expected only the standard three. No apostrophe-suffixed names. Then `bash PsiQ2/check.sh`, requiring `CHECK_EXIT:0`. Create the local tag `brief-67` (not pushed), push `master`, and confirm with `ls-remote`.

## Stop rules

- **Fidelity.** If no statement implied by the printed Theorem 13.2 supports the use in WS2, stop and report the exact mismatch. Examples: the main terms do not vanish at κ ∈ {0, −1}, or (13.1) cannot be met at the scales the proof needs. **Never strengthen a registered obligation**, and never edit a frozen one.
- **Partial delivery.** WS2's intermediate endpoint is a complete, valuable result by itself. If WS3 stalls, freeze WS2 with `primeInputForThm13_2` as a clearly named hypothesis, record the exact remaining gap, and finish WS4 and WS5. Never present the intermediate endpoint as the final one.
- **Per step.** If a step needs anything beyond the registered inputs plus elementary arguments (or facts already in the library or mathlib), stop that step. Record the exact missing statement and continue with what is independent. **Never add a hypothesis** to a final endpoint.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-67-stall.md` with the verbatim goal state.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. Never edit fingerprint-pinned statements or frozen documents.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources; WS0 is done at the page.
- Nothing is called new, novel or a discovery. No posting.

## Out of scope

- Proving Theorem 13.2 or Siegel–Walfisz.
- Editing `siegelWalfisz_obligation` or any frozen statement.
- The ψ(y)/φ(q) and π(y; q, a) forms of Bombieri–Vinogradov.
- The paper (the reviewer updates it at review).

## Report

- WS0 extraction with page references: Theorem 13.2's setting and conclusion, the inputs of its proof, the proof of Corollary 13.4, and the Theorem 12.1 comparison.
- The registered obligation, verbatim, with the derivation showing the printed statement implies it.
- Every endpoint with its exact statement, and which of WS2 and WS3 closed.
- The closure check results.
- Line count against the estimate: 1500–3000.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
