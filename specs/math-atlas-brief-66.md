# Math Atlas: Brief 66

Theorem 26.4 from Corollary 13.4: reducing the small-conductor input to Möbius sums in progressions

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

Brief 65 proved the Bombieri–Vinogradov theorem for Λ (`bombieriVinogradov_of_smallConductorInput`), conditional on one hypothesis: `smallConductorInput_obligation`, which is Koukoulopoulos' Theorem 26.4 (GSM 203, p. 281). **The book does not prove Theorem 26.4.** It says the result follows by modifying the second part of the proof of Theorem 24.3: open the convolution for Λ♭, fix the class of ℓ mod q, and use Corollary 13.4. It then leaves the details as an exercise (§15.2 of the large-sieve notes).

Corollary 13.4 (p. 153) is a statement the book **does** prove, from Theorem 13.2 and the Siegel–Walfisz theorem (Theorem 12.1). It bounds Möbius sums in arithmetic progressions, with a coprimality condition, at log-power moduli.

This brief writes out the exercise:

1. Register Corollary 13.4 as a named, frozen obligation, `corollary13_4_obligation`.
2. Prove `smallConductorInput_of_corollary13_4 : corollary13_4_obligation → smallConductorInput_obligation`.
3. Compose with Brief 65 to get `bombieriVinogradov_of_corollary13_4`.

The effect: the one assumption behind the project's Bombieri–Vinogradov theorem becomes a standard, widely cited statement about the Möbius function, which the book proves, instead of a statement about Λ♭ that the book leaves to the reader.

**The honesty frame, stated in full for this brief:**

- Everything remains **conditional**. `corollary13_4_obligation` is a genuine analytic statement that the project has not proved. Its proof in the literature runs through Siegel–Walfisz, so its constants are **not effective**, and nothing here asserts an effective constant.
- `smallConductorInput_obligation` is **reduced, not discharged**: it is implied by `corollary13_4_obligation`, and stays registered and frozen.
- This is not the Sophie Germain conjecture, and not evidence for it. It does not discharge `wellFactorableBV_obligation`, `typeI_obligation`, `siegelWalfisz_obligation` or any Chen-chain input.
- Writing out a step a textbook leaves as an exercise is not new mathematics, and must not be described as new.

## Read first

- `AGENTS.md`.
- `docs/sg_character_large_sieve.md`: §15.2 (Theorem 26.4 and the delegation chain) and §21 (Brief 65).
- `KFrameInterface.lean`: the definitions `lambdaFlat`, `oneConvTruncMangoldtAbove`, `truncMoebiusAbove`, `restrictedTwistedSum`, `windowedMaxRestricted` and `smallConductorInput_obligation`.
- `BVAssembly.lean` (Brief 65), especially the eventual-inequality lemmas, which you may reuse.
- `AnalyticObligations.lean`, to see how obligations are documented (`siegelWalfisz_obligation` is the nearest relative).

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Push the preceding state

Verify `git status`. Only the T0 files may be uncommitted. Push `master` (never force); if the push is rejected, stop and report. Check with `git ls-remote` that the tag `brief-65` is on the remote at `cf1382cb6dab3c13f5c007edb92a2108736a8363`. If it is missing, push it. Create this brief's tag `brief-66` locally at the end and **do not push it**. Push `master` at the end.

## T0. Housekeeping (own commit)

Commit these unchanged, in one commit:

- `specs/math-atlas-brief-66.md`;
- `review/independent_scoring/brief-65-scoring-results.md`;
- the reviewer's paper update `paper/Sophie Germain primes and the arithmetic input.md` and `.docx` (Hypothesis (S) and Theorem 28).

## WS0. Source extraction (own commit, before any Lean)

Record verbatim, with book page and PDF index, in a new §22.1 of the large-sieve notes:

1. **Corollary 13.4, exactly as printed** (p. 153). Give:
   - every parameter that is fixed (A, C, ε, or others) and what the implied constant depends on;
   - the range of x (x ≥ 2, or large x);
   - the conditions on q, a and m: whether a must be coprime to q, whether m ≥ 1, and the exact condition on ω(m);
   - the exact summation range (n ≤ x, n ≡ a mod q, (n, m) = 1).
2. **Theorem 26.4, re-confirmed** (statement and page). `KFrameInterface.lean` cites p. 292 and §15.2 cites p. 281. Record which is the book page and which the PDF index. Do **not** edit the frozen file; record any correction in `docs/corrections.md`.
3. **The proof sketch of Theorem 26.4** (verbatim), and **the second part of the proof of Theorem 24.3**, which it says to modify. Record what that argument opens, which ranges it splits, and every input it uses.
4. **Theorem 13.2 and Theorem 12.1**: their statements and numbers, only so the register can name the chain accurately. They are not formalised here.

## WS1. Register the obligation (own commit)

New file `lean/PsiQ2/SophieGermain/LowerBound/SmallConductor.lean`. Wire it into the library root, the axiom audit and `check.sh`, as Briefs 63–65 did. All Brief 60–65 files are frozen: add new declarations in the new file only.

Register `corollary13_4_obligation : Prop` with a docstring in the style of `AnalyticObligations.lean`: the source anchor, what it is, what consumes it, what would discharge it (the book's chain through Theorem 13.2 and Siegel–Walfisz), and the ineffectivity.

**Fidelity rule. This is the most important part of the brief.** Brief 62 found that an earlier registration (`typeIICharacterSum_obligation`) misread its source and was probably false. So the registered statement must be **implied by the book's printed statement**: equal to it, or weaker. It must never be stronger. In particular:

- the constant K may depend only on what the book's implied constant depends on (from WS0: presumably A, C and ε), and **must be uniform** in x, q, a and m;
- keep every side condition the book has: the range of q, the condition on ω(m), any coprimality of a and q, and m ≥ 1;
- writing "for all x ≥ x₀" where the book has "for all x ≥ 2" is allowed, because it is weaker. Record that you did it.

Expected shape, to be corrected against WS0:

```
def corollary13_4_obligation : Prop :=
  ∀ A C ε : ℝ, 0 < A → 0 < C → 0 < ε → ε < 1 →
    ∃ K : ℝ, 0 < K ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      ∀ q a m : ℕ, 1 ≤ q → (q : ℝ) ≤ (Real.log x) ^ C → 1 ≤ m →
        (ArithmeticFunction.cardDistinctFactors m : ℝ) ≤
          Real.exp ((Real.log x) ^ (1 - ε)) →
        |∑ n ∈ (Finset.Icc 1 x).filter (fun n => n ≡ a [MOD q] ∧ Nat.Coprime n m),
            (ArithmeticFunction.moebius n : ℝ)| ≤ K * x / (Real.log x) ^ A
```

The docstring must say plainly that this is the book's Corollary 13.4, which the book proves from Siegel–Walfisz, and that the project has not proved it. Add a fingerprint line for it in this brief's fingerprint file. After WS1 is committed, the statement is frozen.

## WS2. The derivation (own commits)

The route below is the reviewer's. The book gives no proof, only the sketch. If WS0 shows that the second part of Theorem 24.3 does it differently, either route is acceptable, **provided it uses only `corollary13_4_obligation` plus elementary facts**. Record which route you took.

Write a(k) = `oneConvTruncMangoldtAbove U k` and fix χ mod q, r ≤ x and y ≤ x.

1. **r = 0.** `Nat.Coprime n 0` holds only for n = 1, and `lambdaFlat U V 1 = 0` because Λ(1) = 0. So the restricted sum vanishes. Handle this case separately: it is outside Corollary 13.4's range (m ≥ 1).
2. **Bound on a(k).** For every U, ‖a(k)‖ ≤ log k, since 0 ≤ Λ_{>U} ≤ Λ and Σ_{d|k} Λ(d) = log k (mathlib's `vonMangoldt_sum`). This bound may already exist from Brief 63 or 64: search before proving it again.
3. **Opening the convolution.** For r ≥ 1:

   Σ_{n≤y} Λ♭(n)χ(n)1_{(n,r)=1} = Σ_{k≤y} a(k)χ(k)1_{(k,r)=1} · M(⌊y/k⌋),

   where M(t) = Σ_{V<ℓ≤t} μ(ℓ)χ(ℓ)1_{(ℓ,r)=1}. Use that χ is completely multiplicative and that (kℓ, r) = 1 if and only if (k, r) = 1 and (ℓ, r) = 1. Reorder the divisor sum. The Vaughan and type-I files have several sums reordered in exactly this way, so reuse one.
4. **Splitting by class.** For natural ℓ and V ≥ 0, ℓ > V if and only if ℓ > ⌊V⌋₊. So

   M(t) = Σ_{b<q} χ(b)·(S_b(t) − S_b(⌊V⌋₊)) when t > ⌊V⌋₊, and M(t) = 0 otherwise,

   where S_b(t) = Σ_{n≤t, n≡b (mod q), (n,r)=1} μ(n). Classes with (b, q) > 1 carry the weight χ(b) = 0. If WS0 shows that Corollary 13.4 needs (a, q) = 1, this is what makes it unnecessary for those classes.
5. **One scale.** Let s ≥ ⌊V⌋₊ be a natural number, where V ≥ e^{√log x} and q ≤ (log x)^C. Apply `corollary13_4_obligation` **at x = s** with ε = 1/2 and suitable A′ and C′. Suggested values: A′ = 2(A + C + 4) and C′ = 2C + 1. Change them if WS0's form needs it. For large x:
   - log s ≥ (1/2)√log x, so log x ≤ 4(log s)²;
   - q ≤ (log x)^C ≤ 4^C (log s)^{2C} ≤ (log s)^{C′};
   - ω(r) ≤ log₂ r ≤ 2 log x ≤ 8(log s)² ≤ exp((log s)^{1/2}), using 2^{ω(r)} ≤ r;
   - s ≥ Corollary 13.4's own x₀;
   - then |S_b(s)| ≤ K·s/(log s)^{A′} ≤ K·2^{A′}·s·(log x)^{−A′/2}.

   Prove each eventual inequality as its own lemma with an explicit threshold, as Brief 65 did.
6. **Assembly of the bound.** Apply step 5 at s = t and at s = ⌊V⌋₊ ≤ t, then sum over the at most q ≤ (log x)^C classes. This gives |M(t)| ≤ 2K·2^{A′}·t·(log x)^{−(A+4)}. Then

   |restricted sum| ≤ Σ_{k≤y} log k · 2K·2^{A′}·(y/k)·(log x)^{−(A+4)} ≤ K″·x/(log x)^{A+1},

   using Σ_{k≤x} 1/k ≤ 1 + log x (already in the library). The bound holds for every y ≤ x, so it bounds `windowedMaxRestricted`, which is a supremum over a finite set of y.
7. **First endpoint.**

   ```
   theorem smallConductorInput_of_corollary13_4
       (h : corollary13_4_obligation) : smallConductorInput_obligation
   ```

   K must be uniform over U, V, q, χ and r, exactly as the frozen obligation requires. Do not unfold or restate the frozen obligation in a different form: prove it as stated.

## WS3. Composition (own commit)

```
theorem bombieriVinogradov_of_corollary13_4
    (h : corollary13_4_obligation) :
    ∀ A : ℝ, 1 ≤ A → ∃ B K : ℝ, 0 < K ∧ ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      ∀ Q : ℕ, (Q : ℝ) ≤ Real.sqrt x / (Real.log x) ^ B →
        ∑ q ∈ Finset.Icc 1 Q, maxDiscrepancy mangoldtSeq x q ≤
          K * x / (Real.log x) ^ A
```

This is a one-line composition with `bombieriVinogradov_of_smallConductorInput`. Its docstring states the honesty frame above. **Closure check:** both endpoints' dependency closures must contain no obligation Prop other than `corollary13_4_obligation`, used only as the hypothesis. In particular `smallConductorInput_obligation` should appear only as a statement that is proved, never as an assumption. The reviewer will walk both closures, so check them yourself first.

## WS4. Records (own commit)

- Obligation register (§22.2 onward):
  - `smallConductorInput_obligation`: **reduced**, implied by `corollary13_4_obligation` (machine-checked), and still frozen;
  - `corollary13_4_obligation`: **open**, with the book's chain (Theorem 13.2, then Theorem 12.1, Siegel–Walfisz) and the ineffectivity;
  - one sentence on how it relates to `siegelWalfisz_obligation`: name the difference in shape (Möbius against prime counts, the coprimality condition on m, the error size). Do not claim either implies the other unless you prove it;
  - `wellFactorableBV_obligation`, `typeI_obligation` and the Chen-chain inputs: unchanged.
- The notebook Brief-66 section, opening with the conditional statement and the honesty frame.
- The next `4.5` route-pointer note, `docs/INDEX.md`, `ARCHITECTURE.md`, and one accurate README sentence. The sentence must say that the Bombieri–Vinogradov theorem is now conditional on Corollary 13.4 (Möbius in progressions), which is not proved.

## WS5. Freeze (own commits)

`FINGERPRINT_brief66.txt` wired into `check.sh`. Extend the axiom audit to all new declarations; expected only the standard three. No apostrophe-suffixed names. Then `bash PsiQ2/check.sh`, requiring `CHECK_EXIT:0`. Create the local tag `brief-66` (not pushed), push `master`, and confirm with `ls-remote`.

## Stop rules

- **Fidelity.** If the book's Corollary 13.4 does not support the use in WS2, stop WS2 and report the exact mismatch. Examples: the ω(m) condition fails for m up to x at scale ⌊V⌋₊, or the implied constant depends on q or m. **Never strengthen the registered obligation** to make the proof go through.
- **Per workstream.** If a WS2 step needs anything beyond `corollary13_4_obligation` plus elementary arguments, stop that step. Record the exact missing statement and continue with what is independent. **Never add a hypothesis** to either endpoint, and never edit a frozen statement.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-66-stall.md` with the verbatim goal state.
- If the first endpoint cannot be closed, the deliverable is the registered obligation, every completed lemma (frozen and documented), and an exact statement of the remaining gap.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. Never edit fingerprint-pinned statements or frozen documents.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources; WS0 is done at the page.
- Nothing is called new, novel or a discovery. No posting.

## Out of scope

- Proving Corollary 13.4, Theorem 13.2 or Siegel–Walfisz.
- Relating `corollary13_4_obligation` to `siegelWalfisz_obligation` beyond the one sentence in WS4.
- The ψ(y)/φ(q) and π(y; q, a) forms of Bombieri–Vinogradov.
- The paper (the reviewer updates it at review).

## Report

- WS0 extraction with page references, especially Corollary 13.4's exact conditions and any difference from the expected shape.
- The registered obligation, verbatim, with a sentence explaining why it is implied by the printed statement.
- Both endpoints with their exact statements, and the route you took in WS2.
- The closure check results.
- Line count against the estimate: 500–1200.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
