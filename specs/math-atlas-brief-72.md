# Math Atlas: Brief 72

The first positive count: the fundamental lemma, and infinitely many primes p with Ω(2p + 1) ≤ 7, conditional on Siegel–Walfisz

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Every lower bound in the project so far counts **sieve survivors** (Theorem 15, Brun). None counts primes p. Brief 71 proved Bombieri–Vinogradov for the sequence {2p + 1} at level x^{1/2−ε} from Siegel–Walfisz (`chenRemainder_sum_le_of_siegelWalfisz`). Brief 71's plan found that GSM 203 Corollary 18.13 (pp. 190–191) turns the **fundamental lemma** (Theorem 18.11(b), proved as Theorem 19.1, pp. 195–199) plus level-1/2 distribution into a positive count of primes p with p + 2 having boundedly many prime factors.

This brief does the same for 2p + 1. The target endpoint:

```
siegelWalfisz_obligation →
  ∃ c > 0, ∀ᶠ x in atTop,
    c * x / (log x)^2 ≤ #{p ∈ (x, 2x] prime : 2p + 1 has no prime factor < z(x)}
```

with z(x) ≈ x^{1/7.8}, so that every such 2p + 1 satisfies Ω(2p + 1) ≤ 7. Hence infinitely many primes p have Ω(2p + 1) ≤ 7.

This **crosses the boundary from analytic estimates to a positive count of primes**: for the first time the sieve is applied to primes p, with Bombieri–Vinogradov as the remainder input. It is a much weaker statement than Chen's theorem (Ω ≤ 7, not P₂), and it is conditional.

**The honesty frame:**
- The count is **conditional on `siegelWalfisz_obligation`**, which is not proved here and is ineffective. The constant c is not effective.
- It is a **known** result, of the type GSM 203 Corollary 18.13 states for p + 2, and far weaker than Chen's theorem. Nothing is called new.
- It is the project's first lower bound for **primes p** rather than sieve survivors. Describe it in exactly those terms. It is not a statement about Sophie Germain primes (2p + 1 prime), and not evidence for their infinitude. The Brun survivor bound stays the only **unconditional** lower bound.
- `nonConcentration_obligation` is proved outright in WS1 because the instance is degenerate. That is a statement about the registration, not a Chen-type advance.

## Read first

- `AGENTS.md`.
- `docs/chen_positivity_plan.md`, and §28.2 of `docs/sg_character_large_sieve.md` (GSM 203 pp. 185–202 as extracted).
- `ChenDistribution.lean` (Brief 71), `AnalyticObligations.lean` (`msPrimeAPCount`, `msRemainder`, `msBTotal`, `msBValueCount`), and the Brun machinery under `SophieGermain/LowerBound/` (truncation, `V(z)` bounds, Lemma 14's prime-reciprocal bound).

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`: only the T0 files may be uncommitted. Push `master` (never force). **Push the `brief-71` tag** (at `a9f9dce`), and verify `master` and the tags `brief-65` to `brief-71` with `git ls-remote`. Create this brief's tag `brief-72` locally at the end and do not push it. Push `master` at the end.

## T0. Housekeeping (own commit)

Commit these unchanged, in one commit:

- `specs/math-atlas-brief-72.md`;
- `review/independent_scoring/brief-71-scoring-results.md`;
- the reviewer's paper update `paper/Sophie Germain primes and the arithmetic input.md` and `.docx` (version 33: Theorem 33).

## WS0. Extraction at the page (own commit, before any Lean)

Into a new §29.1 of the large-sieve notes, verbatim with book pages (PDF index = book page + 10):

1. **GSM 203's sieve axioms** (pp. 185–188), in the form Theorem 18.11 uses: the density function g, the dimension κ, the constant in the dimension condition, and the remainder r_d.
2. **Theorem 18.11** (p. 190), parts (a) and (b), with every constant.
3. **Corollary 18.13** (pp. 190–191) and its proof, step by step: the choice y = x^{1/7.8}, the level, and where u₁ = 1 + 2/(e^{0.53} − 1) or any other constant enters.
4. **Theorem 19.1** (pp. 195–199) and its **full proof**: the weights λ^±, their support and size, the main-term estimate, the role of Buchstab's identity (p. 192) if used, and every lemma it cites.

Confirm that the 2p + 1 instance satisfies the axioms with κ = 1:
- g(r) = 1/φ(r) on odd primes r;
- g(2) = 0, since 2p + 1 is odd;
- X = Σ_{x≤n<2x} 1/log(n + 1);
- r_d = `msRemainder x d` for odd squarefree d.

**If the instance needs a different X, a different g, or a remainder Brief 71 does not bound, stop and report before WS3.**

## WS1. Non-concentration, proved outright (own commit)

`nonConcentration_obligation_holds : nonConcentration_obligation`, with no hypothesis.

Once x^{1/10} > 2, B₁ and B₂ contain only odd numbers, and n ↦ 2n + 3 is a bijection from [x, 2x) onto the odd numbers of [2x + 3, 4x + 3). So `msBTotal` equals `msBValueCount` for both ranges, and the (1 + c) bound holds trivially.

Record in `docs/corrections.md` that the registered obligation is degenerate at this instance and carries none of the density content (6.3) of [MS2017]. That density, when the assembly needs it, must be stated and proved separately. Do not edit the frozen file.

Then restate the Chen endpoint with three hypotheses:

```
exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz_and_switched
    (hSW : siegelWalfisz_obligation) (hAP : almostPrimeDistribution_obligation)
    (hgap : chenL3MissingSpan) (P₀ : ℕ) :
    ∃ p, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1)
```

## WS2. Mertens, two-sided (own commits)

New file `lean/PsiQ2/SophieGermain/LowerBound/FundamentalLemma.lean` (or split it; record the layout). Wire everything into the library root, the axiom audit and `check.sh`. All earlier files are frozen.

1. **Σ_{p≤x} (log p)/p = log x + O(1)**, both sides, with explicit constants.
   - The upper half exists (`sum_primesLE_log_div_le_log_add_log4`).
   - The lower half comes from log⌊x⌋! = Σ_{d≤x} Λ(d)⌊x/d⌋ ≥ x Σ_{d≤x} Λ(d)/d − ψ(x), with Stirling-type bounds for log n! and Chebyshev for ψ (both may already be in mathlib or the library; search first). Then remove the prime powers.
2. **Mertens' second theorem with error**: Σ_{w≤p<z} 1/p ≤ log(log z/log w) + K/log w for 2 ≤ w ≤ z, by partial summation. Also the matching lower bound, if Theorem 18.11 needs it.
3. **The dimension condition for the instance**: Π_{w≤p<z, p odd} (1 − 1/(p − 1))^{−1} ≤ (log z/log w)(1 + K′/log w), in exactly the form GSM 203's axiom requires (WS0 item 1).
4. **A lower bound for V(z)** = Π_{3≤p<z} (1 − 1/(p − 1)) of the form V(z) ≥ c/log z.

## WS3. The fundamental lemma (own commits)

Formalise GSM 203 **Theorem 19.1**, and Theorem 18.11(b) as stated, at the generality the book proves, or at κ = 1 if the general dimension costs much more (record which). Follow the book's proof. Use the project's Brun truncation machinery wherever it matches; it was built for the pure sieve, so check before reusing.

Write the endpoint in the project's style: a sifted set given by a finite sequence, a multiplicative density g satisfying the axioms, and the lower bound

S(A, z) ≥ X V(z)(1 − (error in s)) − Σ_{d|P(z), d≤D} |r_d|

with every constant explicit, or existential exactly as printed. The error must be explicit enough that WS4 can make it smaller than 1 at s ≈ 3.9.

**Fidelity.** This is a theorem, not a registration, so no fidelity rule applies. But if your statement is weaker than the book's, say exactly how. If the book's proof uses a result the library does not have, either prove it or stop and record it; never assume it.

## WS4. The positive count (own commits)

1. **The instance.** A = {2p + 1 : x < p ≤ 2x, p prime}, D = x^{1/2−ε} (fix one ε, for example 1/100) and z = x^{1/7.8}. Choose rationals if that helps; record them. Then:
   - the remainder sum Σ_{d|P(z), d≤D} |r_d| is at most Σ_{odd d ≤ 2x^{1/2−ε}} |msRemainder x d|, which `chenRemainder_sum_le_of_siegelWalfisz` makes ≪ x/(log x)^3;
   - X ≍ x/log x, and V(z) ≫ 1/log z ≍ 1/log x (WS2 item 4);
   - s = log D/log z ≈ 3.9.
2. **The count.**

   ```
   theorem chenType_positiveCount_of_siegelWalfisz (h : siegelWalfisz_obligation) :
       ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℕ in atTop,
         c * x / Real.log x ^ 2 ≤
           (((Finset.Ioc x (2 * x)).filter fun p =>
               p.Prime ∧ Nat.Coprime (2 * p + 1) (primorial (zLevel x))).card : ℝ)
   ```

   Use whatever the library's sieve product is (`sieveProduct`, or `primorial` of z − 1), with an explicit level function `zLevel`.
3. **The almost-prime corollary.**

   ```
   theorem exists_prime_omega_two_mul_add_one_le_seven_of_siegelWalfisz
       (h : siegelWalfisz_obligation) (P₀ : ℕ) :
       ∃ p, P₀ < p ∧ p.Prime ∧ ArithmeticFunction.cardFactors (2 * p + 1) ≤ 7
   ```

   Every prime factor of 2p + 1 is at least z, and z^8 > 4x + 1 ≥ 2p + 1, so Ω(2p + 1) ≤ 7.

   If the constants only give k > 7, state the k you get and explain why. Do not tune parameters beyond what the book's argument supports.

## WS5. Audit, records and freeze (own commits)

- **Audit.** Add the new headlines and regenerate the baseline deliberately. Expected:
  - `nonConcentration_obligation`: **proved**;
  - the positive-count and Ω ≤ 7 endpoints: premises exactly `[siegelWalfisz_obligation]`;
  - WS1's Chen endpoint: premises `[siegelWalfisz_obligation, almostPrimeDistribution_obligation, chenL3MissingSpan]`.
- **Records.**
  - The §29 register.
  - `docs/STATUS.md`: a new "conditional lower bounds for primes" entry, distinct from the unconditional survivor bound.
  - `docs/chen_positivity_plan.md`, updated.
  - The notebook, the route note, `docs/INDEX.md` and `ARCHITECTURE.md`.
  - One README sentence: conditional on Siegel–Walfisz, infinitely many primes p have Ω(2p + 1) ≤ 7. It is a known result far weaker than Chen's theorem, and it is the project's first lower bound for primes rather than sieve survivors.
- **Freeze.** `FINGERPRINT_brief72.txt` wired into `check.sh`; the axiom audit extended (standard three only); no apostrophe-suffixed names; `bash PsiQ2/check.sh` with `CHECK_EXIT:0`; the local tag `brief-72` (not pushed); push `master`; confirm with `ls-remote`.

## Stop rules

- **Order and partial delivery.** Do WS1, WS2, WS3 and WS4 in order. Each finished workstream is a complete deliverable. If context or time runs short, finish the current workstream cleanly, freeze, and write `review/brief-72-handover.md`: what is done, the exact statements, and what remains. Do not leave a half-built workstream unfrozen.
- **The instance.** If WS0 finds the 2p + 1 instance does not fit the axioms, or needs a remainder Brief 71 does not bound, stop before WS3 and report.
- **Never** add a hypothesis to the positive-count endpoint beyond `siegelWalfisz_obligation`. Never register a new obligation, and never edit a frozen statement.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-72-stall.md` with the verbatim goal.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. Never edit fingerprint-pinned statements or frozen documents.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources; extraction is done at the page.
- Nothing is called new, novel or a discovery. No posting. Do not bump mathlib.

## Out of scope

- The linear sieve (beta sieve), the margin, the switched sums and the P₂ endpoint (plan Briefs 74–76).
- Siegel–Walfisz.
- The paper (the reviewer updates it at review).

## Report

- WS0: the extracted axioms, Theorem 18.11, Corollary 18.13 and Theorem 19.1 with pages, and the instance check.
- The statements of `nonConcentration_obligation_holds`, the three-hypothesis Chen endpoint, the Mertens lemmas, the fundamental lemma, the positive count and the Ω corollary, with the k obtained.
- The obligation-baseline diff and the machine statuses.
- Line count against the estimate: 3000–5000 (a handover after WS3 is acceptable).
- Freeze results, commit hashes, and the local tag.
- Any stall or handover, with exact details.
