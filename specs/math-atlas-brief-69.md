# Math Atlas: Brief 69

Theorem 13.2, part 1: Λ_f and τ_f, and the κ = 0 case proved unconditionally (Exercise 14.8)

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

**Where this sits.** The Bombieri–Vinogradov theorem for Λ is machine-checked conditional on `theorem13_2_obligation` and `siegelWalfisz_obligation` (Brief 67). Brief 68's plan (`docs/theorem13_2_plan.md`) proposed an elementary route to the obligation. The reviewer accepts the first two stages with one change, and the arc is now:

- **Brief 69 (this brief):** plan Briefs A and B.
  - The function Λ_f, the function τ_f and the identities of book §14.1.
  - Exercise 14.8 with the constant **linear in M**.
  - From these, the **κ = 0 case** of `theorem13_2_obligation`, proved with no hypothesis.
- **Brief 70 (next):** the κ = −1 case. It does **not** register a Möbius obligation. Instead it proves Σ_{n≤x} μ(n) ≪ x/(log x)^A from Siegel–Walfisz at q = 1, by the same elementary induction (sketched in the appendix). It then discharges `theorem13_2_obligation` from `siegelWalfisz_obligation`, leaving the Bombieri–Vinogradov theorem conditional on Siegel–Walfisz alone. The plan's Briefs D/E (zero-free region, Perron) are not needed.

**The honesty frame:**
- Everything in this brief is **unconditional** and elementary: algebra of multiplicative functions, and a mean-value theorem whose hypothesis is that the prime sum is small.
- It proves nothing about the distribution of primes by itself.
- `theorem13_2_obligation` stays open and frozen after this brief. Only its κ = 0 half is proved, as a separate theorem.
- Nothing is called new. Exercise 14.8 is a textbook exercise; writing it out is formalisation, not new mathematics.

## Read first

- `AGENTS.md`, including Brief 68's rule on regenerating the obligation baseline.
- `docs/theorem13_2_plan.md`, and §25 of `docs/sg_character_large_sieve.md`, especially §25.7.
- `docs/STATUS.md`.
- The appendix of this brief: the reviewer's derivation that M′ is linear in M.
- `MoebiusProgressions.lean` (Brief 67), for `theorem13_2_obligation` and the existing multiplicative-function lemmas, and `DivisorArithmetic.lean` (Brief 54).

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`: only the T0 files may be uncommitted. Push `master` (never force). **Push the `brief-68` tag** (at `365afc5`), and verify `master` and the tags `brief-65` to `brief-68` with `git ls-remote`. Create this brief's tag `brief-69` locally at the end and do not push it. Push `master` at the end.

## T0. Housekeeping (own commit)

Commit these unchanged, in one commit:

- `specs/math-atlas-brief-69.md`;
- `review/independent_scoring/brief-68-scoring-results.md`;
- the reviewer's paper update `paper/Sophie Germain primes and the arithmetic input.md` and `.docx` (version 30: the abstract, the §24.2 fixes, no em dashes).

## WS0. Make the gate reproducible (own commit, first)

The reviewer found that `check.sh` **fails on a fresh clone**. `tools/check_doc_links.py` reports `lean/.lake/scratch/facts43.lean` and `foldercheck43.lean` (cited by the frozen `docs/sg_paper_facts.md`) as broken. They are gitignored scratch files that exist only on your machine.

1. Make the checker resolve references against **tracked** files (`git ls-files`), not the working tree.
2. Handle references to gitignored or untracked paths with an explicit allowlist entry giving the reason (for example "gitignored scratch file named in a frozen document"), as for the 7 external references.
3. Verify the checker gives the same result on a clean checkout. Use `git worktree add` into a gitignored folder inside the repository, run only the link checker there, then remove the worktree. No build is needed for that.
4. Do not edit the frozen document.

## WS1. Λ_f, τ_f and the identities of §14.1 (own commits; plan Brief A)

First, extract at the page (book pp. 143–144 and anything they cite), into a new §26.1 of the large-sieve notes: (14.1)–(14.4) verbatim, the definitions of Λ_f and τ_f, the decomposition f = τ_f ∗ r_f, and the bound (14.4) with its exact form.

New file `lean/PsiQ2/SophieGermain/LowerBound/MeanValueElementary.lean`. Wire it into the library root, the axiom audit and `check.sh`. All earlier files are frozen.

1. **Λ_f.** For a multiplicative f : ArithmeticFunction ℂ with f(1) = 1, define Λ_f by f·log = Λ_f ∗ f (14.1). Prove it is supported on prime powers and that Λ_f(p) = f(p) log p.
   - If mathlib's `ArithmeticFunction` has no convenient inverse for general ℂ-valued multiplicative functions, define Λ_f prime power by prime power through the recursion that (14.1) gives at p^m. Then prove (14.1) multiplicatively.
   - Record which route you took.
2. **τ_f** (14.3): τ_f(p^m) = binom(f(p) + m − 1, m), the generalised binomial coefficient with a complex top argument. Prove:
   - τ_f is multiplicative and τ_f(p) = f(p);
   - Λ_{τ_f}(p^m) = f(p) log p for every m ≥ 1, so |Λ_{τ_f}| ≤ kΛ when |f(p)| ≤ k;
   - |τ_f| ≤ τ_k when |f(p)| ≤ k, with τ_k the k-fold divisor function, for k ∈ {1, 2}.
3. **r_f** with f = τ_f ∗ r_f. Prove:
   - r_f(p) = 0, so r_f is supported on squarefull integers;
   - |r_f(p^m)| ≤ τ_{2k}(p^m) when |f| ≤ τ_k;
   - Σ_{n≤y} |r_f(n)| ≤ c_k y^{3/4} for y ≥ 1, with an explicit or existential c_k (any exponent below 1 will do; record yours);
   - the consequence Σ_{n>R} |r_f(n)|/n ≤ c′_k R^{−1/4} (or your exponent).
4. **(14.2)**: Σ_{n≤x} f(n) log n = Σ_{a≤x} Λ_f(a) Σ_{b≤x/a} f(b), and the split at a ≤ x^ε used in the appendix.

Each piece is its own lemma. k ∈ {1, 2} is all that is needed: k = 1 for this brief's endpoint, and k = 2 for Brief 70's g = f ∗ 1. Prove the k-general version only if it costs nothing extra.

## WS2. Exercise 14.8 with the constant linear in M (own commits; plan Brief B)

Extract Exercise 14.8 and its hint verbatim (book p. 155) into §26.2. Then prove, in the same file:

```
theorem exercise14_8_linear (k : ℕ) (hk : k = 1 ∨ k = 2) (A : ℝ) (hA : (k : ℝ) ≤ A) :
    ∃ c₁ c₂ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧
      ∀ (f : ArithmeticFunction ℂ) (M : ℝ), f.IsMultiplicative → 0 ≤ M →
        (∀ n, ‖f n‖ ≤ (tauK k n : ℝ)) →   -- |f| ≤ τ_k, with τ_k as WS1 defines it
        (∀ x : ℝ, 2 ≤ x →
          ‖∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, f p * (Real.log p : ℂ)‖ ≤ M * x / Real.log x ^ A) →
        ∀ x : ℕ, 2 ≤ x →
          ‖∑ n ∈ Finset.Icc 1 x, f n‖ ≤ (c₁ * M + c₂) * x / Real.log x ^ (A - k + 1)
```

The shape is a guide: τ_k in your WS1 form, and the condition on A as small as the proof allows, provided A − k + 1 > 0. **The non-negotiable features:**
- the constant is c₁·M + c₂, with c₁ and c₂ depending only on k and A;
- the bound holds for every natural x ≥ 2.

The proof follows the book's hint and the appendix:
1. Reduce to F = τ_f, using WS1 item 3: Σ f = Σ_r r_f(r) S_F(x/r), split at r ≤ √x.
2. Prove the identity S_F(x) log x = Σ_{n≤x} F(n) log n + ∫_1^x S_F(t)/t dt, or its discrete form.
3. Split (14.2) at a ≤ x^ε, with ε chosen in terms of k and A only.
4. Run strong induction on x (or the book's dyadic induction), with the inductive constant B = 2c(M + 1) + (base case bound).

Each estimate is its own lemma: Mertens-type bounds such as Σ_{a≤y} Λ(a)/a ≤ log y + 2 (search the library first; Brief 66's prime-reciprocal work and Brief 54 may have them), the divisor-sum bound Σ_{b≤y} τ_k(b)/b ≤ (1 + log y)^k, and the integral bound.

## WS3. The κ = 0 case of Theorem 13.2 (own commit)

```
theorem theorem13_2_kappa_zero : <the body of theorem13_2_obligation with κ fixed to 0>
```

Write the statement by **literally instantiating** the frozen obligation's binders with κ = 0 (`(0 : ℤ)` where κ appears). Then Brief 70 can combine it with the κ = −1 case by cases on `κ = 0 ∨ κ = −1`. Prove, as a separate small lemma, that it is exactly that instance: for example, `theorem13_2_obligation ↔ (κ = 0 case) ∧ (κ = −1 case)`, or a direct `rfl`-style restatement. The reviewer will check this.

The proof:
- For 2 ≤ x < Q, |Σ_{p≤x} f(p) log p| ≤ θ(x) ≤ (log 4)x ≤ (log 4)·x·(log Q)^A/(log x)^A. So the hypothesis of `exercise14_8_linear` (k = 1) holds with M = C(A) + (log 4)(log Q)^A. Use the library's Chebyshev bound.
- Apply it at A = J + 1. With k = 1 the exponent is J + 1.
- Bound (log Q)^{J+1} below by (log 2)^{J+1} to absorb the constant part. The result is K·x·(log Q)^{J+1}/(log x)^{J+1} for every x ≥ 2, which covers the obligation's range x ≥ exp((log Q)^{1+ε}).
- K must depend only on ε, J and the function C, as the obligation's quantifier order requires.

The obligation audit's baseline will change, because there is a new headline theorem. Regenerate it deliberately and say why, following Brief 68's rule. `theorem13_2_obligation` itself stays **open**: no theorem concludes it yet.

## WS4. Records (own commit)

- §26.3 register: `theorem13_2_obligation` is still open; its κ = 0 half is proved as `theorem13_2_kappa_zero`; the κ = −1 half is Brief 70's work.
- `docs/STATUS.md`: add the new unconditional results.
- `docs/theorem13_2_plan.md`: record that B is done, that D/E are replaced by the elementary Möbius route (pointing to this brief's appendix), and Brief 70's scope.
- The notebook Brief-69 section, the route note, `docs/INDEX.md`, `ARCHITECTURE.md`, and one README sentence. The sentence must say that the κ = 0 case of Theorem 13.2 is proved unconditionally and the theorem as registered is still open.

## WS5. Freeze (own commits)

`FINGERPRINT_brief69.txt` wired into `check.sh`. Extend the axiom audit to every new declaration; expected only the standard three. No apostrophe-suffixed names. Then `bash PsiQ2/check.sh`, requiring `CHECK_EXIT:0`, with the obligation-baseline and link checks active. Create the local tag `brief-69` (not pushed), push `master`, and confirm with `ls-remote`.

## Stop rules

- **Partial delivery.** WS1 is a complete result by itself. If WS2 stalls, freeze WS1 and whatever of WS2 compiles, document the exact remaining gap, and finish WS4 and WS5.
- **Linearity.** If the induction only closes with a constant non-linear in M, stop WS2 and report the dependence you get, with the step that forces it. Do not change WS3's statement to compensate.
- **Scope.** No work on the κ = −1 case or the Möbius sum; that is Brief 70.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-69-stall.md` with the verbatim goal.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`. Never edit fingerprint-pinned statements or frozen documents.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources; extraction is done at the page.
- Nothing is called new, novel or a discovery. No posting. Do not bump mathlib.

## Out of scope

- The κ = −1 case, the Möbius sum bound and Siegel–Walfisz.
- Theorem 13.2 in general (other κ, other k, the main terms).
- The paper (the reviewer updates it at review).

## Report

- WS0: the fix, and the clean-checkout check result.
- WS1–WS2 extraction page references, and any difference from the expected shapes.
- The statements of `exercise14_8_linear` and `theorem13_2_kappa_zero`, and the instance lemma.
- The obligation-baseline diff, and why it changed.
- Line count against the estimate: 2000–4000.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.

---

## Appendix: the reviewer's derivations

These are proof sketches, not literature claims. Constants c, c′, … depend only on k and A unless stated otherwise.

### A1. Exercise 14.8 with M′ linear in M

Let F be multiplicative with |Λ_F| ≤ kΛ, |F| ≤ τ_k. Let S(y) = Σ_{n≤y} F(n) and P(y) = Σ_{a≤y} Λ_F(a). Assume |Σ_{p≤y} F(p) log p| ≤ M y/(log y)^A for y ≥ 2. The prime powers p^m with m ≥ 2 add at most k√y log y, so |P(y)| ≤ (M + c) y/(log y)^A for y ≥ 2. Put A′ = A − k + 1. The claim is |S(x)| ≤ B x/(log x)^{A′} for all x ≥ 2, with B = c₁M + c₂.

- **The log weight.** S(x) log x = Σ_{n≤x} F(n) log n + ∫_1^x S(t)/t dt.
- **The split.** Σ_{n≤x} F(n) log n = Σ_{ab≤x} Λ_F(a)F(b) = Σ_{a≤x^ε} Λ_F(a) S(x/a) + Σ_{b<x^{1−ε}} F(b)[P(x/b) − P(x^ε)].
- **The second sum** is at most
  - Σ_{b<x^{1−ε}} τ_k(b)·2(M + c)(x/b)/(ε log x)^A
  - ≤ 2(M + c) ε^{−A} x (1 + log x)^k/(log x)^A
  - ≤ c′(M + 1) ε^{−A} x (log x)^{1−A′}.

  **This is the only place M enters, and it enters linearly.**
- **The first sum.** By strong induction, |S(y)| ≤ B y/(log y)^{A′} for 2 ≤ y < x, and x/a ≥ x^{1−ε}. So the first sum is at most k B x (1 − ε)^{−A′} (log x)^{−A′} Σ_{a≤x^ε} Λ(a)/a ≤ k B x (1 − ε)^{−A′}(ε log x + 2)(log x)^{−A′}. The terms with x/a < 2 are absent, since a ≤ x^ε < x/2.
- **The integral** is at most O(1) + B ∫_2^x (log t)^{−A′} dt ≤ c″ B x/(log x)^{A′} + O(1).
- **Dividing by log x:**

  |S(x)| ≤ [kε(1 − ε)^{−A′} + (2k(1 − ε)^{−A′} + c″)/log x]·B x/(log x)^{A′} + c′(M + 1) ε^{−A} x/(log x)^{A′}.

  Choose ε = ε(k, A) with kε(1 − ε)^{−A′} ≤ 1/4, and x₀ = x₀(k, A) with the 1/log x bracket ≤ 1/4. Then for x ≥ x₀ the bound closes with B = 2c′ε^{−A}(M + 1) + B₀, where B₀ = max_{2≤x≤x₀} |S(x)|(log x)^{A′}/x ≤ (1 + log x₀)^{k−1}(log x₀)^{A′} does not depend on M.

Passing from F = τ_f to f: Σ_{n≤x} f(n) = Σ_r r_f(r) S(x/r). The terms r ≤ √x use the bound for S and Σ_r |r_f(r)|/r < ∞. The terms r > √x use the trivial |S(y)| ≤ y(1 + log y)^{k−1} and the tail Σ_{r>√x} |r_f(r)|/r ≪ x^{−1/8}. Both are linear in B, hence in M.

### A2. The Möbius sum from the Prime Number Theorem (for Brief 70; do not build it now)

Assume |ψ(y) − ⌊y⌋| ≤ C_A y/(log y)^A for y ≥ 2. Let M(x) = Σ_{n≤x} μ(n) and R(y) = ψ(y) − ⌊y⌋ = Σ_{b≤y}(Λ(b) − 1).

- From μ·log = −μ ∗ Λ = −μ ∗ (Λ − 1) − δ:

  Σ_{n≤x} μ(n) log n = −Σ_{b≤x^ε}(Λ(b) − 1) M(x/b) − Σ_{a<x^{1−ε}} μ(a)[R(x/a) − R(x^ε)] − 1.

- The b = 1 term is +M(x); move it to the left.
- The second sum is ≪ C_A ε^{−A} x (log x)^{1−A}.
- The first sum, for 2 ≤ b ≤ x^ε, uses induction with Σ_{b≤y} (Λ(b) + 1)/b ≤ 2 log y + c. That gives a factor 2ε(1 − ε)^{−A} on the inductive constant, which is below 1/4 for small ε.

So the same induction gives |M(x)| ≤ B x/(log x)^A for every A, with no loss of exponent. The hypothesis is the case q = 1 of `siegelWalfisz_obligation`, whose θ-form Brief 67 already derived (ψ − θ ≪ √x log x is elementary).

Then the κ = −1 case of the obligation (Exercise 14.9): write f = μ ∗ g with g = f ∗ 1, so |g| ≤ τ_2 and Σ_{p≤x} g(p) log p = Σ_{p≤x} f(p) log p + θ(x), which is small for x ≥ Q. Then:
- apply A1 with k = 2 to g;
- split Σ_{n≤x} f(n) = Σ_{ab≤x} g(a)μ(b) at √x;
- use the range x ≥ exp((log Q)^{1+ε}) to trade the (log Q)^A from M for powers of log x, taking A large in terms of J and ε.
