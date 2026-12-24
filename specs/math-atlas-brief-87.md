# Math Atlas: Brief 87

Siegel–Walfisz, part 4 (Stage Z): the zero-free region with at most one exceptional zero, Landau's theorem, and Page's theorem

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Stage B is complete (Briefs 85–86):
- uniform bounds for L(s, χ) on Re s ≥ σ₀;
- the facts on Re s > 1;
- Landau's lemma;
- the zero count and partial-fraction formula near 1 + it (`lzero_count`, `lzero_logDeriv_tenth`);
- Lemma 12.2 (`lemma12_2`).

This brief builds Stage Z of the blueprint (`docs/siegel_walfisz_plan.md`):
- **Z1:** GSM 203 Theorem 12.3 (p. 119). There is an absolute c₁ > 0 such that, among all characters mod q, the region σ ≥ 1 − c₁/log(q·max{1, |t|}) contains at most one zero. If that zero exists, it is real and simple, and it belongs to a real non-principal character.
- **Z2:** Landau's Theorem 12.5 (p. 123). Exceptional zeros of two real characters not induced by the same primitive character repel.
- **Z3:** Page's Corollary 12.7 (p. 124).

All three are effective, and none uses Siegel's theorem.

**The honesty frame:**
- No obligation changes status.
- These are classical theorems about L-functions; nothing about primes follows from them on their own.
- The possible exceptional zero is **not** excluded here. Its treatment is Stage S (Siegel), which is ineffective.
- Nothing is called new.

## Read first

- `AGENTS.md`.
- `docs/siegel_walfisz_plan.md`:
  - Stage Z;
  - §5, the design decision for the exceptional zero (`Option (ExceptionalData q)`);
  - Stage E, which consumes Z1 as "(Z1)" in §42.4.
- GSM 203 pp. 119–124, at the page: Theorem 12.3 and its proof, the remark on Theorem 8.3 for the principal character, Theorem 12.5, and Corollaries 12.6 and 12.7.
- §43.3 of the notes (why `lemma12_2` covers every configuration in the proof of Theorem 12.3), and the Brief 86 scoring, notes 1–3.
- The frozen Brief 85–86 files:
  - `LFunctionRightHalf.lean`: `logDeriv_LFunction_norm_le`, `vmSum_le_pole`;
  - `LFunctionZeros.lean`: `lzeroFn`, its zero and order equivalence with `LFunction χ` away from 1, `lemma12_2`, `lzero_logDeriv_tenth`.
- In the pinned mathlib:
  - `DirichletCharacter.LFunction_ne_zero_of_one_le_re` and `LFunction_apply_one_ne_zero`;
  - `LFunctionTrivChar_eq_mul_riemannZeta`, `riemannZeta_ne_zero_of_one_le_re`;
  - `LSeries_twist_vonMangoldt_eq`;
  - `DirichletCharacter.changeLevel`, `conductor`, `IsPrimitive`, `primitiveCharacter`;
  - `analyticOrderAt`.

**The junk value at s = 1.** Mathlib assigns `LFunction (1 : DirichletCharacter ℂ q) 1` a junk value at the pole. Every statement about zeros must exclude s = 1, by the hypothesis ρ ≠ 1 or by working with `lzeroFn`, so that no conclusion rests on that value.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-86` tag** (at `9135877`), and verify `master` and the tags `brief-65` to `brief-86` with `git ls-remote`. Create `brief-87` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-87.md`;
- `review/independent_scoring/brief-86-scoring-results.md`.

## WS1. The positivity inequalities on Re s > 1 (own commits)

New file `lean/PsiQ2/Analytic/ZeroFreeRegion.lean`.

The book writes the argument through the distance function D_σ ((8.4), the triangle inequality on p. 120 and (12.7) on p. 121). You may follow it, or use the classical equivalent inequalities below, which come straight from the Dirichlet series of −L′/L on σ > 1. Say which you used, and record the correspondence with (12.4) and (12.7) in the notes.

Throughout, write χ₀ for the principal character mod q, and P(s, ψ) := −Re(L′/L(s, ψ)) for σ > 1, in the `LFunction` form, transferred from the `LSeries` form by `LSeries_twist_vonMangoldt_eq`.

1. **The 3–4–1 inequality.** For every χ mod q, real γ and σ > 1:

   3·P(σ, χ₀) + 4·P(σ + iγ, χ) + P(σ + 2iγ, χ²) ≥ 0.

   It follows from Σ_n Λ(n) n^{−σ} Re(3·χ₀(n) + 4·χ(n)n^{−iγ} + χ²(n)n^{−2iγ}) ≥ 0. For (n, q) = 1, the bracket is 3 + 4cos θ + cos 2θ = 2(1 + cos θ)² ≥ 0.
2. **The pair inequality.** For real characters χ₁ mod q₁ and χ₂ mod q₂, both lifted to a common modulus Q (for example q₁q₂ or lcm(q₁, q₂), with `changeLevel`), and σ > 1:

   P(σ, χ₀ mod Q) + P(σ, χ₁′) + P(σ, χ₂′) + P(σ, χ₁′χ₂′) ≥ 0,

   from (1 + χ₁(n))(1 + χ₂(n)) ≥ 0 at (n, Q) = 1. Here χ₁′ and χ₂′ are the lifts.
3. **Lifting.** Lifting a character to a multiple modulus changes L′/L on σ > 1 by at most Σ_{p∣Q} log p/(p^σ − 1) ≤ K·log Q. State it, and prove it from the Euler factors or the Dirichlet series. This is the (12.1) step for the lift, not for the primitive character.
4. **The principal bound:** P(σ, χ₀) ≤ 1/(σ − 1) + K for 1 < σ ≤ 2, from `logDeriv_LFunction_norm_le` and `vmSum_le_pole`.

## WS2. The principal character: the zero-free region for ζ (own commit)

The book reduces the principal case to Theorem 8.3 (the region for ζ, p. 86). For χ₀ mod q:
- the zeros of L(s, χ₀) in Re s > 0 are those of ζ, by `LFunctionTrivChar_eq_mul_riemannZeta`, since the factors 1 − p^{−s} vanish only on Re s = 0;
- so the principal case of Z1 follows from a region for ζ.

Prove:
1. **The region for ζ.** There is an absolute c > 0 such that ζ(β + iγ) = 0 with β + iγ ≠ 1 implies β < 1 − c/log(|γ| + 2).
   - **Route for large |γ|:** WS1 item 1 with χ = χ₀ mod 1, `lemma12_2` with Z = {ρ} at height γ, and with Z = ∅ at height 2γ.
   - **Route for small |γ|,** where the pole at 1 interferes: (s − 1)ζ(s) is continuous and non-zero on a neighbourhood of the compact set {1 + it : |t| ≤ γ₀}, so ζ has no zeros in some rectangle [1 − δ, 1] × [−γ₀, γ₀]. Both δ and γ₀ are absolute, though perhaps not explicit; that is acceptable.
2. **The transfer to χ₀ mod q:** for q ≥ 3, a zero of L(·, χ₀) with ρ ≠ 1 and Re ρ > 0 lies outside σ ≥ 1 − c′/log(q·max{1, |t|}), with c′ absolute. Here log(|γ| + 2) ≤ 2·log(q·max{1, |γ|}) for q ≥ 3.

## WS3. Z1: Theorem 12.3 (own commits)

**The headline.** There is an absolute c₁ > 0 such that for every q ≥ 3, the following holds. Write ℛ_q := {s : Re s ≥ 1 − c₁/log(q·max{1, |Im s|})}, and call (χ, ρ) a *zero in the region* if χ is a character mod q, ρ ≠ 1, ρ ∈ ℛ_q and `LFunction χ ρ = 0`. Then:
1. **its shape:** every zero in the region has χ ≠ 1, χ² = 1 (real), Im ρ = 0, and `analyticOrderAt (LFunction χ) ρ = 1` (simple);
2. **uniqueness across characters:** any two zeros in the region, (χ, ρ) and (χ′, ρ′), have χ = χ′ and ρ = ρ′.

Give the statement exactly this content: both clauses, the ρ ≠ 1 guard, and quantification over every character mod q. The surface form may differ, for example a predicate `InZeroRegion c₁ q χ ρ`.

**The packaged corollary,** in the plan's §5 shape: for each q ≥ 3, an `Option (ExceptionalData q)` such that every zero in the region is the recorded one. `ExceptionalData q` records:
- χ₁, real and non-principal;
- β₁ ∈ (0, 1), real;
- `LFunction χ₁ β₁ = 0`;
- simplicity;
- β₁ ≥ 1 − c₁/log q.

Every other pair (χ, ρ) with `LFunction χ ρ = 0` and ρ ≠ 1 has Re ρ < 1 − c₁/log(q·max{1, |Im ρ|}). This is the form Stage E consumes.

**The proof,** following pp. 119–121, with `lemma12_2` as the Lemma 12.2 input and σ = 1 + 1/(M·L_γ):
- **χ non-real, or |γ| > 1/(2M log q):** WS1 item 1 with Z = {ρ} at height γ, and Z = ∅ at height 2γ for χ². The pole term of χ² = χ₀ at height 2γ is at most 1/(4|γ|) ≤ (M log q)/2.
- **χ real and 0 < |γ| ≤ 1/(2M log q):** Z = {ρ, ρ̄}. Note that ρ̄ is a zero, since L(s̄, χ) is the conjugate of L(s, χ) for real χ; prove this from the Dirichlet series and uniqueness of continuation, or find it in mathlib.
- **χ real and ρ a multiple real zero:** Z = {ρ, ρ}, with m′ = 2 ≤ the order.
- **Uniqueness across characters:** WS1 item 2 with q₁ = q₂ = q, so χ₁χ₂ is non-principal when χ₁ ≠ χ₂ are real. Two distinct real zeros of the same χ are handled by the same inequality with χ₁ = χ₂, or by Z = {β, β′}.
- **The principal character:** WS2.
- **Zeros of different characters at the same point:** these are also covered by uniqueness.

Keep the constants M and c₁ = 1/M² (or your choice) explicit where possible. If some step only gives "M large enough", record the threshold.

## WS4. Z2 and Z3: Landau and Page (own commit)

1. **Landau's theorem (Theorem 12.5).** There is an absolute c > 0 such that, for:
   - real non-principal χ₁ mod q₁ and χ₂ mod q₂;
   - with the lift of χ₁χ₂ to modulus q₁q₂ non-principal. This is the Lean form of "not induced by the same primitive character"; record the equivalence in the notes, with a proof or a precise reference;
   - and real zeros β₁, β₂ ∈ (0, 1) of their L-functions;

   min{β₁, β₂} ≤ 1 − c/log(q₁q₂). The proof is WS1 items 2–3 at modulus q₁q₂, as the book says ("a simple modification of the last part of the proof of Theorem 12.3, starting with (12.7)", p. 123). Write the details in the notes, since the book leaves them as an exercise.
2. **Page's theorem (Corollary 12.7).** There is an absolute c > 0 such that, for Q ≥ 3, two primitive real characters of conductors ≤ Q, each with a real zero > 1 − c/log Q, are the same character: the same modulus, and equal after transport along that equality. State this honestly, in whatever form avoids dependent-type traps, and explain the form in the notes. The proof: distinct primitive characters are not induced by the same primitive character, and log(q₁q₂) ≤ 2 log Q.

Corollary 12.6 is optional.

## WS5. Audit, records and freeze

**Audit.**
- Add the headlines:
  - WS1: the 3–4–1 and pair inequalities, the lifting bound;
  - WS2: the ζ region and its transfer;
  - WS3: Z1 and its packaged corollary;
  - WS4: Landau and Page.
- All have no premises.
- Regenerate the baseline deliberately. No existing line changes; `siegelWalfisz_obligation` stays `status=open`.
- The records check and the endpoint check must pass.

**Records.**
- §44 of the notes, including the Landau details (WS4 item 1).
- `docs/siegel_walfisz_plan.md`:
  - mark Z1–Z3 built, with the declaration names;
  - restate (Z1) in §42.4 to cite the built theorem, and check that its form (the region with log(q·max{1, |t|}), and the `Option` packaging) supplies what the E3 derivation assumes. The derivation uses L = log(q(T + 2)), a smaller region, so the implication should be one line; write it.
- `docs/STATUS.md`, the notebook, the route note, `docs/INDEX.md`, `ARCHITECTURE.md`, and the README's latest-frozen-brief line.

**Freeze.**
- `FINGERPRINT_brief87.txt`, wired into `check.sh`.
- The axiom audit extended (standard three only), with no apostrophe names.
- `CHECK_EXIT:0`.
- **Commit every records edit before the freeze.** Commit the README line and the fingerprint file together.
- The local tag `brief-87`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules and partial delivery

- **Never conclude anything from `LFunction 1 1`.** Guard ρ ≠ 1.
- **Never weaken Z1** to drop the uniqueness across characters or the simplicity clause without saying so. If one clause stalls, freeze with the other, and state plainly in the notes and the report which clause is missing.
- **Order of work:** WS1 → WS2 → WS3 → WS4. WS4 may be left for Brief 88 if WS3 runs long; say so.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-87-stall.md` with the verbatim goal.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never edit fingerprint-pinned statements or frozen documents; errata go in `docs/corrections.md`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources; cite pages.
- External formalisations (PrimeNumberTheoremAnd's zeta zero-free region) may be studied. Anything adapted is adapted with attribution under Apache 2.0. It is not a dependency; do not bump mathlib.
- Nothing is called new, novel or a discovery. No posting.

## Out of scope

- Siegel's theorem and Theorem 12.8 (Stage S).
- The contour shift (Stage E).
- Any claim that the exceptional zero does not exist.
- Any change to `siegelWalfisz_obligation`.
- The paper (the reviewer updates it).

## Report

- WS1: the inequalities as built, and whether the D_σ form or the classical form was used.
- WS2: the ζ region as built; whether its small-|γ| constants are explicit.
- WS3: Z1 as built, both clauses; the packaged corollary; the constants M and c₁, or the thresholds.
- WS4: Landau and Page as built; the Lean form of "not induced by the same primitive character", and of "the same character" in Page.
- The obligation-baseline diff.
- Line count.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
