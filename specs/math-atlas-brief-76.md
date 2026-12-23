# Math Atlas: Brief 76

The switched distribution from Siegel–Walfisz: Chen's argument for 2p + 1 on two named hypotheses

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 75 machine-checked Chen's argument for 2p + 1 end to end:

```
exists_prime_almostPrime_two_mul_add_one_of_linearSieve (hLS) (hSW) (hSD)
```

Its third hypothesis, `switchedDistribution_obligation`, was registered as temporary, to be derived from Siegel–Walfisz. This brief derives it. It is a Bombieri–Vinogradov statement for a convolution α ∗ β:
- α lives on k = p₁p₂;
- β is the indicator of primes p₃;
- each variable has its own range, and the product m = kn runs over [2x + 3, 4x + 3).

The project already has every tool the proof needs, specialised to Λ♭ in the proof of Theorem 28 (`BVAssembly.lean`):
- the character expansion;
- the reduction to primitive characters with a coprimality restriction;
- the regrouping of moduli q = d·l;
- the small/large conductor split;
- Theorem 24 (`typeIICharacterSumCorrected_holds`) for the large conductors.

The work is to run that pipeline for a general convolution, and to supply the small-conductor input for primes from Siegel–Walfisz directly.

**Endpoints:**

```
theorem switchedDistribution_of_siegelWalfisz :
    siegelWalfisz_obligation → switchedDistribution_obligation

theorem exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz
    (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation) :
    ∀ P₀ : ℕ, ∃ p, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1)
```

The second must have premises exactly [linearSieve_obligation, siegelWalfisz_obligation]. `switchedDistribution_obligation` then becomes "discharged from SW" in the registry.

**The honesty frame:**
- After this brief, Chen's argument for 2p + 1 is conditional on two classical theorems, the linear sieve and Siegel–Walfisz, neither proved here. Siegel–Walfisz is ineffective.
- The result is known. This is a formalisation of the textbook argument, not a new theorem.
- It is not about Sophie Germain primes. Brun's survivor bound remains the only unconditional lower bound.

## Read first

- `AGENTS.md`.
- §32 of the notes (Brief 75), and `docs/chen_positivity_plan.md` "Status after Brief 75".
- `SwitchedDistribution.lean`: the obligation, `switchedA`, `switchedTriples`, `switchedClass`, `switchedWCoprime`, `switchedLevel`, `zN`, `yN`, `NS`.
- The Theorem 28 pipeline:
  - `BVAssembly.lean` (`small_conductor_sum_le`, `large_conductor_sum_le`, `sum_maxDiscrepancy_mangoldtSeq_le`, and how the discrepancy is expanded and regrouped);
  - `CoprimeReduction.lean` (`characterSum_changeLevel_expansion`);
  - `ConductorReorganization.lean`;
  - `SmallConductor.lean`.
- `TypeIIBridge.lean` (`typeIICharacterSumCorrected_obligation` and `_holds`: f ∗ g with supports in [1, M] and [1, N], the maximum over truncations y ≤ x, and the bracket √(MN) + Q√M + Q√N + Q²).
- `AnalyticObligations.lean` (`siegelWalfisz_obligation`, `primeCountAP`, `logIntegral`).
- `MoebiusPNT.lean` (how Theorem 32 used SW).
- The divisor-arithmetic lemmas: `sum_inv_totient_le_exp_mul_one_add_log`, and the others.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-75` tag** (at `135caeb`), and verify `master` and the tags `brief-65` to `brief-75` with `git ls-remote`. Create `brief-76` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-76.md`;
- `review/independent_scoring/brief-75-scoring-results.md`;
- the paper `.md` and `.docx` (version 37: Hypothesis (SD) and Theorem 38).

Nothing else.

## WS0. The proof on paper (own commit, before any Lean)

Write §33.1 of the notes: a complete paper proof with explicit exponents, organised as below. The reviewer checks it against the Lean. If any step does not close on paper, stop after WS0 and report.

1. **Factorisation.** Prove a_j(m) = Σ_{kn=m} α_j(k)·β_x(n) exactly, where:
   - α_j(k) is the number of prime pairs (p₁, p₂) with p₁p₂ = k satisfying the pair constraints of `chenTriplesSmall` or `chenTriplesLarge` (z ≤ p₁ < y ≤ p₂ and p₁p₂² ≤ N for j = 0; y ≤ p₁ ≤ p₂ and p₁p₂² ≤ N for j = 1);
   - β_x(n) = 1 if n is prime and n ≥ z, and 0 otherwise.

   Check that the constraints p_i ≤ m are automatic. Then |α_j| ≤ 2. For m ∈ [2x + 3, 4x + 3), record the supports: k ∈ [K₀, K₁] and n ∈ [x/K₁, 4x/K₀]. The reviewer's estimate is k ∈ [x^{0.43}, x^{0.67}] and n ∈ [x^{0.33}, x^{0.57}] up to constants. Confirm both with exact exponents, for both j.
2. **Expansion.** With q = 2r (r squarefree, q ≤ 2x^{0.499}), m odd, and coprime-to-r equivalent to coprime-to-q:

   Δ(q) = Σ_{m≡1 (q)} a(m) − W^{(r)}/φ(q) = (1/φ(q))·Σ_{χ ≠ χ₀ (mod q)} χ̄(1)·Σ_{(m,q)=1} a(m)χ(m),

   over m ∈ [2x + 3, 4x + 3).
3. **Primitive reduction and regrouping**, exactly as in the proof of Theorem 28. Each χ is induced by a primitive ξ mod d, with d ∣ q and d > 1. The coprimality restriction (m, q) = 1 factors as (k, q) = 1 and (n, q) = 1. Regroup q = d·l with φ(dl) ≥ φ(d)φ(l), and bound Σ 1/φ(l) by e(1 + log Q).
4. **Small conductors, d ≤ (log x)^B.** For non-principal primitive ξ mod d and any l:

   |Σ_{n∈I, (n,l)=1} β(n)ξ(n)| ≤ φ(d)·max_{(a,d)=1} |π(I; d, a) − li(I)/φ(d)| + ω(l),

   by orthogonality, since the sum of ξ over residues vanishes. Apply `siegelWalfisz_obligation` at the endpoints of each interval I = [(2x + 3)/k, (4x + 3)/k), of length at least about x^{0.33}. Then sum over k with |α| ≤ 2. The SW error e^{−c√log t} with t ≥ x^{0.33} beats every power of log x.
5. **Large conductors, d > (log x)^B.** Split k dyadically, K < k ≤ 2K, so that n ≤ 4x/K. Apply Theorem 24 per conductor shell with M = 2K and N = 4x/K, to f = α·1_{(k,l)=1} and g = β·1_{(n,l)=1}. Express the window [2x + 3, 4x + 3) as a difference of two truncations. The shell (D, 2D] contributes, up to the constant and log factors,

   (1/D)·(√(MN) + D√M + D√N + D²)·√M·√N ≲ x/D + √x(√K + √(x/K)) + D√x.

   Check each term against x/(log x)^A:
   - x/D ≤ x/(log x)^B;
   - √(xK) ≤ x^{0.84};
   - √x·√(x/K) ≤ x^{0.79};
   - D√x ≤ 2x^{0.999}.

   Count the dyadic ranges (O(log x)) and the l-sum.
6. **Assembly.** Given A, choose B so that the total is at most x/(log x)^A for large x, for each j.

## WS1. The convolution BV (own commits)

New file `lean/PsiQ2/SophieGermain/LowerBound/ConvolutionBV.lean`. Earlier files are frozen; reuse them through their statements.

**Recommended shape:** a general theorem, then the instance. The general theorem is about sequences α (bounded) and β that satisfy a small-conductor hypothesis, stated as a hypothesis of the theorem rather than a new obligation:

> for every B, uniformly in d ≤ (log x)^B, non-principal primitive ξ mod d, l ≤ 2x, and intervals I ⊆ [x^{θ}, 4x] of the relevant shape, |Σ_{n∈I, (n,l)=1} β(n)ξ(n)| ≤ C_B·|I|/(log x)^{B′}.

Its conclusion is the BV bound for Σ_q |Δ(q)| with the classes 1 mod q, or a general a coprime to q if that is no harder. Name and shape it as you judge best. The reviewer will check that:
- the general theorem's hypotheses are discharged in the instance;
- no new obligation is registered.

If generalising costs more than specialising, specialise to the instance and say so.

**Reuse before rewriting:**
- If `small_conductor_sum_le`, `large_conductor_sum_le` and the expansion lemmas are tied to `lambdaFlat`, look for the general lemma inside their proofs (the per-shell bound, the regrouping) and state and prove that general form.
- Do not copy large proofs verbatim when a general lemma would serve both.

## WS2. Small conductors from Siegel–Walfisz (own commit)

```
theorem primeCharSum_small_of_siegelWalfisz (hSW : siegelWalfisz_obligation) : ...
```

This is the small-conductor hypothesis of WS1 for β = the primes at least z, from SW by orthogonality, as in WS0 item 4. The ω(l) term covers the primes dividing l. Watch the endpoints: SW is stated for π(x; q, a) with x a natural number and li(x), so the difference over I needs both endpoints at least x₀. Since |I| ≥ x^{0.33}, that holds eventually.

## WS3. The instance and the discharge (own commits)

1. The factorisation a_j = α_j ∗ β_x (WS0 item 1), as an exact identity for the `switchedA` of Brief 75.
2. The support bounds for α_j and β_x.
3. `switchedDistribution_of_siegelWalfisz : siegelWalfisz_obligation → switchedDistribution_obligation`, from WS1 + WS2. Here r squarefree with r ≤ ⌊x^{0.499}⌋ gives q = 2r ≤ 2x^{0.499}. Use `switchedWCoprime` with coprimality to r, and note the equivalence with coprimality to q for odd m.
4. The corollary:

   ```
   theorem exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz
       (hLS) (hSW) := exists_prime_almostPrime_two_mul_add_one_of_linearSieve hLS hSW
         (switchedDistribution_of_siegelWalfisz hSW)
   ```

## WS4. Audit, records and freeze

**Audit.**
- `switchedDistribution_obligation` changes status from open to discharged: by `switchedDistribution_of_siegelWalfisz`, under SW. Follow the convention earlier briefs used for obligations discharged conditionally; for Hypotheses (S), (M) and (T), the registry records "implied by SW".
- The new headlines are `switchedDistribution_of_siegelWalfisz` (premises [siegelWalfisz_obligation]) and the corollary (premises [linearSieve_obligation, siegelWalfisz_obligation]).
- The status change is the only line of the existing baseline that may change, and only as that convention prescribes.
- Regenerate deliberately, and say exactly which existing lines changed and why.

**Records.**
- §33 of the notes.
- `docs/STATUS.md`: the registry and the paper map through Theorem 38. Add the honest status: Chen's argument for 2p + 1 is machine-checked conditional on the linear sieve and Siegel–Walfisz.
- `docs/chen_positivity_plan.md`: "Status after Brief 76", with what remains: the linear sieve itself, and Siegel–Walfisz.
- The notebook, the route note, `docs/INDEX.md`, `ARCHITECTURE.md`.
- One README sentence, replacing Brief 75's: Chen's argument for 2p + 1 is machine-checked end to end conditional on two classical theorems, the linear sieve and Siegel–Walfisz, neither proved here. It is a known result formalised, not a new one.

**Freeze.**
- `FINGERPRINT_brief76.txt`, wired into `check.sh`.
- The axiom audit extended (standard three only), with no apostrophe names.
- `CHECK_EXIT:0`.
- **Commit every records edit before the freeze.**
- The local tag `brief-76`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules and partial delivery

- **WS0.** If the paper proof does not close (an exponent, the coupling of k and n, the small-conductor bound), stop after WS0 and report.
- **Critical path:** WS0 → WS1 → WS2 → WS3. If WS1 stalls on generality, specialise; if it still stalls, freeze what compiles with the obligation still open and record what remains.
- **Never weaken or edit** `switchedDistribution_obligation` to make it provable. If it turns out false or unprovable as stated, stop and report, with the reason.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-76-stall.md` with the verbatim goal.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never edit fingerprint-pinned statements or frozen documents; errata go in `docs/corrections.md`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources. The argument here is the project's own ch. 26 pipeline, so cite Koukoulopoulos ch. 26 for the method, and anything else only if opened.
- Nothing is called new, novel or a discovery. No posting. Do not bump mathlib.

## Out of scope

- The linear sieve.
- Siegel–Walfisz.
- Effectivity.
- The paper (the reviewer updates it).

## Report

- The WS0 paper proof's key exponents: the supports of k and n for both j, and the per-shell bound.
- The statement of the general theorem of WS1, or why you specialised.
- The statements of `primeCharSum_small_of_siegelWalfisz`, `switchedDistribution_of_siegelWalfisz` and the corollary, with premise lists.
- The obligation-baseline diff, with every changed existing line explained.
- Line count against the estimate: 2000–3500.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
