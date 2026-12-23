# Math Atlas: Brief 75

The switched sums, and the dyadic Chen chain: a P₂ endpoint for 2p + 1 from named hypotheses

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

Brief 73 proved the margin: M(1/1000) ≥ 1/100. Brief 74 registered the linear sieve and bounded the main and small terms with exactly the margin's constants (`chenMainSmall_combined`). What is left of Chen's weighted sum is the **switched terms T₁ and T₂**. After them comes the assembly into a positive weighted count, and then the P₂ conclusion.

Brief 74's WS0(d) found that the switched sieve must sift by the prime 2, at density 1/2. Only then does the factor u₂/φ(u₂) = 2 in X_j cancel and give the printed (3/5)F(3)δ term. The registered `almostPrimeDistribution_obligation` covers odd moduli only. It is faithful to the hypothesis as stated, but it does not supply that.

**The plan, and why in this order.** This brief:
1. registers the switched distribution **in the form the argument actually consumes**, as one new named hypothesis;
2. proves everything else needed for the P₂ endpoint: the density (6.3), the switched sieve, the normalisation, and the dyadic chain.

Brief 76 then proves that new hypothesis from Siegel–Walfisz: a bilinear Bombieri–Vinogradov, with the chapter-26 machinery the project already has. Doing the bookkeeping first checks every constant end to end before the hard analysis is built. If a normalisation is wrong, it shows up here, cheaply.

**Endpoint:**

```
theorem exists_prime_almostPrime_two_mul_add_one_of_linearSieve
    (hLS : linearSieve_obligation) (hSW : siegelWalfisz_obligation)
    (hSD : switchedDistribution_obligation) :
    ∀ P₀ : ℕ, ∃ p, P₀ < p ∧ p.Prime ∧ IsAlmostPrime 2 (2 * p + 1)
```

Its premises must be exactly these three named hypotheses.

**The honesty frame:**
- The endpoint is conditional on three named hypotheses. The linear sieve and Siegel–Walfisz are classical and not proved here. The switched distribution is classical in kind and is to be derived from Siegel–Walfisz in Brief 76.
- The analogue of Chen's theorem for 2p + 1 is known (Chen's method; see the paper's [9]). This is the textbook argument, formalised, and it is not new.
- It is not evidence about Sophie Germain primes.
- Brun's survivor bound remains the only unconditional lower bound.

## Read first

- `AGENTS.md`.
- `docs/chen_positivity_plan.md`, including "Status after Brief 74".
- §31 of `docs/sg_character_large_sieve.md` (Brief 74 WS0, the fidelity reading, and (d) in particular), §30 and §28.2.
- The Brief 74 files: `LinearSieve.lean`, `MertensPowerRange.lean`, `ChenMainTerms.lean`, `ChenSmallTerm.lean`.
- `ChenMargin.lean` (`chenDelta1`, `chenDelta2`, `sieveF0`, `two_chenMargin_eq`).
- `ChenWeight.lean` (`chenWeight2`, `chenTriplesSmall`, `chenTriplesLarge`, `chenWeight2_pos_isAlmostPrime`).
- `ChenDecomposition.lean` and `ChenExceptionBound.lean`: frozen, read for the proofs to transfer.
- `AnalyticObligations.lean`: `msInB1`, `msInB2`, `msSwitchedCount`, `msBTotal`, `msPhiL2`.
- `pntLogPowerError_of_siegelWalfisz`.

Build with `cd lean && lake build`. The gate is `bash PsiQ2/check.sh` from `lean/`, in Git Bash.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Verify `git status`. **Push the `brief-74` tag** (at `d5056c5`), and verify `master` and the tags `brief-65` to `brief-74` with `git ls-remote`. Create `brief-75` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-75.md`;
- `review/independent_scoring/brief-74-scoring-results.md`;
- the paper `.md` and `.docx` (version 36: Hypothesis (LS) and Theorem 37).

Commit nothing else in T0.

## WS0. Extraction (own commit, before any Lean)

Write a new §32.1 of the notes, citing [MS2017] pages, for the instance L₁(n) = n + 1, L₂(n) = 2n + 3, n ∈ [x, 2x).

1. **Multiplicity.** Is T_j weighted by representations, a_m = #{(p₁, p₂, p₃) in the range of T_j : p₁p₂p₃ = m}, or by the indicator of B_j? The library's `chenTriplesSmall` and `chenTriplesLarge` count triples, and the reviewer expects the paper does too. Record which, and that (6.3)'s δ(B_j) is the density for that weighting.
2. **The switched sieve.** Record:
   - the sequence (n + 1, weighted by a_{2n+3});
   - the sifting range: all primes below x^{1/6}, including 2;
   - the density: δ(2) = 1/2 and δ(p) = 1/(p − 1) for odd p, that is ∏_{p∣d} δ(p) = 1/φ(2d) for squarefree d;
   - the level x^{1/2−ε}, and u = 3 − 6ε.
3. **The normalisation closes.** On paper, with X₁ ~ x/log x, show that X_j ~ 2δ_j·x/log x and V₂(x^{1/6}) = ½·∏_{odd q < x^{1/6}}(1 − 1/(q − 1)) ~ ½·(3/5)·V₁(x^{1/10}). Then X_j·V₂(x^{1/6}) ~ δ_j·(3/5)·X₁V₁(x^{1/10}), which matches `chenMargin`'s (3/5)F₀(3 − 6ε)(½δ₁ + δ₂) once the ½ and 1 weights of T₁ and T₂ are applied.

**Stop rule:** if item 3 does not close, stop after WS0 and report the discrepancy.

## WS1. `switchedDistribution_obligation` (own commits)

New file `lean/PsiQ2/SophieGermain/LowerBound/SwitchedDistribution.lean`, marked conditional. Earlier files are frozen.

For j = 1, 2, let a_j(x, m) be the number of triples (p₁, p₂, p₃) of primes with p₁p₂p₃ = m, satisfying the constraints of `chenTriplesSmall` or `chenTriplesLarge` with z = x^{1/10}, y = x^{997/3000} and N = 4x + 3. Use the real thresholds, consistent with `msInB1` and `msInB2` at ε = 1/1000. Write W_j(x) = Σ_{2x+3 ≤ m < 4x+3} a_j(x, m).

**The obligation** (the reviewer's proposed form; adapt the details as WS0 finds, and record every change):

> For j = 1, 2 and every A > 0, eventually in x,
>
> Σ_{r ≤ x^{1/2−1/1000}, r squarefree} | Σ_{2x+3 ≤ m < 4x+3, m ≡ 1 (mod 2r)} a_j(x, m) − W_j^{(r)}(x)/φ(2r) | ≤ x/(log x)^A,
>
> where W_j^{(r)}(x) is the sum of a_j(x, m) over the m coprime to r.

This counts n ∈ [x, 2x) with r ∣ n + 1, weighted by a_j(x, 2n + 3), for all squarefree r, even r included. For odd r it agrees in substance with `almostPrimeDistribution_obligation` (Hypothesis 6.3(2)), but with absolute values rather than well-factorable weights. Document the relation in the docstring. Do not edit or re-register the old obligation.

**Required:**
1. A docstring giving:
   - why this form is needed (Brief 74 WS0(d));
   - that it is a Bombieri–Vinogradov statement for a convolution α ∗ β, where α sits on p₁p₂ in [x^{1/5}, x^{2/3}] and β on primes;
   - that statements of this kind are classical (Bombieri–Friedlander–Iwaniec, Motohashi; cite only what you open);
   - that Brief 76 is to derive it from `siegelWalfisz_obligation`.
2. **A numerical sanity check of the normalisation**, not a proof. Write a script in `scripts/` that computes, for x = 10⁶ and 10⁷ and each squarefree r ≤ 200, the class count against W_j^{(r)}/φ(2r) for both j. Record in §32.2 the largest relative discrepancy and the total over r. The point is to catch a wrong main term, such as 1/φ(r) in place of 1/φ(2r), before it is built on.
3. A row in the STATUS registry (status open, "to be derived from Siegel–Walfisz, Brief 76"), and an entry in the obligation audit.

## WS2. The density (6.3), upper bound (own commits)

```
theorem switchedMass_le (hSW : siegelWalfisz_obligation) (j : Fin 2) :
  ∀ η > 0, ∀ᶠ x in atTop, W_j x ≤ (δ_j + η) * (2 * x / Real.log x)
```

Here δ₁ = `chenDelta1 (1/1000)` and δ₂ = `chenDelta2 (1/1000)`.

The route:
- for fixed p₁, p₂, count the primes p₃ in [(2x + 3)/(p₁p₂), (4x + 3)/(p₁p₂)) with the PNT from `pntLogPowerError_of_siegelWalfisz`. The interval has length at least about x^{1/3}, uniformly;
- sum over p₁ and p₂ by two-dimensional partial summation, against `MertensPowerRange.lean`, with an upper Riemann sum and monotonicity of the integrand in each variable;
- pass to the double integral. The constraint p₁p₂² ≤ 4x + 3 gives the limit (1 − α₁)/2, since log(4x + 3)/log x → 1.

Only the upper bound is needed. If a finite partition with an explicit η is easier than "for every η", that is acceptable, provided the loss fits the margin (see WS5).

## WS3. The switched sieve (own commit)

Apply `linearSieve_obligation` to:
- the sequence k ∈ [x + 1, 2x] with weight a_j(x, 2k + 1);
- the sifting set: the primes below x^{1/6}, including 2;
- δ as in WS0 item 2;
- X = W_j, the level D = x^{1/2−1/1000} and u = 3 − 6/1000.

The hypotheses come from these sources:
- Axiom 2 comes from Brief 72's product bound, with the factor at 2 absorbed into C.
- Axiom 3 comes from `switchedDistribution_obligation`, plus the correction from W_j^{(r)} to W_j, which is the m sharing a prime with r and negligible.
- D ≤ X comes from WS2 together with a lower bound W_j ≥ c·x/log x. Prove that lower bound by the same route, or by an elementary lower bound for one sub-box; WS3 needs only W_j ≥ x^{1/2}.

Then use that T_j(x) ≤ the sifted sum. Here T_j is the dyadic triple correction (see WS5), and each counted triple has m = 2p + 1 with p prime, p > x^{1/6}. Conclude:

```
theorem switched_upper (hLS) (hSW) (hSD) (j : Fin 2) :
  ∀ η > 0, ∀ᶠ x in atTop,
    T_j x ≤ W_j x * V₂ (x^(1/6)) * (2 * exp γ * sieveF0 (2994/1000) + η)
```

## WS4. Normalisation against X₁V₁ (own commit)

Combine WS2, WS3, Brief 74's V₁ ratio (V₁(x^{1/6})/V₁(x^{1/10}) → 3/5), V₂ = ½·V₁ at the same z, and X₁ = `msLogWeightSum x` ≥ (1 − η)x/log x, which is elementary:

```
theorem switched_upper_normalised (hLS) (hSW) (hSD) (j : Fin 2) :
  ∀ η > 0, ∀ᶠ x in atTop,
    T_j x ≤ msLogWeightSum x * V1 (zChen x) * (2 * exp γ * (3/5 * sieveF0 (2994/1000) * δ_j) + η)
```

## WS5. The dyadic Chen chain and the endpoint (own commits)

New file `ChenDyadic.lean`. The frozen p ≤ x chain and `chenL3MissingSpan` are left untouched.

1. **Support and weight.** The dyadic support is the 2p + 1 with p ∈ `primesIn x` and no odd prime below x^{1/10} dividing 2p + 1. Natural parameters: z = ⌈x^{1/10}⌉ and y = ⌈x^{997/3000}⌉, so that for an integer q, q < x^{1/10} ⟺ q < z; prove the equivalences you use. N = 4x + 3. The dyadic weighted sum is the sum of `chenWeight2 z y N m / 2` over the support.
2. **The decomposition.** 2·(weighted sum) = 2S₁ − S₂ − T₁ − 2T₂, where S₁ and S₂ are Brief 74's and T₁, T₂ are the triple counts over the support. Transfer the proof of `two_mul_chenWeightedSum_eq`; Brief 74 found it support-agnostic. Prove that this S₂ is Brief 74's `S2` exactly, or by a cast.
3. **Exceptions.** The squarefull exceptions number at most (4x + 3)/(z − 1), by transferring `chenExceptions_card_le`.
4. **Positivity.** From `chenMainSmall_combined`, `switched_upper_normalised` (×½ for T₁, ×1 for T₂ in the weighted sum, that is ×1 and ×2 in twice the sum), `two_chenMargin_eq` and `chenMargin_ge`:

   2·(weighted sum) ≥ X₁V₁·2e^γ·(2·M(1/1000) − η′) ≥ X₁V₁·2e^γ·(1/50 − η′).

   With η′ < 1/100 and X₁V₁ ≫ x/(log x)² (`V_ge`, Brief 72), this beats the exceptions eventually.
5. **The endpoint.** A positive weighted sum over the support, net of exceptions, gives an m with positive weight, no squared prime in [z, y), and all prime factors at least z. The numerology 4x + 3 < z·y³ holds, since 1/10 + 3·997/3000 > 1. By `chenWeight2_pos_isAlmostPrime`, IsAlmostPrime 2 m with m = 2p + 1 and p > x. Hence the theorem stated at the top.

## WS6. Audit, records and freeze

**Audit.**
- `switchedDistribution_obligation` registered (open).
- The headlines `switchedMass_le`, `switched_upper_normalised` and the endpoint, with premises exactly as stated. The endpoint's must be [linearSieve_obligation, siegelWalfisz_obligation, switchedDistribution_obligation].
- The baseline regenerated deliberately. No existing line changes status.

**Records.**
- §32 of the notes.
- `docs/STATUS.md`: the registry; the paper map refreshed through Theorem 37 and tag brief-74, plus whatever this brief adds; the honest status.
- `docs/chen_positivity_plan.md`: "Status after Brief 75", with Brief 76's task, which is to derive `switchedDistribution_obligation` from Siegel–Walfisz.
- The notebook, the route note, `docs/INDEX.md`, `ARCHITECTURE.md`.
- One README sentence: Chen's argument for 2p + 1 is machine-checked end to end, conditional on the linear sieve, Siegel–Walfisz and the switched distribution, none of which is proved here, and the last of which is to be derived from Siegel–Walfisz next. It is a known result formalised, not a new one.

**Freeze.**
- `FINGERPRINT_brief75.txt`, wired into `check.sh`.
- The axiom audit extended (standard three only), with no apostrophe names.
- `CHECK_EXIT:0`.
- **Commit every records edit before the freeze.**
- The local tag `brief-75`, not pushed. Push `master` and confirm with `ls-remote`.

## Stop rules and partial delivery

- **WS0 item 3** (the normalisation) is a hard stop.
- **WS1's sanity check.** If it shows the proposed main term is wrong, fix the statement to match the data and WS0, record why, and continue. Never register a form the data contradicts.
- **Critical path:** WS0 → WS1 → WS2 → WS3 → WS4. If WS5 stalls, freeze with WS4 and record what remains.
- **The margin budget.** `chenMargin_ge` gives 2·M(1/1000) ≥ 1/50. After the common factor X₁V₁·2e^γ is taken out, the η-losses of all terms together must stay below 1/50. Never change ε or the thresholds to make room silently.
- **Lean.** One kind of reasoning per lemma. If a goal resists after about six attempts, stop. Commit what compiles, push `master` (no tag), and write `review/brief-75-stall.md` with the verbatim goal.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never edit fingerprint-pinned statements or frozen documents; errata go in `docs/corrections.md`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Make small green commits. Keep LF line endings. Write nothing outside the repository. Never read `.env`.
- Literature claims need opened sources.
- Nothing is called new, novel or a discovery. No posting. Do not bump mathlib.
- The script in WS1 is evidence only: no Lean proof may depend on it.

## Out of scope

- Proving `switchedDistribution_obligation` (Brief 76).
- Proving the linear sieve.
- Re-registering or editing `almostPrimeDistribution_obligation`.
- The paper (the reviewer updates it).

## Report

- WS0 findings 1–3, with pages.
- The registered statement verbatim, its relation to Hypothesis 6.3(2), and the sanity-check numbers.
- The statements of `switchedMass_le`, `switched_upper`, `switched_upper_normalised` and the endpoint, with premise lists.
- The η budget actually used.
- The obligation-baseline diff.
- Line count against the estimate: 3000–4500.
- Freeze results, commit hashes, and the local tag.
- Any stall, with its verbatim goal.
