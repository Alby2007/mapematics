# Status of the formal results

A one-page summary of what `lean/PsiQ2` proves, what it proves only under
named hypotheses, and which declaration backs each numbered result of the
Sophie Germain paper. It is a living document, current at Brief 116 (Briefs 111, 114, 115 and 117 were records or tooling only; see below).

The lists of hypotheses below are copied from the machine-checked obligation
audit, not written from memory: `lean/PsiQ2/OBLIGATIONS_baseline.txt`,
produced by `#obligation_audit` (`lean/PsiQ2/Audit/ObligationAudit.lean`;
extended by `Audit/ObligationAuditLater.lean`, `Audit/ObligationAuditRun.lean`,
`Audit/ObligationAuditBrief71.lean`, `Audit/ObligationAuditBrief72.lean`,
`Audit/ObligationAuditBrief73.lean`, `Audit/ObligationAuditBrief74.lean`,
`Audit/ObligationAuditBrief75.lean`, `Audit/ObligationAuditBrief76.lean` and the
files `Audit/ObligationAuditBrief77.lean` to `Audit/ObligationAuditBrief90.lean`) and
compared on every run of `lean/PsiQ2/check.sh`. A *named hypothesis* is a
`Prop` the library defines and uses as an assumption: every `_obligation`, and
the hypotheses `SGDyadic`, `ChenWeightedSieveInput`, `chenL3MissingSpan`,
`primeInputForThm13_2` and the other closed `Prop` definitions the audit
lists. Every theorem named here depends only on Lean's standard axioms
`propext`, `Classical.choice` and `Quot.sound`; the audit checks this for all
620 headline theorems. Since Brief 83 two further checks run in `check.sh`:
`tools/check_records.py` (this page's registry against the baseline, and the
latest-brief lines) and `tools/gen_endpoints.py --check` (the endpoint map
`docs/ENDPOINTS.md`, generated from the baseline).

Since Brief 91 a fourth check, `tools/gen_fidelity.py --check`, re-runs Lean on every
declaration mapped to a paper item (`docs/fidelity_map.tsv`) and compares the result with
`docs/FIDELITY_STATEMENTS.md`. The statement-fidelity audit, item by item, is
`docs/fidelity_audit.md`.

Book pages for Koukoulopoulos, *The Distribution of Prime Numbers* (GSM 203)
are book pages; the zero-based PDF index of the author's preliminary copy is
the book page + 10. Wrong page citations in frozen files are tabulated in
`docs/corrections.md`.

## 1. Unconditional results

Each needs no named hypothesis. Paths are under `lean/PsiQ2/`.

**Sums of element orders.**

- `main` (`Q3/Main.lean`) and `main_sharp` (`Q3/Equality.lean`): for `G` of odd
  order, smallest prime divisor 3, `9 ∣ |G|` and not nilpotent,
  `ψ′(G) ≤ 679/2623`, with the equality cases classified.
- `sophieGermain_sharp`, `sophieGermain_attained`
  (`Parametric/SophieGermain.lean`): the sharp bound and equality cases at a
  prime `q` with `2q + 1` prime. The primality of that particular `q` and
  `2q + 1` is a hypothesis of the theorem; nothing asserts that infinitely
  many such `q` exist.

**Sophie Germain upper bounds.** All are upper bounds for `piSG`.

- `piSG_le_46_of_two_le` (`SophieGermain/AllX42.lean`):
  `piSG x ≤ 46·x/(log x)²` for every `x ≥ 2`.
- `piSG_le_28_of_two_pow99_le` (`SophieGermain/RefinedTail42.lean`): constant
  28 for `x ≥ 2^99`.
- `summable_inv_sophieGermain` (`SophieGermain/Reciprocals.lean`) and
  `piSG_isLittleO_primeCounting` (`SophieGermain/UpperBound.lean`):
  the reciprocals converge, and `piSG = o(π)`.
- `primeCountingAP_le` (`SophieGermain/BrunTitchmarshExplicit.lean`): an
  explicit Brun–Titchmarsh bound for primes in a progression to a prime
  modulus.

**Sieve lower bound for survivors.**

- `sg_brun_lower_bound_exp_two` (`SophieGermain/LowerBound/BrunEndpointExpTwo.lean`):
  Brun's pure sieve in dimension 2. The Sophie Germain sieve survivors up to
  `x` at level `z(x) = exp(log x/(320 log log x))` number at least
  `c·x·(log log x)²/(log x)²` for an explicit `c > 0` and all large `x`.
  It is the project's only unconditional lower bound for sieve survivors, and it
  was the only unconditional lower bound of any kind until Brief 90, after which the
  Chen endpoint and the Brief 72 count also hold unconditionally. It counts sieve
  survivors: it is not a lower bound for `piSG` and not a statement about
  bounded almost-primes. `sg_brun_omega_unbounded_exp_two` is its corollary
  on `Ω(n(2n + 1))`.

**Chen-chain pieces proved outright.**

- `chenWeight2_pos_length_le_two` (`SophieGermain/LowerBound/ChenWeight.lean`):
  the finite combinatorics of Chen's weights.
- `chenExceptions_card_le` (`SophieGermain/LowerBound/ChenExceptionBound.lean`):
  the squarefull-exception count.
- `chen_exception_dominance_witnessed` (`SophieGermain/LowerBound/ChenDominance.lean`):
  the exception-dominance comparison at the witness parameters.

**Large-sieve and bilinear inequalities.** Inequalities about arbitrary finite
sums; none is a distribution estimate.

- `large_sieve_inequality_uniform` (`Analytic/LargeSieve.lean`): the additive
  large sieve with constant `πN + Q²`.
- `characterLargeSieve_holds` (`SophieGermain/LowerBound/CharacterTransfer.lean`):
  the primitive-character large sieve, same constant.
- `coprimeVarianceLargeSieve_holds` (`SophieGermain/LowerBound/CoprimeVarianceProof.lean`):
  the coprime variance form, constant 1, elementary.
- `perron_lemma` (`Analytic/Perron.lean`): Koukoulopoulos' Lemma 7.1 (book
  p. 71) with constant 2.
- `perronDirichlet` (`Analytic/PerronDirichlet.lean`, Brief 84): Perron's
  formula for Dirichlet series, Koukoulopoulos' Theorem 7.2 (book p. 71), with
  the explicit constant `C(172·4^A + 48(4(A+1))^A + 3^A)`; `perronPsiChi`
  (`Analytic/PerronPsiChi.lean`): its case `f = χΛ`, error
  `O(x(log x)²/T + log x)` with an absolute constant; `rectBoundary_residue`
  and `rectBoundary_shift` (`Analytic/RectangleResidue.lean`): the residue
  lemma for rectangles, with explicit principal parts. These are the first
  steps of the proof of Siegel–Walfisz (`docs/siegel_walfisz_plan.md`);
  `siegelWalfisz_obligation` remains open.
- `LFunction_eq_Lps`, `LFunction_norm_le_nonprincipal`,
  `sub_one_mul_riemannZeta_norm_le`, `sub_one_mul_LFunction_one_norm_le`
  (`Analytic/LFunctionBounds.lean`, Brief 85): mathlib's `L(s, χ)` equals the
  partial-summation continuation on `Re s > 0` for non-principal `χ`, and
  polynomial bounds for `L(s, χ)`, `(s − 1)ζ(s)` and `(s − 1)L(s, χ₀)` on
  `Re s ⩾ σ₀ > 0`, uniform in the modulus; `LFunction_norm_ge_right`,
  `logDeriv_LFunction_norm_le`, `vmSum_le_pole`
  (`Analytic/LFunctionRightHalf.lean`): `‖L(s, χ)‖ ⩾ (σ − 1)/σ`,
  `‖L′/L(s, χ)‖ ⩽ −ζ′(σ)/ζ(σ) ⩽ 1/(σ − 1) + K` on `Re s > 1`. Stage B of the
  Siegel–Walfisz blueprint, first half; the obligation remains open.
- `borelCaratheodory_deriv`, `landau_lemma`, `landau_zero_count`
  (`Analytic/LandauLemma.lean`, Brief 86): the derivative form of Borel–Carathéodory and
  Landau's lemma (Koukoulopoulos, Lemma 8.6), pure complex analysis; `lzero_count`,
  `lzero_logDeriv`, `lzero_logDeriv_tenth`, `lemma12_2` (`Analytic/LFunctionZeros.lean`):
  for every character of every modulus, the zeros of `L(s, χ)` near `1 + η + it` number
  `≪ log(q(|t| + 2)) + log(1/η)`, `L′/L` is the sum over them up to the same error, and
  Lemma 12.2 for `1 < σ ⩽ 6/5`. Stage B of the blueprint, completed; the obligation remains
  open.
- `three_four_one`, `pair_inequality`, `pair_inequality_lift`, `pair_inequality_one`,
  `principal_bound`, `lift_logDeriv_bound`, `zeta_zeroFreeRegion`,
  `principal_zeroFreeRegion`, `theorem12_3`, `exceptionalZero_option`,
  `landau_theorem12_5`, `page_corollary12_7` (`Analytic/ZeroFreeRegion.lean`, Brief 87):
  the positivity inequalities on `Re s > 1`, the zero-free region for `ζ` and for `L(s, χ₀)`,
  Koukoulopoulos' Theorem 12.3 (at most one zero in `σ ⩾ 1 − c₁/log(q max{1, |t|})` over all
  characters mod `q ⩾ 3`, real and simple, of a real non-principal character, packaged as an
  `Option (ExceptionalData c₁ q)`), Landau's Theorem 12.5 and Page's Corollary 12.7, with an
  absolute constant that is not an explicit numeral. Stage Z of the blueprint; the exceptional
  zero is not excluded, and the obligation remains open.
- `perronPsiChi_LFunction`, `exData_spec`, `psiAP_orthogonality`, `logDeriv_rect_bound`,
  `shift_rectBoundary`, `psiChi_estimate`, `psiChi_estimate_sqrt`, `exChar_inv`,
  `theorem12_4`, `log_pow_le_exp_sqrt_log`, `theorem12_4_logPower`
  (`Analytic/PerronShift.lean`, Brief 88): Perron's formula for `ψ(x, χ)` with `LFunction`,
  the exceptional data for every modulus, orthogonality for `ψ(x; q, a)`, (B4′) on the
  rectangle, the contour shift (E3) and Koukoulopoulos' Theorem 12.4 (E4):
  `|ψ(x; q, a) − x/φ(q) + ε(a)x^{β₁}/(β₁φ(q))| ⩽ K x e^{−(c₁/18)√log x}` for
  `1 ⩽ q ⩽ e^{√log x}`, `(a, q) = 1`, `log x ⩾ 5`, with `ε(a) = χ₁(a)` or `0` (the exceptional
  term in the form §45.0 establishes; source note S7). Stage E of the blueprint; the
  exceptional zero is kept, Siegel's theorem is not used, and the obligation remains open.
- `goldF_nonneg`, `LSeries_goldF`, `LFunction_one_norm_le_log`, `deriv_LFunction_norm_le_log`,
  `LFunction_one_norm_le_of_zero`, `LFunction_one_norm_le_of_zero_crude`, `goldFL_norm_le`,
  `LFunction_real_im_eq_zero`, `rieszMellin`, `goldfeld_inequality`, `siegel_theorem12_9`,
  `siegel_theorem12_10`, `siegel_exData`, `siegelWalfisz_psi` (`Analytic/Siegel.lean`,
  Brief 89): Goldfeld's coefficients and their Dirichlet series, the bounds for `L(1, ψ)` and
  `L′`, the Riesz–Mellin identity for `(1 − u)₊⁵`, Goldfeld's inequality, and **Siegel's
  theorem** (Koukoulopoulos' Theorems 12.9 and 12.10: for every `ε > 0` there is `c(ε) > 0`
  with `L(β, χ) ≠ 0` for real `β > 1 − c(ε)q^{−ε}`, every real non-principal `χ` mod `q`; and
  `e.β ⩽ 1 − c(ε)q^{−ε}` for the exceptional data), with an **ineffective** constant; then the
  Siegel–Walfisz theorem for `ψ`, `|ψ(x; q, a) − x/φ(q)| ⩽ K x e^{−c√log x}` for
  `q ⩽ (log x)^A`, `(a, q) = 1`, `x` above an explicit threshold, `c` ineffective. Stage S and
  A1 of the blueprint; unconditional. The `π(x; q, a)` form, `siegelWalfisz_obligation`,
  is proved in Brief 90 (next item).
- `siegelWalfisz_theta`, `primeCountAP_eq_inv_abel`, `primeCountAP_sub_li_le`,
  `siegelWalfisz_proved`, `exists_prime_almostPrime_two_mul_add_one`,
  `infinite_prime_almostPrime_two_mul_add_one` (`Analytic/SiegelWalfiszPi.lean`, Brief 90):
  from `ψ` to `θ` (prime powers removed, `ψ − θ ⩽ 2√x log x`), from `θ` to `π` (the inverted
  Abel identity, by induction), the main term against `li` to `O(1)` (`0 ⩽ M(N) − li(N) ⩽
  2/log 2`), and the error transform, uniform in `q`; hence **`siegelWalfisz_proved`**, the
  registered `siegelWalfisz_obligation` (Stage A of the blueprint), with ineffective constants.
  Composed with Brief 82's `exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`, it gives
  **`exists_prime_almostPrime_two_mul_add_one`**: for every `P₀` there is a prime `p > P₀` with
  `2p + 1` having at most two prime factors counted with multiplicity, with no premises. This is
  a Chen-type theorem for the linear form `2p + 1`, a formalisation of known mathematics: a known
  theorem, the case (a, b, c) = (2, 1, 1) of Friedlander–Iwaniec's linear-form Chen theorem
  [*Opera de Cribro*, Theorem 25.11], as reproduced by Garcia–Luca–Shi–Udell (2020, Theorem 6),
  provided its "at most two prime factors" counts with multiplicity (the primary source has not
  been opened; see `docs/fidelity_audit.md` §3.1.1). Brief 93 adds the count
  (`SophieGermain/LowerBound/ChenCount.lean`): **`chenCount_lower`**, with no premises, says that
  for all large `X` at least `K·X/(log X)²` primes `p ∈ (X, 2X]` have `Ω(2p + 1) ⩽ 2` with every
  prime factor of `2p + 1` at least `X^{1/10}`, where `K = vConst·2e^γ/1600 ≈ 3.6 × 10⁻⁸`
  (explicit `K`, tiny; ineffective `X₀`, through Siegel–Walfisz); `chenCountUpTo_lower` gives
  `vConst·2e^γ/6400 · X/(log X)²` primes `p ⩽ X`. The size condition is `X^{1/10}` rather than
  the source's `t^{3/11}`. Brief 94 (`SophieGermain/LowerBound/ChenCountExponent.lean`) proves
  **`chenCountExp_lower`**, with no premises: the same count with every prime factor at least
  `X^{51/500}`, with the explicit constant `vConst·2e^γ/3200` and ineffective `X₀`. It is obtained
  by subtracting the `p` with a prime factor of `2p + 1` in `[X^{1/10}, X^{51/500})` from the
  proved margin. Notes §49 show why this weighting cannot reach `3/11`. At `x^{3/11}` the
  lower sieve vanishes. The margin is negative for every admissible `β` from `α = 4/25` on, by
  interval computation, not Lean. Brief 95 (`ChenCountExponent2.lean`) proves
  **`chenCountExp2_lower`**, with no premises, at `X^{103/1000}`. That is the limit of the
  subtraction route against the proved margin, and its constant `vConst·2e^γ/80000` is 25
  times smaller. Notes §50 record that `3/11` is attributed to Iwaniec's 1996 Rutgers notes,
  with no derivation in any opened source. They map what a `3/11` weighting would need.
  Brief 96 (notes §51, records only) tests mechanisms by interval computation. `3/11` is
  reached with this weight only if the lower and `S₂` sieves have level about `x^{0.571}`,
  where the project has `x^{1/2}`. The one such theorem located needs a fixed integer
  residue class, which `2p + 1` does not give. `X^{1/8}` is reachable at level 1/2 with a
  new margin proof. Nothing new is proved in Lean.
  Brief 97 proves that margin. It defines Chen's margin for general exponents
  (`chenMarginGen`), which reduces to Brief 73's `chenMargin` at `α = 1/10`, and proves
  `1/200 ⩽ chenMarginGen (1/8) (3/10) (1/1000)` (`chenMargin8_ge`, no premises). This is a
  constant comparison, not a count. A count at `X^{1/8}` still needs the pipeline re-run
  (notes §52.3).
  Brief 98 proves the sieve side of that re-run for general exponents: the lower bound
  for `S₁` (`chenMainGen_lower`), the upper bound for `S₂` (`chenSmallGen_upper`) and
  their combination (`chenMainSmallGen_combined`). Each is conditional on the linear sieve
  and Siegel–Walfisz, and has a `_proved` form with no premises. At `(1/10, 997/3000)` they
  give back the frozen statements; at `(1/8, 3/10)` they are instantiated. The switched
  sums and the assembly remain, so this is not a count. Evidence in notes §53.5 shows that
  the frozen switched-density grid fails at `1/8` and that a finer grid works.
  Brief 99 proves the switched side for general exponents: the switched distribution
  from Siegel–Walfisz (`switchedDistributionGen_of_siegelWalfisz`), a per-column density
  grid theorem (`switchedWGen_le_gridCol`) and the switched upper sieve
  (`switched_upper_normalisedGen`). At `(1/8, 3/10)` the grids at resolution `1/400` are
  certified in Lean (`D₀⁸ = 578443/1000000`, `D₁⁸ = 27763/1000000`), the margin with them
  keeps the `1/200` budget (`chenMarginD8_ge`, no premises), and the switched sums are
  bounded (`switchedSum8_upper`, with a `_proved` form). The assembly (Brief 100) remains,
  so this is not a count (notes §54).
  Brief 100 assembles the chain at `(1/8, 3/10)`. `chenCount8_lower`, with no premises,
  gives for all large `X` at least `vConst·2e^γ/1600 · X/(log X)²` primes `p ∈ (X, 2X]`
  with `Ω(2p + 1) ⩽ 2` and every prime factor of `2p + 1` at least `X^{1/8}`. The counted
  set is written out in the statement (`chenCount8_lower_omega` also unfolds
  `IsAlmostPrime`). The constant is the same as `chenCount_lower`'s, and the threshold is
  ineffective. The conditional form `chenCount8_lower_of` lists the linear sieve and
  Siegel–Walfisz. The exceptional set is bounded on its own (`card_dyadicExc8_le`,
  `exc8_small`, unconditional). The chain `chenCount8 ⩽ chenCountExp2 ⩽ chenCountExp ⩽
  chenCountRough ⩽ chenCount` gives the earlier counts with this constant (notes §55).
  `X^{1/8}` is the textbook sifting level; the literature's `t^{3/11}` is not reached.
  Brief 101, records only, maps the exponent frontier of this weight (rigorous by interval
  computation, not in Lean; notes §56). With the same constant, the current Lean lemmas
  support sifting levels up to `x^{3/23}` at the existing grid resolution, and up to
  `x^{13/96}` with one new cover lemma. Any positive constant stops below `x^{0.149}`. Among
  the weights of Chen's shape that the Lean combinatorial core supports, none passes
  `x^{0.158}`. No exponent above `1/8` is claimed.
  Brief 102 proves the assembly for general exponents with the margin budget `c` as a
  parameter (`chenCountGen_lower_of`, constant `(c/(1/100))·K`) and takes the last two steps
  at level `½`. `chenCount1396_lower`, with no premises, gives for all large `X` at least
  `K·X/(log X)²` primes `p ∈ (X, 2X]` with `Ω(2p + 1) ⩽ 2` and every prime factor of
  `2p + 1` at least `X^{13/96}`, with Theorem 41's `K`. `chenCount8b_lower` (no premises)
  gives the `X^{1/8}` count with `(3/2)·K`, from `β = 147/500`. Both statements write the
  size condition out; the margins and density grids are proved in Lean from rational tables,
  and the thresholds are ineffective. The chain `chenCount1396 ⩽ chenCount8 ⩽ … ⩽ chenCount`
  and the Brief 90 endpoint are re-derived (notes §57). The level-`½` work on this weighting
  ends here (ceiling below `x^{0.158}`, notes §56); no exponent above `13/96` is claimed,
  and the literature's `t^{3/11}` is not reached.
  Brief 116 (new files only, finer grids, cover threshold `1 + 10⁻⁵`, nothing frozen edited) adds two
  further unconditional counts. `chenCount1394_lower` has factor size `X^{13/94}` at **Theorem 41's
  constant `K`**. `chenCount748_lower` has factor size `X^{7/48}` at the **smaller constant
  `(21/100)·K`**, a trade of constant for exponent, not a count at constant `K`. Thresholds are
  ineffective, `chenCount1396_lower` stays proved, the `3/11` result stays conditional on the open
  `H₂`, and the unconditional exponent at constant `K` is `13/94` (notes §71).
  Brief 103, records only, adds no theorem. No opened distribution theorem above level `½`
  covers the class `−2̄ (mod q)` that `q ∣ 2p + 1` imposes, and every opened proof above `½`
  uses Deshouillers–Iwaniec, which is beyond mathlib (notes §58).
  Brief 105 formalises, unconditionally, the combinatorial part of Iwaniec's 1980 sieve: the
  grid and the boxed Rosser weights with their sandwich and sieve inequalities
  (`IwaniecWeights.lean`), Lemma 1, the count of signatures (`< exp(8ε⁻³)`), and the remainder
  of `{2p + 1}` for the boxed weights as a sum of bilinear forms with `IwaniecCoeff`
  coefficients (`boxedRemainder_eq_sum_bilinear`, upper and lower, `IwaniecSplit.lean`). No
  remainder is bounded and no count is claimed; `wellFactorableLevel_obligation` stays open and
  is assumed by no theorem (notes §60).
  Brief 107 compares, unconditionally, the main terms of the boxed weights with Rosser's:
  `boxUpperMain_le` (`Σ λ⁺_box ∏δ ⩽ V(z)(F(s) + E)`), `boxLowerMain_ge` (`⩾ V(z)(f(s) − E)`) and
  `boxMainError_small`, with the explicit error `E = 8ε + 1440cε² + ε₁(29600 + 16ε⁻⁶ + 118400ε⁻⁴)`
  (`IwaniecMain.lean`), and combines them with Brief 105 into `iwaniecSieve_upper` and
  `iwaniecSieve_lower` for `{2p + 1}` (`IwaniecSieve.lean`). The dimension hypothesis on `δ` is a
  premise of each statement; no remainder is bounded and no count is claimed; `wellFactorableLevel_obligation`
  stays open (notes §62).
  Brief 108 applies the boxed lower sieve to `{2p + 1}` with the primes below `w` removed and
  bounds the remainder by `H`: `chenMainGenWF_lower` and `chenMain311WF_lower` (conditional, with
  `wellFactorableLevel_obligation` as an explicit premise; `H` is open), over the unconditional
  `presift_sieve_lower`, `presift_remainder_eq`, `hdim_large_inst`, `eventually_lengths`,
  `presift_remainder_le`, `eventually_rem_small` and `wf_pointwise` (`IwaniecInstance.lean`,
  `ChenMainTermsWF.lean`). A lower bound for a sifted sum, not a count (notes §63).
  Brief 109 removes the mechanical limits of the Chen assembly: the switched sieve for every `α`
  (`V1_ratio_tendsto_all`), the diagonal `β = α` (`S₂ = T₀ = 0`, empty exceptional set), the
  margin and the count with the `S₁` lower bound an input at a level parameter
  (`chenCountGenL_lower_of`, `chenCountDiagL_lower_of`), consistent with Briefs 100 and 102 by
  theorem, and `chenCount311_lower_of_margin`, which takes the open
  `wellFactorableLevel_obligation (29/50)` and an unverified margin premise; no count at
  `X^{3/11}` is claimed (notes §64).
  Brief 110 discharges the two numerical premises of that theorem (the `j = 1` density grid at
  `(3/11, 3/11)` with `D₁ = 8484/100000`, `switchedMass311_le_proved`, and the margin
  `chenMargin311_ge`, no premises) and states the count: `chenCount311_lower_of` and
  `chenCount311_lower_of_omega`, **conditional on `wellFactorableLevel_obligation (29/50)`
  (`H`, open: not proved here, and no proof is known to us for the class `−2̄ mod q`)**, at least
  `vConst·(2e^γ)/1600·X/(log X)²` primes `p ∈ (X, 2X]` with `Ω(2p + 1) ⩽ 2` and every prime
  factor of `2p + 1` at least `X^{3/11}`. Not unconditional; the unconditional exponent is
  `13/96` at Brief 110 (`13/94` from Brief 116) (notes §65). The premise `H` was refuted as encoded in
  Brief 112 (below), so this theorem is vacuous as stated.
  Brief 111 is records only (no Lean declaration added or changed): it freezes Job 1 and opens the
  research programme on `H`. It finds that `wellFactorableLevel_obligation` is refutable as
  encoded (`ε` is unrestricted; `docs/corrections.md`), so the theorems conditional on it are
  vacuously true as stated until a corrected hypothesis is adopted; that the opened single-split
  fixed-class theorems reach total levels `29/56` and `11/21`, below the `0.5795` that `H` asks
  for; and that the class `−2̄` is not settled (notes §66). `H` is open and nothing here
  discharges any of it.
  Brief 112 repairs it by addition: `wellFactorableLevel_obligation_false` records the defect; the corrected
  `wellFactorableLevelBounded_obligation` (the old body with `ε < θ`) is open at `29/50` and true at every
  level `θ ≤ 1/2` (`wellFactorableLevelBounded_of_le_half`, a satisfiability witness, not a result at
  `29/50`); the `3/11` count is re-derived as `chenCount311_lower_of_bounded` (and `_omega`),
  **conditional on `wellFactorableLevelBounded_obligation (29/50)`**; the old declarations stay as
  records of the defect. `docs/hypothesis_audit.md` audits every open hypothesis (notes §67).
  Brief 113 restates it for well-factorable weights: `wellFactorableWeights_obligation` (`H₂`) is implied by
  `wellFactorableLevelBounded_obligation` (`wellFactorableWeights_of_bounded`), so it is no stronger; it holds at
  every level `θ ≤ 1/2` (`wellFactorableWeights_of_le_half`, a satisfiability witness); the `3/11` count is
  re-derived as `chenCount311_lower_of_wf` (and `_omega`), **conditional on
  `wellFactorableWeights_obligation (29/50)`, which is open and not covered by a published theorem** (the
  fixed-class theorem BFI I Theorem 10 reaches `4/7 < 29/50`; notes §68).
  Brief 114 is records only (computation, no Lean; notes §69): in the model of §59.1, the exact switched
  density gives a positive margin at `(3/11, 4/7)` (`⩾ 0.000229`, rigorous by interval computation) and a
  grid of resolution `1/6400` with cover threshold `1 + 10⁻⁵` gives `⩾ 0.0000934`; the formal grid of
  Brief 110 does not, the full budget needs level `⩾ 0.5746` even with the exact density, and no change of
  weighting helps. `H₂` stays open at `29/50` and at `4/7`; the conditional status is unchanged.
  Brief 115 is records only (computation, no Lean; notes §70): within the model of §59.1, the exact-density
  frontier for the unconditional exponent at level `1/2` is `0.1416` at the full constant and `0.1513` at a positive
  one (floating-point search, rigorous 4-decimal points below), and formal grids reach, for example, `1/7` at
  `0.2575` times Theorem 41's constant with Theorem 41's grid size; Theorem 41 (`13/96` at that brief; `13/94` from Brief 116) is unchanged and no gain
  is claimed.
  The infinitude endpoint
  (Brief 90) is kept and is re-derived from the count. It
  rests on Siegel's theorem, so its implicit constants are ineffective; it is an existence
  statement that gives no explicit `p`; and it does not prove that infinitely many Sophie Germain
  primes exist (the conjecture remains open; the parity barrier is untouched).
- `gaussSumNormPrimitive_proved` (`SophieGermain/LowerBound/GaussSumNorm.lean`,
  Brief 83): `‖τ(χ)‖ = √q` for primitive `χ`, the registered
  `gaussSumNormPrimitive_obligation`, from mathlib's
  `DirichletCharacter.norm_gaussSum_stdAddChar`.
- `typeIICharacterSum_holds_QsqrtM` (`SophieGermain/LowerBound/TypeII.lean`)
  and `typeIICharacterSumCorrected_holds` (`TypeIIBridge.lean`, same folder):
  Theorem 26.6 (book p. 283) with constant 150.
- `vaughan_identity`, `corollary26_7_holds`, `corollary26_7_holds_windowed`
  (`SophieGermain/LowerBound/Vaughan.lean`): Vaughan's identity and Corollary
  26.7 (book p. 285) with constant 1800.
- `theorem26_2_holds`, `corollary26_3_holds` (`SophieGermain/LowerBound/TypeI.lean`):
  Theorem 26.2 and Corollary 26.3 (book pp. 280–281), the type-I bounds.
- `sum_maxDiscrepancy_mangoldtSeq_le` (`SophieGermain/LowerBound/BVAssembly.lean`):
  the explicit Bombieri–Vinogradov reduction. It is proved outright, but the
  small-conductor input enters it as an ordinary hypothesis bounding the
  small-conductor sums by a number `κ`, so by itself it says nothing about
  primes.

**Mean values of multiplicative functions (Briefs 69–70).** Elementary; the
hypothesis of each is that a prime sum is small, so neither says anything
about primes by itself.

- `exercise14_8_linear` (`SophieGermain/LowerBound/MeanValueElementary.lean`):
  Koukoulopoulos' Exercise 14.8 (book p. 155) with the constant linear in `M`.
  If `f` is multiplicative, `|f| ⩽ τ_k` and
  `|Σ_{p⩽x} f(p) log p| ⩽ Mx/(log x)^A`, then
  `|Σ_{n⩽x} f(n)| ⩽ (c₁M + c₂)x/(log x)^{A−k+1}` for every natural `x ⩾ 2`.
  Here `k ∈ {1, 2}`, `A ⩾ k`, and `c₁`, `c₂` depend only on `k` and `A`.
  `exercise14_8_linear_of_le` is the same for every `k ⩾ 1`.
- `theorem13_2_kappa_zero` (same file): the case `κ = 0` of
  `theorem13_2_obligation`, proved. Its case `κ = −1` is proved only from
  Siegel–Walfisz (Brief 70, §2), so the obligation is reduced, not proved.

**Chen's constant comparison (Brief 73).** Unconditional, a numerical result.

- `chenMargin_ge` (`SophieGermain/LowerBound/ChenMargin.lean`):
  `M(1/1000) ⩾ 1/100`, where `M(ε)` is the combination of linear-sieve function
  values of [MS2017] Appendix A, normalised by `2e^γ`. By itself it does **not**
  prove Chen's weighted sum positive. (At Brief 73 the linear sieve and the
  switched sums were still needed; the switched distribution followed from
  Siegel–Walfisz in Brief 76 and the linear sieve was proved in Brief 82.) With it: `chenDelta1_eq`, `chenDelta2_eq` (the densities as
  single integrals) and the four identities checking the closed forms against
  the sieve-function system.

**Mertens over power ranges, the Riemann sum, and the linear-sieve witness
(Brief 74).** Unconditional.

- `sum_prime_reciprocal_Ioc_ge`, `sum_primesRange_inv_pred_bounds`,
  `V1_ratio_tendsto` (`SophieGermain/LowerBound/MertensPowerRange.lean`): the
  lower half of Mertens' second theorem on an interval, the sums
  `Σ_{x^a⩽q<x^b} 1/(q − 1) → log(b/a)`, and `V₁(x^b)/V₁(x^a) → a/b`.
- `riemann_upper`, `two_chenMargin_eq` (`SophieGermain/LowerBound/ChenSmallTerm.lean`):
  the Riemann sum for the `S₂` integral, and the split of `2M(1/1000)` into
  its main/small part and its switched part.
- `linearSieveHyp_nonvacuous` (`SophieGermain/LowerBound/LinearSieve.lean`):
  one family satisfies every hypothesis of `linearSieve_obligation`; this
  proves no case of the obligation.

**Rosser's weights and the sandwich property (Brief 77).** Unconditional.

- `rosserLower_sandwich`, `rosserUpper_sandwich`, `abs_rosserLam_le`,
  `rosserUpper_support`, `rosserLower_support`
  (`SophieGermain/LowerBound/RosserWeights.lean`): Rosser's weights `λ±` at
  `β = 2` (Kumchev–Tolev (4.17)–(4.18)) satisfy
  `Σ_{d ∣ n} λ⁻(d) ⩽ 1_{(n, P) = 1} ⩽ Σ_{d ∣ n} λ⁺(d)` for every `n`, have
  `|λ±| ⩽ 1`, and are supported on `d < D`.
- `siftedSum_le_rosser`, `siftedSum_ge_rosser` (same file): the reduction
  `X·G⁻ − R ⩽ S(a, P) ⩽ X·G⁺ + R`, with `R` the remainder sum over `d < D`.
- These are the first stage of the proof of `linearSieve_obligation`, which
  is proved in Brief 82 (below).

**The functions `f_n` and their decay (Brief 78).** Unconditional.

- `hfn_sub_one_le`, `Hfn_le`, `Hfn_three_le`
  (`SophieGermain/LowerBound/LinearSieveFn.lean`): for `h` of [BJS] (7) and
  `H(s) = ∫_s^∞ h(t − 1) dt`, `h(s − 1) ⩽ (4e/3)h(s)` and
  `H(s) ⩽ 0.9607·s·h(s)` for `s ⩾ 2`, and `H(3) ⩽ 0.9214·s·h(s)` on `[1, 3]`.
  These are proved by exact rational enclosures, including a bound for
  `E₁(3) = ∫_3^∞ e^{−u}/u du`.
- `fn_eq_zero`, `fn_recursion`, `fn_le_of_odd`, `fn_le_of_even`,
  `fn_summable_and_tsum_le` (same file): the functions `f_n` of [BJS]
  (15)–(17) vanish on `[n + 2, ∞)`, satisfy the recursion with `∫^∞`, and decay
  like `f_n ⩽ 2e²·0.9607^{n−1}·h`, so `Σ f_n` converges.
- These are the second stage of the proof of `linearSieve_obligation`, which
  is proved in Brief 82 (below).

**The functions `𝔽` and `𝕗` (Brief 79).** Unconditional.

- `summable_fn_odd`, `summable_fn_even`, `FF_continuousOn`, `ff_continuousOn`,
  `abs_FF_sub_one_le`, `abs_ff_sub_one_le`
  (`SophieGermain/LowerBound/LinearSieveFF.lean`): `𝔽 = 1 + Σ_{n odd} f_n` and
  `𝕗 = 1 − Σ_{n even} f_n` converge, are continuous on `[1, ∞)` and `[2, ∞)`, and
  satisfy `|𝔽 − 1|, |𝕗 − 1| ⩽ 2e²h/(1 − κ)`.
- `mul_FF_eq_Aconst`, `mul_FF_eq_integral`, `mul_ff_eq_integral` (same file): the
  integral system, `s𝔽(s) = A` on `[1, 3]`, `s𝔽(s) = A + ∫_3^s 𝕗(t − 1)` for
  `s ⩾ 3` and `s𝕗(s) = 2𝕗(2) + ∫_2^s 𝔽(t − 1)` for `s ⩾ 2`, with `A = 3𝔽(3)`.
- `tendsto_sq_mul_FF_sub_one`, `tendsto_sq_mul_ff_sub_one`: `s²(𝔽 − 1)` and
  `s²(𝕗 − 1)` tend to `0`.
- `ff_two_eq_zero`, `mul_ff_eq_integral_of_two`, `ff_continuousOn_Ioi`:
  `𝕗(2) = 0`, so `s𝕗(s) = ∫_2^s 𝔽(t − 1)` and `𝕗` is continuous on `(0, ∞)`.
- These are the third stage of the proof of `linearSieve_obligation`, which
  is proved in Brief 82 (below).

**The constant `A = 2e^γ` and the closed forms (Brief 80).** Unconditional.

- `qfun_one_eq` (`SophieGermain/LowerBound/LinearSieveConst.lean`): for
  `Ein(x) = ∫_0^x (1 − e^{−t})/t`, `φ = e^{−Ein}` and `q(s) = ∫_0^∞ e^{−sx}φ(x) dx`,
  `q(1) = e^{−γ}`, through mathlib's `γ = −∫_0^∞ log t·e^{−t} dt`. The convergence
  and boundary passages are separate theorems (§37.2).
- `Aconst_eq_two_exp_eulerMascheroni` (same file): `A = 3𝔽(3) = 2e^γ`, by the
  adjoint `⟨P, q⟩` of `P = 𝔽 + 𝕗`, constant on `[2, ∞)`, equal to `A q(1)` at `2`
  and to `2` at infinity.
- `FF_eq_sieveF0`, `ff_eq_sieveSmallF0` (same file): `𝔽 = 2e^γ·F₀` on `[1, 5]` and
  `𝕗 = 2e^γ·f₀` on `[2, 6]`, closed intervals, for Brief 73's closed forms. This
  closes, for these ranges, the identification gap recorded in Brief 74 (the
  uniqueness of `F` and `f` was not formalised): the registered closed forms are now
  proved equal to the series sieve functions there. It is not an obligation status
  change.
- These are the fourth stage of the proof of `linearSieve_obligation`, which
  is proved in Brief 82 (below).

**The main terms `G±` (Brief 81).** Unconditional: sieve inequalities for any finite
set `P` of primes and any density `0 ⩽ δ < 1` satisfying an explicit `(1 + ε)`
dimension condition, which appears as a hypothesis, as in a textbook lemma.

- `rosserG_upper_eq`, `rosserG_lower_eq`
  (`SophieGermain/LowerBound/LinearSieveMain.lean`): `G⁺ = V(z) + Σ_{n odd} T_n` and
  `G⁻ = V(z) − Σ_{n even} T_n`, finite sums; `Tn_succ`, `Tn_one_eq`: the recursion and
  `T₁ = V(D^{1/3}) − V(z)` for `s ⩽ 3`.
- `partial_summation` (same file): Nathanson's Lemma 9.8, with the hypothesis
  `Φ(w) ⩾ 0` that [B20] omits.
- `Tn_le` (same file): `T_n ⩽ V(z)(f_n(s) + ε·τ_n·e²h(s))` for both parities, for
  `0 ⩽ ε ⩽ 1/150`, with `Σ τ_n ⩽ 29600` (`sum_tauSeq_le`).
- `rosserG_upper_le`, `rosserG_lower_ge` (same file): `G⁺ ⩽ V(z)(𝔽(s) + 29600ε)` for
  `s ⩾ 1` and `G⁻ ⩾ V(z)(𝕗(s) − 29600ε)` for `s ⩾ 2`.
- These are the fifth stage of the proof of `linearSieve_obligation`, which
  is proved in Brief 82 (below).

**The linear sieve, proved (Brief 82).** Unconditional.

- `linearSieve_proved : linearSieve_obligation` (`SophieGermain/LowerBound/LinearSieveProof.lean`),
  with no premises: the linear sieve (GSM 203 p. 202, Iwaniec's beta sieve at `κ = 1`),
  exactly as registered in Brief 74, in its family form.
- It assembles Brief 77's reduction, Brief 81's main terms (`C = 29600`) and Brief 80's
  identification, after removing the primes below `w = exp(1 + 6C/ε)` so that Axiom 2
  gives the `(1 + ε)` dimension condition (`hdim_of_axiom2`), with the level
  `D' = y^u/4^{⌊w⌋₊}`, `z = 2y`, and the four cases `1 < u ⩽ 5`, `u = 1`, `2 < u ⩽ 6`,
  `u = 2` (§39).
- The result is known; this is a formalisation of it, not a new theorem.

**The margin with explicit densities, the dyadic decomposition and the
exceptions (Brief 75).** Unconditional.

- `chenMarginD_ge` (`SophieGermain/LowerBound/ChenDyadic.lean`): Chen's
  comparison with the explicit switched densities `D₀ = 23/40`, `D₁ = 7/5000`
  in place of `δ₁`, `δ₂`, at least `1/100`.
- `dyadicWeighted_ge`, `card_dyadicExc_le` (same file): the dyadic weighted
  sum is at least `2S₁ − S₂ − T₁ − 2T₂`, and the squarefull exceptions number at
  most `(4x + 1)/(x^{1/10} − 1)`. Finite combinatorics.

**The fundamental lemma and Mertens (Brief 72).** Unconditional.

- `fundamental_lemma_lower` (`SophieGermain/LowerBound/FundamentalLemma.lean`):
  the lower-bound fundamental lemma, GSM 203 Theorem 19.1 at `κ = 1`, `J = 0`,
  with constant `1/5`. It applies to any finite family satisfying its
  hypotheses, so by itself it says nothing about primes.
- `prod_inv_one_sub_le`, `prod_one_sub_ge`
  (`SophieGermain/LowerBound/MertensTwoSided.lean`): the dimension condition
  and a lower bound for `V` for the density `1/(p − 1)`, explicit constants.
- `nonConcentration_obligation_holds`
  (`SophieGermain/LowerBound/NonConcentration.lean`): the registered
  `nonConcentration_obligation`, proved outright because its instance is
  degenerate; not a Chen-type advance.

## 2. Conditional results

The named hypotheses each theorem assumes, exactly as the baseline lists them.

Several rows are endpoints of earlier routes that later briefs superseded; they
keep their recorded premises. Which endpoint is current, and by what each
superseded one was replaced, is generated from the baseline in
`docs/ENDPOINTS.md`.

Since Brief 90 `siegelWalfisz_obligation` is proved (`siegelWalfisz_proved`). The rows below
keep the premises they were proved with; a row that assumes only `siegelWalfisz_obligation`
therefore holds outright once composed with `siegelWalfisz_proved`, but only the composition
named in §1 (`exists_prime_almostPrime_two_mul_add_one`) is a declared, audited theorem.

| theorem | file (under `SophieGermain/`) | assumes |
|---|---|---|
| `exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz` (Brief 82; superseded by `exists_prime_almostPrime_two_mul_add_one`, Brief 90, no premises) | `LowerBound/LinearSieveProof.lean` | `siegelWalfisz_obligation` |
| `bombieriVinogradov_of_siegelWalfisz` | `LowerBound/MoebiusPNT.lean` | `siegelWalfisz_obligation` |
| `corollary13_4_of_siegelWalfisz` | `LowerBound/MoebiusPNT.lean` | `siegelWalfisz_obligation` |
| `theorem13_2_obligation_of_siegelWalfisz` | `LowerBound/MoebiusPNT.lean` | `siegelWalfisz_obligation` |
| `pntLogPowerError_of_siegelWalfisz` | `LowerBound/MoebiusPNT.lean` | `siegelWalfisz_obligation` |
| `moebius_sum_le_of_pnt` | `LowerBound/MoebiusPNT.lean` | `pntLogPowerError` |
| `theorem13_2_case_neg_one_of_pnt` | `LowerBound/MoebiusPNT.lean` | `pntLogPowerError` |
| `bombieriVinogradov_of_theorem13_2_and_siegelWalfisz` | `LowerBound/MoebiusProgressions.lean` | `theorem13_2_obligation`, `siegelWalfisz_obligation` |
| `corollary13_4_of_theorem13_2` | `LowerBound/MoebiusProgressions.lean` | `theorem13_2_obligation`, `siegelWalfisz_obligation` |
| `corollary13_4_of_theorem13_2_and_primeInput` | `LowerBound/MoebiusProgressions.lean` | `primeInputForThm13_2`, `theorem13_2_obligation` |
| `primeInputForThm13_2_of_siegelWalfisz` | `LowerBound/MoebiusProgressions.lean` | `siegelWalfisz_obligation` |
| `bombieriVinogradov_of_corollary13_4` | `LowerBound/SmallConductor.lean` | `corollary13_4_obligation` |
| `smallConductorInput_of_corollary13_4` | `LowerBound/SmallConductor.lean` | `corollary13_4_obligation` |
| `bombieriVinogradov_of_smallConductorInput` | `LowerBound/BVAssembly.lean` | `smallConductorInput_obligation` |
| `eventually_NT_of_sgDyadic` | `ConditionalDensity.lean` | `SGDyadic` |
| `exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz_and_gap` | `LowerBound/ChenDistribution.lean` | `siegelWalfisz_obligation`, `almostPrimeDistribution_obligation`, `nonConcentration_obligation`, `chenL3MissingSpan` |
| `chenDistributionInputs_of_siegelWalfisz` | `LowerBound/ChenDistribution.lean` | `siegelWalfisz_obligation`, `almostPrimeDistribution_obligation`, `nonConcentration_obligation` |
| `wellFactorableBV_of_siegelWalfisz`, `typeI_of_siegelWalfisz`, `typeII_of_siegelWalfisz` | `LowerBound/ChenDistribution.lean` | `siegelWalfisz_obligation` |
| `chenMain_lower` | `LowerBound/ChenMainTerms.lean` | `linearSieve_obligation`, `siegelWalfisz_obligation` |
| `chenSmall_upper`, `chenMainSmall_combined` | `LowerBound/ChenSmallTerm.lean` | `linearSieve_obligation`, `siegelWalfisz_obligation` |
| `exists_prime_almostPrime_two_mul_add_one_of_linearSieve`, `dyadic_positive` | `LowerBound/ChenDyadic.lean` | `linearSieve_obligation`, `siegelWalfisz_obligation`, `switchedDistribution_obligation` |
| `switched_upper`, `switched_upper_normalised` | `LowerBound/SwitchedSieve.lean` | `linearSieve_obligation`, `siegelWalfisz_obligation`, `switchedDistribution_obligation` |
| `exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz` | `LowerBound/SwitchedBV.lean` | `linearSieve_obligation`, `siegelWalfisz_obligation` |
| `switchedDistribution_of_siegelWalfisz`, `primeCharSum_small_of_siegelWalfisz` | `LowerBound/SwitchedBV.lean` | `siegelWalfisz_obligation` |
| `switchedMass_le`, `switchedW_ge` | `LowerBound/SwitchedMass.lean` | `siegelWalfisz_obligation` |
| `chenType_positiveCount_of_siegelWalfisz` | `LowerBound/ChenPositiveCount.lean` | `siegelWalfisz_obligation` |
| `exists_prime_omega_two_mul_add_one_le_seven_of_siegelWalfisz` | `LowerBound/ChenPositiveCount.lean` | `siegelWalfisz_obligation` |
| `exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz_and_switched` | `LowerBound/NonConcentration.lean` | `siegelWalfisz_obligation`, `almostPrimeDistribution_obligation`, `chenL3MissingSpan` |
| `chenRemainder_sum_le_of_siegelWalfisz`, `divisorWeighted_remainder_le_of_siegelWalfisz` | `LowerBound/ChenDistribution.lean` | `siegelWalfisz_obligation` |
| `exists_prime_almostPrime_two_mul_add_one_of_chenInput` | `LowerBound/ConditionalChen.lean` | `ChenWeightedSieveInput` |
| `exists_prime_almostPrime_two_mul_add_one_of_L4_and_gap` | `LowerBound/ChenMap.lean` | `chenL3MissingSpan`, and the bundle `ChenDistributionInputs` (the four obligations `wellFactorableBV`, `almostPrimeDistribution`, `nonConcentration`, `typeII`) |
| `chenWeightedSieveInput_of_sieveOutput` | `LowerBound/ChenSieveOutputChain.lean` | the bundle `ChenSieveOutputInput` (the four sieve-output estimates with parameters) |
| `largeSieve_obligation_implies_uniform` | `LowerBound/LargeSieveBridge.lean` | `largeSieve_obligation` |
| `typeIICharacterSum_obligation_implies_corrected` | `LowerBound/TypeIIBridge.lean` | `typeIICharacterSum_obligation` |

The Bombieri–Vinogradov theorem for `Λ`, in the `Δ_Λ` form (26.5) of the book
with the maximum over all `y ≤ x`, has four machine-checked forms. The first
assumes `smallConductorInput_obligation` (Koukoulopoulos' Theorem 26.4). The
second assumes `corollary13_4_obligation` (his Corollary 13.4). The third
assumes `theorem13_2_obligation` (his Theorem 13.2 at `k = 1`,
`κ ∈ {0, −1}`) and `siegelWalfisz_obligation` (his Theorem 12.1). The fourth,
the current one (`bombieriVinogradov_of_siegelWalfisz`, Brief 70), assumes
`siegelWalfisz_obligation` alone, which is not proved here and is
ineffective. In the fourth, the audit finds `theorem13_2_obligation`,
`corollary13_4_obligation`, `smallConductorInput_obligation`,
`primeInputForThm13_2` and `pntLogPowerError` in the proof only as statements
that are proved. Theorem 13.2's case `κ = 0` is elementary (Brief 69); its
case `κ = −1` is proved from the Prime Number Theorem with log-power error,
itself the case `q = 1` of Siegel–Walfisz, by an elementary induction for
`Σ μ(n)` (Brief 70). That route avoids the book's complex analysis but not a
hypothesis about primes.

The Chen chain for `2p + 1` is re-anchored at Siegel–Walfisz (Brief 71):
`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz_and_gap` assumes
`siegelWalfisz_obligation`, `almostPrimeDistribution_obligation`,
`nonConcentration_obligation` and `chenL3MissingSpan`, and the audit lists
exactly these. `wellFactorableBV_obligation`, `typeI_obligation` and
`typeII_obligation` follow from Siegel–Walfisz at level `x^{1/2−ε}`. No
positive Chen-weighted count was proved at Brief 71: the positivity lived inside
`chenL3MissingSpan`. (This paragraph is the Brief 71 snapshot; Briefs 82–90
proved the count, see below.) The plan from here is `docs/chen_positivity_plan.md`.

**Conditional lower bounds for primes (Brief 72).** Distinct from the
unconditional Brun survivor bound, which counts survivors, not primes.
`chenType_positiveCount_of_siegelWalfisz` gives, eventually,
`c x/(log x)² ⩽ #{x < p ⩽ 2x : p prime, 2p + 1 has no prime factor ⩽ x^{50/399}}`,
and `exists_prime_omega_two_mul_add_one_le_seven_of_siegelWalfisz` gives
infinitely many primes `p` with `Ω(2p + 1) ⩽ 7`. Both assume
`siegelWalfisz_obligation` alone, so neither constant range is effective. They
are known results of the type of GSM 203 Corollary 18.13, far weaker than
Chen's theorem, and not about Sophie Germain primes. Since Brief 72 the Chen
chain also has a three-hypothesis form
(`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz_and_switched`), as
`nonConcentration_obligation` is proved.

**The main and small terms of Chen's sum (Brief 74).** *Superseded in part by
Brief 82, which proves the linear sieve; the endpoints below are frozen and keep
`linearSieve_obligation` as a recorded premise.* The linear sieve is
registered as one named obligation, `linearSieve_obligation`, faithful to
GSM 203 p. 202; it is not proved. With it and Siegel–Walfisz:
- `chenMain_lower` bounds the main term `S₁` below by
  `X₁V₁(x^{1/10})(2e^γ f₀(4.99) − η)`;
- `chenSmall_upper` bounds the small-prime correction `S₂` above by
  `X₁V₁(x^{1/10})(2e^γ ∫ F₀(4.99 − 10t)/t dt + η)`;
- `chenMainSmall_combined` puts the two together; these are the constants of
  Brief 73's margin.

The audit lists exactly these two hypotheses for all three. These are
standard textbook steps, and by themselves they are not a positive
Chen-weighted count.

**Chen's argument for `2p + 1`, end to end (Brief 75).** *Superseded by
Briefs 76 and 82: the endpoint now assumes Siegel–Walfisz alone.* The switched
distribution is registered as `switchedDistribution_obligation`, in the form
the switched sieve consumes; it is not proved, and Brief 76 is to derive it
from Siegel–Walfisz. With it, the linear sieve and Siegel–Walfisz:
- `switched_upper_normalised` bounds the switched sums `T₁`, `T₂` with the
  constants of the margin, the densities being Brief 75's explicit upper
  bounds `D_j` (`switchedMass_le`, from Siegel–Walfisz alone);
- `dyadic_positive` makes the dyadic weighted sum exceed twice the exceptions;
- `exists_prime_almostPrime_two_mul_add_one_of_linearSieve` gives infinitely
  many primes `p` with `2p + 1` a `P₂`.

The audit lists exactly `linearSieve_obligation`, `siegelWalfisz_obligation` and
`switchedDistribution_obligation` for the endpoint, none of which is proved
here. This is the analogue of Chen's theorem for `2p + 1`, a known result,
formalised along the textbook argument; it is not about Sophie Germain primes.
The older `P₂` chains of §2 (through `chenL3MissingSpan`) are unchanged.

**Chen's argument for `2p + 1` on two named hypotheses (Brief 76).** *Superseded
by Brief 82, which proves the linear sieve.*
`switchedDistribution_of_siegelWalfisz` derives the switched distribution from
Siegel–Walfisz: the switched weights factor exactly as a convolution `α ∗ β`
(`α` bounded, supported in `[x^{2/5}, 7x^{2/3}]`; `β` the primes `⩾ x^{1/10}`),
and a Bombieri–Vinogradov bound for such window convolutions
(`sum_norm_apDiscrepancy_windowConv_le`, `ConvolutionBV.lean`, unconditional,
its small-conductor input an ordinary hypothesis) takes its small conductors
from Siegel–Walfisz (`primeCharSum_small_of_siegelWalfisz`) and its large
conductors from Theorem 24. Composing with Brief 75,
`exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz`
gives infinitely many primes `p` with `2p + 1` a `P₂`. **Chen's argument for
`2p + 1` is machine-checked end to end conditional on two classical theorems,
the linear sieve and Siegel–Walfisz, neither proved here.** The audit lists
exactly `linearSieve_obligation` and `siegelWalfisz_obligation` for it; the
switched distribution appears in its closure only as a proved statement.
Siegel–Walfisz is ineffective, so no threshold is effective. This is a known
result formalised, not a new one, and it is not about Sophie Germain primes.

**Chen's argument for `2p + 1` on Siegel–Walfisz alone (Brief 82).**
`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz` is Brief 76's endpoint with
`linearSieve_proved`: infinitely many primes `p` have `2p + 1` a `P₂`. **Chen's argument
for `2p + 1` is machine-checked conditional on the Siegel–Walfisz theorem alone, which
is not proved here and is ineffective.** The audit lists exactly
`siegelWalfisz_obligation` as its premise; `linearSieve_obligation` and
`switchedDistribution_obligation` appear in its closure only as proved statements. This
is a known result formalised, not a new one, and it is not about Sophie Germain primes.

Two further theorems are conditional on statements that are not named
hypotheses. `sgInfinite_of_NT_infinitely_often_in_class` and
`sgInfinite_of_NT_infinitely_often_mod_fifteen` (`SophieGermain/NTConnection.lean`)
assume that infinitely many primes satisfy the condition NT in a residue
class, which is open. `chenWeightedSum_gt_exceptions_at_witness`
(`ChenDominance.lean`) assumes the analytic estimates of the Chen chain as
explicit `∀ᶠ` inequalities.

## 3. The named hypotheses

Status is the audit's, which the "superseded" note supplements:

- **proved**: some theorem with no named or propositional premise concludes
  it;
- **reduced**: theorems conclude it, but each has premises;
- **open**: no theorem concludes it.

The registering brief is the commit that introduced the definition.

| hypothesis | file (under `SophieGermain/LowerBound/` unless shown) | brief | status | what it records |
|---|---|---|---|---|
| `siegelWalfisz_obligation` | `AnalyticObligations.lean` | 48 | proved | Siegel–Walfisz, in a form Koukoulopoulos' Theorem 12.1 (p. 118) implies; proved in Brief 90 by `siegelWalfisz_proved` (`Analytic/SiegelWalfiszPi.lean`, no premises), through Siegel's theorem (Brief 89); ineffective |
| `theorem13_2_obligation` | `MoebiusProgressions.lean` | 67 | reduced | Koukoulopoulos' Theorem 13.2 (p. 134) at `k = 1`, `κ ∈ {0, −1}`; its case `κ = 0` is proved (`theorem13_2_kappa_zero`, Brief 69), its case `κ = −1` from Siegel–Walfisz (Brief 70) |
| `pntLogPowerError` | `MoebiusPNT.lean` | 70 | reduced | the Prime Number Theorem with log-power error for `ψ`, every `y ⩾ 2`; proved from Siegel–Walfisz; not an obligation |
| `primeInputForThm13_2` | `MoebiusProgressions.lean` | 67 | reduced | the prime-sum input (13.1) for `f = 1_{(n,n₀)=1}μχ`; proved from Siegel–Walfisz; not an obligation |
| `corollary13_4_obligation` | `SmallConductor.lean` | 66 | reduced | Koukoulopoulos' Corollary 13.4 (p. 135), Möbius sums in progressions |
| `smallConductorInput_obligation` | `KFrameInterface.lean` | 60 | reduced | Koukoulopoulos' Theorem 26.4 (p. 281) at `Λ♭` |
| `RestrictionAwareSmallConductorInput` | `KFrameInterface.lean` | 60 | open | the same quantifier shape as a predicate on any sequence |
| `typeIICharacterSum_obligation` | `KFrameInterface.lean` | 60 | open, **superseded** | Theorem 26.6 with the bracket misread; very probably false; superseded by the corrected form (Brief 62) |
| `typeIICharacterSumCorrected_obligation` | `TypeIIBridge.lean` | 62 | proved | Theorem 26.6 (p. 283) as printed |
| `largeSieve_obligation` | `AnalyticObligations.lean` | 48 | open | the additive large sieve at the classical constant `N + Q²` (the docstring calls `N − 1 + Q²` the sharp value); stronger than the proved `πN + Q²` form, which every consumer uses |
| `largeSieveUniform_obligation` | `LargeSieveBridge.lean` | 50 | proved | the same at the relaxed constant `πN + Q²` |
| `characterLargeSieve_obligation` | `CharacterObligations.lean` | 51 | proved | the primitive-character large sieve (Jameson LS3.17 shape) |
| `additiveToCharacterTransfer_obligation` | `CharacterObligations.lean` | 51 | proved | additive large sieve ⇒ character form |
| `conductorReorganization_obligation` | `CharacterObligations.lean` | 51 | proved | regrouping characters by conductor |
| `gaussSumNormPrimitive_obligation` | `CharacterObligations.lean` | 51 | proved | `‖τ(χ)‖ = √q` for primitive `χ`; proved in Brief 83 by `gaussSumNormPrimitive_proved` (`GaussSumNorm.lean`, no premises), which applies mathlib's `DirichletCharacter.norm_gaussSum_stdAddChar`; the transfer already used that theorem, so no headline needed this `Prop` |
| `bilinearDistribution_obligation` | `CharacterObligations.lean` | 51 | open | Harper's Proposition 7.4 shape |
| `coprimeVarianceLargeSieve_obligation` | `CoprimeVarianceObligation.lean` | 56 | proved | Harper's Theorem 7.2 part 1 |
| `wellFactorableBV_obligation` | `AnalyticObligations.lean` | 48 | reduced | [MS2017] Hypothesis 6.3(1), well-factorable BV at level `x^{1/2−ε}`; implied by `siegelWalfisz_obligation` (Brief 71) |
| `almostPrimeDistribution_obligation` | `AnalyticObligations.lean` | 48 | reduced* | [MS2017] Hypothesis 6.3(2) |
| `nonConcentration_obligation` | `AnalyticObligations.lean` | 48 | proved | [MS2017] Hypothesis 6.3(3); proved outright, its instance being degenerate (`nonConcentration_obligation_holds`, Brief 72) |
| `typeII_obligation` | `AnalyticObligations.lean` | 48 | reduced | the bilinear type-II distribution shape; implied by `siegelWalfisz_obligation` (Brief 71) |
| `typeI_obligation` | `AnalyticObligations.lean` | 48 | reduced | the one-sided type-I distribution shape; implied by `siegelWalfisz_obligation` (Brief 71) |
| `ChenWeightedSieveInput` | `ConditionalChen.lean` | 44 | reduced | the analytic input of Chen's theorem for `2p + 1`, black-boxed; concluded only from the unproved bundle `ChenSieveOutputInput` |
| `linearSieve_obligation` | `LinearSieve.lean` | 74 | proved | the linear sieve, GSM 203 p. 202 (Iwaniec's beta sieve at `κ = 1`), in the family form with Axiom 3 for every `A`; the fidelity reading is §31.2 of `sg_character_large_sieve.md`; proved as registered by `linearSieve_proved` (Brief 82, `LinearSieveProof.lean`, no premises), through Briefs 77–82 (`docs/linear_sieve_plan.md`) |
| `switchedDistribution_obligation` | `SwitchedDistribution.lean` | 75 | reduced | the switched sums `T₁`, `T₂` in progressions `m ≡ 1 (mod 2r)`, all squarefree `r ⩽ x^{0.499}`, saving `(log x)^{−A}`; the form the switched sieve consumes (§32.2 of `sg_character_large_sieve.md`); to be derived from Siegel–Walfisz (Brief 76); implied by `siegelWalfisz_obligation` (`switchedDistribution_of_siegelWalfisz`, Brief 76) |
| `switchedDistributionGen_obligation` | `SwitchedDistributionGen.lean` | 99 | proved | the switched distribution for general exponents `(α, β)`; the frozen `switchedDistribution_obligation` is the case `(1/10, 997/3000)` (`switchedDistributionGen_frozen_iff`); proved for `1/10 ⩽ α ⩽ β`, `2/5 ⩽ α + β` by `switchedDistributionGen_proved`, and at `(1/8, 3/10)` by `switchedDistribution8_proved` (`SwitchedBVGen.lean`, Brief 99) |
| `wellFactorableLevel_obligation` | `WellFactorableHyp.lean` | 104 | open | **refuted as encoded (Brief 112): `wellFactorableLevel_obligation_false`, false for every `θ` (take `ε = |θ| + 1`); kept, with `open` the machine status, as a frozen record of the defect; superseded by `wellFactorableLevelBounded_obligation` below.** The original description follows. the distribution hypothesis `H` of the `3/11` route (notes §59.3): the remainders `msRemainder x (mn)` of `{2p + 1}` weighted by bilinear coefficients `a_m b_n` of level `x^{θ−ε}` in the form of Iwaniec's Theorem 1 (Acta Arith. 37 (1980), p. 309), the split chosen by the hypothesis, are `≪ X₁/(log x)^A`; parameterised by `θ`; fixed-class analogues are BFI I Thm 10, Maynard II Thms 1.1–1.2 and Lichtman Prop. 6.6, but the class here is `−2̄ (mod q)` and no proof is known to us; assumed (as an explicit premise) only by `chenMainGenWF_lower` and `chenMain311WF_lower` (Brief 108). Level used downstream (Brief 105, notes §60.0): `θ_H = 29/50`; the computed minimum is `289/500` (Brief 104, rigorous at grid `1/400`), and `29/50` leaves slack for Iwaniec's error `E`; the obligation stays parametric in `θ` |
| `wellFactorableLevelBounded_obligation` | `WellFactorableHypBounded.lean` | 51 | reduced | **the corrected `H` (Brief 112, candidate C1 of notes §66.1): the old body with `ε < θ` added after `0 < ε`, nothing else changed; parameterised by `θ`. Open at `29/50`, the level the `3/11` count needs.** The machine status `reduced` records only the side condition `θ ≤ 1/2` of `wellFactorableLevelBounded_of_le_half` (true at every level `θ ≤ 1/2`, no other assumption: a satisfiability witness, not a result at `29/50`). Assumed (as an explicit premise) by `chenMainGenWF_lower_bounded`, `chenMain311WF_lower_bounded`, `chenCount311_lower_of_margin_bounded`, `chenCount311_lower_of_bounded` and `chenCount311_lower_of_bounded_omega`; audit row in `docs/hypothesis_audit.md`. |
| `wellFactorableWeights_obligation` | `WellFactorableWeights.lean` | 112 | reduced | **the well-factorable-weights form `H₂` of the hypothesis (Brief 113, candidate C2b of notes §66.1): for every `0 < ε < θ` there is a margin `τ` such that every weight `λ` that factors as `Σ_{mn=d} a_m b_n` at every split `μ ∈ [τ, θ−ε−τ]` (`IwaniecCoeff` at lengths `⌈x^μ⌉`, `⌈x^{θ−ε−μ}⌉`) has `\|Σ_{d<⌈x^{θ−ε}⌉} λ(d) r(d)\| ≪ X₁/(log x)^A`; parameterised by `θ`. Open at `29/50`: the fixed-class theorem BFI I Theorem 10 reaches `4/7 < 29/50`, and the class here is `−2̄ (mod d)`.** The machine status `reduced` records only that `wellFactorableLevelBounded_obligation` implies it (`wellFactorableWeights_of_bounded`) and the side condition `θ ≤ 1/2` of `wellFactorableWeights_of_le_half`. Assumed (as an explicit premise) by `chenMainGenWFW_lower`, `chenMain311WFW_lower`, `chenCount311_lower_of_margin_wf`, `chenCount311_lower_of_wf` and `chenCount311_lower_of_wf_omega`; audit row in `docs/hypothesis_audit.md`. |
| `chenL3MissingSpan` | `ChenMap.lean` | 48 | open | the missing linear-sieve span (distribution inputs ⇒ sieve output) |
| `chen_exception_dominance_open_item` | `ChenConsistency.lean` | 48 | proved | the exception-dominance specification, closed in Brief 49 |
| `SGDyadic` | `SophieGermain/ConditionalDensity.lean` | 29 | open | positive lower density of Sophie Germain primes in dyadic intervals |
| `SGInfinite` | `SophieGermain/Conjecture.lean` | 29 | reduced† | the Sophie Germain conjecture itself |
| `AAIStatement` | `General/Statements.lean` | 17 | proved | Amiri–Jafarian Amiri–Isaacs, `ψ(H) ≤ ψ(C_{|H|})` |
| `Lemma24Statement` | `General/Statements.lean` | 17 | proved | Herzog–Longobardi–Maj, Lemma 2.4 |
| `Thm31Statement` | `General/Statements.lean` | 17 | proved | Herzog–Longobardi–Maj, Theorem 3.1 |
| `Thm9Statement` | `General/Statements.lean` | 17 | proved | Herzog–Longobardi–Maj, Theorem 9 (`ψ′(G) ≤ f(q)`); proved on the group-theory track (`thm9Statement_proved`, gt-brief-07) |
| `ResidualQ2Statement` | `General/Statements.lean` | 17 | proved | the target proposition of the `ψ′` theorem, proved by `main` |
| `ClassSizeClaim` | `Quandle/Defs.lean` | gt21 | proved | class-size bound in symmetric and alternating groups of degree at least 26; proved by `h4c` |
| `Classification` | `Fitting/PsiFit.lean` | gt19 | open | the list of element-order spectra for index at most 14, from GAP; used only by the gt-brief-19 theorems, superseded by the gt-brief-20 proof, which does not need it |
| `Hlm711Proposition2Statement` | `General/Statements.lean` | gt07 | proved | Herzog-Longobardi-Maj, the groups attaining 7/11 |
| `Hlm711Theorem1Statement` | `General/Statements.lean` | gt07 | proved | Herzog-Longobardi-Maj, `ψ′ ≤ 7/11` for non-cyclic groups |
| `Hlm711Theorem3Statement` | `General/Statements.lean` | gt07 | proved | Herzog-Longobardi-Maj, `ψ′ < 1/(q−1)` |
| `HlmCorollary2Statement` | `General/Statements.lean` | gt04 | proved | odd order and `ψ′ > 85/301` implies nilpotent |
| `HlmCorollaryBIneqStatement` | `General/Statements.lean` | gt05 | proved | Herzog-Longobardi-Maj, Corollary B, inequalities |
| `HlmTheoremAQ3Statement` | `General/Statements.lean` | gt03 | proved | Herzog-Longobardi-Maj, Theorem A at `q = 3` |
| `HlmTheoremAQGt3IneqStatement` | `General/Statements.lean` | gt05 | proved | Herzog-Longobardi-Maj, Theorem A at `q > 3`, inequality |
| `LiebeckSaxlHypothesis` | `Quandle/Defs.lean` | gt21 | open | Liebeck-Saxl for almost simple groups; published, not formalised; original not read |
| `PrimitiveCheckHypothesis` | `Quandle/Theorem.lean` | gt21 | open | the GAP check `scripts/quandle/c1.g` |
| `SecondFamilyWitnessesFrom` | `GeneralQ/WitnessArithmetic.lean` | gt12 | open | large-prime-factor input; no longer needed by the sharp theorem |
| `SymAltCheckHypothesis` | `Quandle/Theorem.lean` | gt21 | open | the GAP check `scripts/quandle/c2.g` |
| `Thm9StatementOdd` | `General/Statements.lean` | gt02 | proved | Herzog-Longobardi-Maj, Theorem 9 at odd order |
| `WhistonHypothesis` | `Quandle/Defs.lean` | gt21 | open | Whiston, weaker form; published, not formalised; original not read |

\* Concluded only by the projections out of the bundle `ChenDistributionInputs`,
whose fields are the four Chen distribution obligations themselves. In
substance these two are open: nothing in the library proves them. Since
Brief 71 this footnote no longer applies to `wellFactorableBV_obligation`,
`typeI_obligation` and `typeII_obligation`, which follow from
`siegelWalfisz_obligation` (`LowerBound/ChenDistribution.lean`), and since
Brief 72 not to `nonConcentration_obligation`, which is proved.

† Concluded only by the two `sgInfinite_of_NT_…` theorems of §2, from the
open hypothesis that NT holds infinitely often. In substance the conjecture
is open.

### 3.1 The open entries, classified (Brief 83)

Every entry the baseline records as `status=open`, with a classification. The
evidence column cites where the entry is defined, which headline theorems take it
as a premise (read from `OBLIGATIONS_baseline.txt`), and the record that explains
it. The classification is documentary: it changes no statement and no status.
Brief 83 proved one entry outright, `gaussSumNormPrimitive_obligation`
(`gaussSumNormPrimitive_proved`), so it is no longer open. Brief 90 proved
`siegelWalfisz_obligation` (`siegelWalfisz_proved`), the only entry of class (a), so **class (a)
is now empty**: no open entry lies on the critical path of any current endpoint.

Classes: **(a)** open, on the critical path; **(b)** superseded by a later route;
**(c)** misregistered or believed false, do not prove; **(d)** a different track,
or out of scope.

| entry | class | defined in | headlines with it as a premise | evidence |
|---|---|---|---|---|
| `chenL3MissingSpan` | (b) | `LowerBound/ChenMap.lean` (Brief 48) | 3: `exists_prime_almostPrime_two_mul_add_one_of_L4_and_gap`, `…_of_siegelWalfisz_and_gap`, `…_of_siegelWalfisz_and_switched` | the "missing span" of the first conditional chain (Briefs 48–72); superseded by the dyadic chain (Brief 75), whose endpoint now assumes Siegel–Walfisz alone (Briefs 76, 82); `chen_positivity_plan.md`, final status |
| `typeIICharacterSum_obligation` | (c) | `LowerBound/KFrameInterface.lean` (Brief 60, frozen) | 1: `typeIICharacterSum_obligation_implies_corrected` (an implication, not a use) | registers Theorem 26.6 with the bracket misread as `√(MQ) + √(NQ)`; the reviewer's numerical test indicates it is false for every constant; superseded by `typeIICharacterSumCorrected_obligation`, proved (Brief 62); `corrections.md`, entry of 2026-12-22 |
| `largeSieve_obligation` | (b) | `LowerBound/AnalyticObligations.lean` (Brief 48) | 1: `largeSieve_obligation_implies_uniform` (an implication, not a use) | the additive large sieve at the constant `N + Q²`; superseded by `largeSieveUniform_obligation` (the constant `πN + Q²`), proved in Brief 50, which every consumer uses; the bridge docstring calls it the amended form. The brief's draft guessed (d); no consumer needs `N + Q²` |
| `bilinearDistribution_obligation` | (b) | `LowerBound/CharacterObligations.lean` (Brief 51) | none | Harper's Proposition 7.4 shape, registered for a Bombieri–Vinogradov route through the character large sieve; the project took Koukoulopoulos' chapter 26 route instead (Briefs 61–70), which reaches Bombieri–Vinogradov from Siegel–Walfisz without it; §15 of `sg_character_large_sieve.md` |
| `RestrictionAwareSmallConductorInput` | (b) | `LowerBound/KFrameInterface.lean` (Brief 60, frozen) | none | a predicate on a sequence, not a claim: its docstring notes it cannot hold for every sequence; its one instance, `smallConductorInput_obligation` (at `Λ♭`), is reduced to Siegel–Walfisz (Briefs 66–70) |
| `Thm9Statement` | (d) | `General/Statements.lean` (Brief 17) | none | Herzog–Longobardi–Maj, Theorem 9, from the group-theory track (`ψ′`); a premise only of `main_conditional` and `main_conditional_with_lemma24`, while `main` proves `ResidualQ2Statement` without it |
| `SGDyadic` | (d) | `SophieGermain/ConditionalDensity.lean` (Brief 29) | 1: `eventually_NT_of_sgDyadic` | the paper's Hypothesis (D), a positive lower density of Sophie Germain primes in dyadic intervals; it implies that there are infinitely many Sophie Germain primes, which is open; not on any lower-bound route of this project |

## 4. The paper map

The numbered results of `paper/Sophie Germain primes and the arithmetic input.md`
(version 46, committed in Brief 83's T0, through Theorem 40) with the declaration that backs each and the named
hypotheses it assumes. Differences of substance between the paper's wording
and the Lean statement are listed for the reviewer in §24.2 of
`docs/sg_character_large_sieve.md`.

| result | declaration | assumes |
|---|---|---|
| Theorem 1 | `sgInfinite_of_NT_infinitely_often_mod_fifteen` (and `…_in_class`) | none named; the paper's premise (NT infinitely often) is the theorem's hypothesis |
| Theorem 2 | `eventually_NT_of_sgDyadic` | `SGDyadic` (the paper's (D)) |
| Proposition 3 | `exists_admissible_residue_mod_prime`, `sgSingularProduct_pos` | none |
| Proposition 4 | `piSG_le_truncated_optimal_crude_error` | none |
| Lemma 5 | `truncatedSelbergDenominator_ge_log_sq` | none |
| Theorem 6 | `piSG_le_20000_of_two_le`, `piSG_le_8000_of_two_pow99_le`, `piSG_isLittleO_primeCounting`, `summable_inv_sophieGermain` | none |
| Proposition 7 | `survivor_almostPrime` | none |
| Theorem 8 | `sgSurvivorFactorIntervalCount_le_width_sieve_bound_exists` | none |
| Theorem 9 | `primeCountingAP_le` | none |
| Corollary 10 | `sgFactorIntervalCount_le`, `sgFactorIntervalCount_isBigO` | none |
| Theorem 11 | `piSG_le_of_denominator_bound` and the threshold bounds (`piSG_le_28_of_two_pow99_le` etc.) | none |
| Corollary 12 | `piSG_le_46_of_two_le` and the other all-range constants | none |
| Theorem 13 | `omega_companion_le_of_rough`, `roughCompanionCount_le`, `P2CompanionCount_le` | none |
| Lemma 14 | `sum_primesLE_reciprocal_le_log_log_add` | none |
| Theorem 15 | `sg_brun_lower_bound_exp_two` | none |
| Corollary 16 | `sg_brun_omega_corollary_exp_two`, `sg_brun_omega_unbounded_exp_two` | none |
| Theorem 17 | `chenWeight2_pos_length_le_two` | none |
| Theorem 18 | `chenExceptions_card_le` | none |
| Theorem 19 | `chenWitness_numerology_pointwise`, `chen_exception_dominance_witnessed` | none |
| conditional chain (§8, superseded by Theorems 38–40) | `exists_prime_almostPrime_two_mul_add_one_of_chenInput`, `…_of_L4_and_gap` | `ChenWeightedSieveInput`; `chenL3MissingSpan` and `ChenDistributionInputs` |
| Theorem 20 | `large_sieve_inequality`, `large_sieve_inequality_uniform` | none |
| Theorem 21 | `characterLargeSieve_holds`, `characterLargeSieve_primary` | none |
| Theorem 22 | `coprimeVarianceLargeSieve_holds` | none |
| Lemma 23 | `perron_lemma`, `perronMean_one_sub_half` | none |
| Theorem 24 | `typeIICharacterSum_holds_QsqrtM` | none |
| Lemma 25 | `vaughan_identity` | none |
| Theorem 26 | `corollary26_7_holds`, `corollary26_7_holds_windowed` | none |
| Theorem 27 | `theorem26_2_holds`, `corollary26_3_holds`, `lambdaSharp_apDiscrepancy_le` | none |
| Theorem 28 | `bombieriVinogradov_of_smallConductorInput` | `smallConductorInput_obligation` (Hypothesis (S)) |
| Theorem 29 | `smallConductorInput_of_corollary13_4`, `bombieriVinogradov_of_corollary13_4` | `corollary13_4_obligation` (Hypothesis (M)) |
| Theorem 30 | `corollary13_4_of_theorem13_2`, `bombieriVinogradov_of_theorem13_2_and_siegelWalfisz` | `theorem13_2_obligation` (Hypothesis (T)), `siegelWalfisz_obligation` (Hypothesis (SW)) |
| Theorem 31 | `exercise14_8_linear`, `theorem13_2_kappa_zero` | none |
| Theorem 32 | `pntLogPowerError_of_siegelWalfisz`, `moebius_sum_le_of_pnt`, `theorem13_2_case_neg_one_of_pnt`, with `theorem13_2_obligation_of_siegelWalfisz`, `corollary13_4_of_siegelWalfisz` and `bombieriVinogradov_of_siegelWalfisz` | `siegelWalfisz_obligation` (Hypothesis (SW)) |
| Theorem 33 | `chenRemainder_sum_le_of_siegelWalfisz`, `divisorWeighted_remainder_le_of_siegelWalfisz`, with `wellFactorableBV_of_siegelWalfisz`, `typeI_of_siegelWalfisz` and `typeII_of_siegelWalfisz` | `siegelWalfisz_obligation` (Hypothesis (SW)) |
| Theorem 34 | `fundamental_lemma_lower`, with `sum_prime_reciprocal_Ioc_le`, `prod_inv_one_sub_le` and `prod_one_sub_ge` | none |
| Theorem 35 | `chenType_positiveCount_of_siegelWalfisz`, `exists_prime_omega_two_mul_add_one_le_seven_of_siegelWalfisz` | `siegelWalfisz_obligation` (Hypothesis (SW)) |
| Theorem 36 | `chenMargin_ge`, `chenMargin_pos`, with `chenDelta1_eq` and `chenDelta2_eq` | none |
| Theorem 37 | `chenMain_lower`, `chenSmall_upper`, `chenMainSmall_combined`, with `two_chenMargin_eq` | `linearSieve_obligation` (Hypothesis (LS)), `siegelWalfisz_obligation` (Hypothesis (SW)); (LS) is proved by Theorem 40 |
| Theorem 38 | `exists_prime_almostPrime_two_mul_add_one_of_linearSieve`, with `switched_upper_normalised`, `switchedMass_le` and `chenMarginD_ge` | `linearSieve_obligation` (Hypothesis (LS)), `siegelWalfisz_obligation` (Hypothesis (SW)), `switchedDistribution_obligation` (Hypothesis (SD)); superseded by Theorems 39 and 40 |
| Theorem 39 | `switchedDistribution_of_siegelWalfisz` and `exists_prime_almostPrime_two_mul_add_one_of_linearSieve_and_siegelWalfisz`, with `sum_norm_apDiscrepancy_windowConv_le` (no hypothesis) and `primeCharSum_small_of_siegelWalfisz` | `siegelWalfisz_obligation`; the endpoint `linearSieve_obligation`, `siegelWalfisz_obligation`, superseded by Theorem 40 |
| the proof of (LS), §8 before Theorem 40 (Rosser's weights) | `rosserLower_sandwich`, `rosserUpper_sandwich`, `siftedSum_le_rosser`, `siftedSum_ge_rosser` (Brief 77) | none |
| the proof of (LS) (the functions `f_n`) | `Hfn_le`, `Hfn_three_le`, `hfn_sub_one_le`, `fn_eq_zero`, `fn_le_of_odd`, `fn_le_of_even`, `fn_summable_and_tsum_le` (Brief 78) | none |
| the proof of (LS) (`𝔽`, `𝕗`, `𝕗(2) = 0`) | `FF_continuousOn`, `ff_continuousOn`, `abs_FF_sub_one_le`, `abs_ff_sub_one_le`, `mul_FF_eq_Aconst`, `mul_FF_eq_integral`, `mul_ff_eq_integral`, `tendsto_sq_mul_FF_sub_one`, `tendsto_sq_mul_ff_sub_one`, `ff_two_eq_zero` (Brief 79) | none |
| the proof of (LS) (`A = 2e^γ`, the identification) | `qfun_one_eq`, `Aconst_eq_two_exp_eulerMascheroni`, `FF_eq_sieveF0`, `ff_eq_sieveSmallF0` (Brief 80) | none |
| the proof of (LS) (the main terms, `C = 29600`) | `rosserG_upper_eq`, `rosserG_lower_eq`, `Tn_succ`, `Tn_one_eq`, `partial_summation`, `sum_tauSeq_le`, `Tn_le`, `rosserG_upper_le`, `rosserG_lower_ge` (Brief 81) | none |
| Theorem 40 | `linearSieve_proved`, with `hdim_of_axiom2`, `rosserRem_smallSeq_le` and the four cases `eventually_upper`, `eventually_upper_one`, `eventually_lower`, `eventually_lower_two` (Brief 82) | none |
| Theorem 40, consequence | `exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz` (Brief 82) | `siegelWalfisz_obligation` (Hypothesis (SW)) |

## 5. What is not claimed

- The Sophie Germain conjecture is open. Nothing here proves it, and nothing
  here is evidence for it. Every `piSG` endpoint is an upper bound.
- The Brun survivor count is not a lower bound for `piSG` and not a theorem
  about bounded almost-primes.
- Since Brief 90 the `P₂` endpoint for `2p + 1` is unconditional
  (`exists_prime_almostPrime_two_mul_add_one`, no premises): Siegel–Walfisz is proved
  (`siegelWalfisz_proved`). It is a Chen-type theorem for the linear form `2p + 1`, a
  formalisation of known mathematics, not a new one. It rests on Siegel's theorem, so its
  implicit constants are ineffective, and it is an existence statement that gives no explicit
  `p`. It says nothing about whether `2p + 1` is prime: it does not prove that infinitely many
  Sophie Germain primes exist, the Sophie Germain conjecture remains open, and the parity
  barrier is untouched.
- (The record before Brief 90.) The Chen chain was conditional throughout. Even the weaker
  positive count and the `Ω(2p + 1) ⩽ 7` infinitude of Brief 72 assume Siegel–Walfisz, which
  Brief 90 proves; they are far weaker than Chen's theorem. The older chain
  to the almost-prime (`P₂`) statement (Briefs 48–72) additionally assumes the
  switched-sums distribution (`almostPrimeDistribution_obligation`) and the
  linear-sieve span (`chenL3MissingSpan`), both open; that route is superseded
  by the dyadic chain of Briefs 75–82, whose endpoint assumes Siegel–Walfisz
  alone.
- The main- and small-term bounds of Brief 74 take the linear sieve
  (`linearSieve_obligation`) as a premise, as well as Siegel–Walfisz. Since
  Brief 82 the linear sieve is proved (`linearSieve_proved`), so they hold on
  Siegel–Walfisz alone, which is not proved here. They are not a positive
  Chen-weighted count.
- (Superseded by Briefs 76 and 82; kept as the record.) The `P₂` endpoint of
  Brief 75 for `2p + 1` assumes the linear sieve,
  Siegel–Walfisz and the switched distribution
  (`switchedDistribution_obligation`), none of which is proved here. It is the
  analogue of Chen's theorem for `2p + 1`, a known result formalised; it says
  nothing about whether `2p + 1` is prime, so it is not about Sophie Germain
  primes.
- Brief 76 derives the switched distribution from Siegel–Walfisz, and Brief 82
  proves the linear sieve, so the `P₂` endpoint for `2p + 1`
  (`exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz`) assumes the
  Siegel–Walfisz theorem alone, which is not proved here. It is still
  conditional, still ineffective, and still not about Sophie Germain primes. It
  is Chen's theorem for `2p + 1`, a known result formalised, not a new one.
- The Bombieri–Vinogradov theorem for `Λ` is proved only under
  Siegel–Walfisz, which is not proved here. It is not a statement about Sophie
  Germain primes; through the Brief-71 reduction it yields the level
  `x^{1/2−ε}` distribution inputs of the Chen chain. The switched-sums input
  in the form [MS2017] prints it (`almostPrimeDistribution_obligation`) remains
  open; the form the switched sieve consumes (`switchedDistribution_obligation`)
  follows from Siegel–Walfisz (Brief 76).
- No constant downstream of Siegel–Walfisz is effective: Siegel's theorem
  gives no computable threshold.
- Formalising proofs printed in textbooks and papers is not new mathematics,
  and nothing here is described as new.
