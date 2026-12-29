# GT Track: Brief 12

The second-family witness interface machine-checked: Lemma W₂, the `tau` consumption, and the frontier theorem `generalQ_sharp_of_largeFactorWitness`

This is a proof brief in the gt-brief-07 shape, implementing the scoping of gt-brief-11 (`docs/gt_tau_witness.md` — read it first; §§1.2–1.5 are the specification of the mathematics and §§4.1–4.4 the specification of the interface). In the paper's numbering, this brief machine-checks **Proposition 9′** (the second-family witness algebra) and assembles it with the already machine-checked Theorem 8 (`generalQ_sharp_of_tau`) into a named frontier theorem. Priced total envelope: **400–700 lines** (the scoping's §4.2 costing — base estimate 290–520 — with the gt-brief-07 overrun calibration already applied; this spec distributes it across workstreams).

Read `AGENTS.md` first, in particular: *No proof artifacts, ever*, *Frozen means frozen*, *The conditional/unconditional distinction is load-bearing*, *Honesty framing is part of the mathematics*, *Git discipline*.

## What this brief is and is not

**What it proves, unconditionally:** the purely arithmetic chain — for a prime `q ≥ 13` and primes `ℓ`, `p` with `q < ℓ`, `ℓ ∣ p − 1`, `2p ≤ q²`, the chain

```
tau q < 2/q² ≤ 1/p < u p 1 < sgConfigValue ℓ p ≤ c
```

for every `c` with `IsConfigMax q c` — and its assembly into the sharp theorem `generalQ_sharp_of_largeFactorWitness`, whose group-theoretic conclusion is identical to that of `generalQ_sharp_of_tau` / `generalQ_sharp_of_IC`. Every one of these endpoints is unconditional and must audit to exactly `[propext, Classical.choice, Quot.sound]`.

**What it does not prove, and must never appear to prove:** the existence of a witness for any particular `q` or range of `q`. The statement "for every prime `q ≥ q₀`, a witness exists" is a number-theoretic input **not proved in this repository** (it follows in the outside literature from Akbary–Hambrook's effective theorem at an astronomical explicit threshold, and ineffectively from Fouvry; the finite intermediate range is open). It enters the development only as the named `Prop` `SecondFamilyWitnessesFrom`, exactly in the project's established `SGDyadic`/`ChenWeightedSieveInput` pattern, consumed by one conditional wrapper whose docstring states the conditionality plainly. Nothing in this brief is evidence about Sophie Germain primes; nothing here closes any case of the paper's open intermediate range; the computed witnesses of `scripts/gt_tau_witness.py` are **not** imported into Lean (no `decide` over prime searches, no computation import — the script stays a script).

**Explicitly out of scope:** any proof of a large-prime-factor theorem or any sieve development (under the fossilization contract that is upstream work or a deliberate cherry-pick, and it is not proposed here); the cases `q ∈ {5, 7, 11}` (the constant-2 certificate fails at `q = 11` — `tau 11 · 121 ≈ 2.0025` — and the paper does not claim the witness route there); the constant-3 variant of Lemma W₃ (the paper mentions it in passing; it has no consumer here); the paper (`paper/`) and its docx — the reviewer updates the paper after this brief's review; frozen documents and frozen declarations, which are untouched.

## Step 0. Foundation verification

1. `git status` clean apart from this spec itself, untracked. Report `HEAD`, `origin/master`, and the positions of tags `gt-brief-07`…`gt-brief-11`. **Expected positions** (the reviewer pushed them after accepting gt-brief-11): `HEAD` = `origin/master` = `544c08b7156967c635d1d3cf7add7b7ded625ba5`; tags `gt-brief-07` `f559635`, `gt-brief-08` `8a37a2d`, `gt-brief-09` `a376871`, `gt-brief-10` `5696b444198339014b1f6723ee51f1f8a062d14e`, `gt-brief-11` `8c61d4dcb97c867d43ad41c7ccb2ea8e20febf07`, all present locally **and on the remote**. If anything differs, stop and report; do not repair. Do not push, move, or re-create any tag.
2. Run the Step-0 gate: `cd lean && bash PsiQ2/check.sh` (Git Bash or equivalent POSIX shell; the portable elan lives in `.tools/elan-home`). Report `CHECK_EXIT`. Nothing may have drifted.
3. **Re-derive the certificates before writing any Lean.** With exact computer algebra (state the commands and outputs in the report), recompute, not copied from this spec or the document:
   - `u p 1` at prime `p` in closed form, and the sign of `sgConfigValue ℓ p − u p 1` as a single fraction in `ℓ, p`;
   - `u p 1 − 1/p` as a single fraction in `p`;
   - `2/q² − tau q` as a single fraction in `q`, with numerator `q³ − 10q² − 19q − 6` up to correctness, and its shifted form at `q = s + 13`;
   - the failure of the constant 2 at `q = 11` and the comparison `2p ≤ q² ⟹ 2/q² ≤ 1/p` for positive `p`.
   If any of these does not match `docs/gt_tau_witness.md` §§1.2–1.5, stop and report; the document, not this spec, is the specification of the mathematics, and a mismatch means one of them is wrong.

## T0. Housekeeping (own commit)

Commit `specs/gt-brief-12.md` unchanged.

## Workstream 1. The module shell and the named predicates (own commit)

New additive module `lean/PsiQ2/GeneralQ/WitnessArithmetic.lean`, importing `PsiQ2.GeneralQ.TauArithmetic` (the scoping's §4.1: the mathematically natural home is the `TauArithmetic` certificate layer; a new module importing it keeps the accounting clean and no frozen declaration moves). If the import structure forces placement inside `TauArithmetic.lean` instead, that is a recorded deviation, not a silent one. Register the module in the architecture map in WS5, not here.

```lean
/-- A second-family witness for `q`: primes `ℓ`, `p` with `ℓ` above `q`,
`ℓ` dividing `p − 1`, and `p` at most half of `q²`.  The side conditions are
exactly those of `IsSGConfigurationValue` plus the size constraint. -/
def HasSecondFamilyWitness (q : ℕ) : Prop :=
  ∃ ℓ p : ℕ, ℓ.Prime ∧ q < ℓ ∧ p.Prime ∧ ℓ ∣ p - 1 ∧ 2 * p ≤ q ^ 2

/-- The unproved number-theoretic input: from `q₀` onward every prime has a
second-family witness.  Not proved in this repository; see the docstrings of
its consumers for exactly what is and is not machine-checked. -/
def SecondFamilyWitnessesFrom (q₀ : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → q₀ ≤ q → HasSecondFamilyWitness q
```

Binding notes: (i) the divisibility and size conditions are natural-number statements with natural subtraction, exactly matching `IsSGConfigurationValue` in `GeneralQ/Main.lean` — verify by reading that definition, and if the witness side conditions diverge from it in any way, stop and report, since the consumption step depends on the match; (ii) the docstring of `SecondFamilyWitnessesFrom` must state plainly that the input is not proved in this repository, that it follows in the outside literature from cited analytic theorems at an explicit astronomical threshold (and ineffectively for all large `q`), and that the intermediate range is open — no silent strength, no silent weakness; (iii) minor elaboration adjustments (binder order, implicitness) are free; the mathematical content is fixed, and any adjustment is recorded in the report.

## Workstream 2. The certificate layer (own commits)

Est. 180–330 lines. The scoping's central design constraint is binding: **the three-step chain, never the direct certificate.** Putting `sgConfigValue ℓ p − tau q` over a common denominator in one step gives a degree-9 numerator in `(q, ℓ, p)` with 55 monomials (the scoping computed it exactly); that route is forbidden — it roughly doubles the cost and produces fragile goals. The pieces:

1. `u_prime_one_lt_sgConfigValue` — for primes `ℓ`, `p`: `u p 1 < sgConfigValue ℓ p`. By the definition `sgConfigValue ℓ p = (1 − u p 1)/(psiC ℓ : ℚ) + u p 1` this is positivity of `(1 − u p 1)/(psiC ℓ : ℚ)`, from `sg_u_prime_one_lt_one` and `psiC` positivity at prime `ℓ`. Small; the friction is casts and nonzero bookkeeping, not content.
2. `one_div_lt_u_prime_one` — for prime `p`: `(1/p : ℚ) < u p 1`. Through `u_prime_one_eq` (`u p 1 = p/(p² − p + 1)`), cross-multiplied positives, reducing to `1 < p`. Guided positivity; no nonlinear search left unguided.
3. `tau_lt_two_div_sq` — for `13 ≤ q`: `tau q < 2/(q : ℚ)^2`. **The real certificate of the brief**, in the established `TauArithmetic` style: rewrite `tau` through `tau_eq_closed`, take the difference `2/q² − tau q` as a single fraction with positive denominator `2q⁴(q² + 3q + 3)` and numerator `q³ − 10q² − 19q − 6`, then prove the numerator positive by the displayed shift `q = s + 13` with `s = q − 13 ≥ 0`, the shifted polynomial `s³ + 29s² + 228s + 254` having all coefficients positive (as re-derived in Step 0.3 — do not copy the coefficients from this spec). Follow the `tau_lt_threshold` template in the same file family: `set x : ℚ := (q : ℚ)`, exact casts, `field_simp`/`ring` for the fraction identity, `nlinarith` over nonnegative powers of the shift variable for positivity.
4. `tau_lt_sgConfigValue_of_witness` — the chain: for a prime `q` with `13 ≤ q` and primes `ℓ`, `p` with `q < ℓ`, `ℓ ∣ p − 1`, `2 * p ≤ q ^ 2` (natural-number hypotheses exactly as in `HasSecondFamilyWitness`),

```
tau q < 2/(q:ℚ)² ≤ (1/p : ℚ) < u p 1 < sgConfigValue ℓ p.
```

   The middle step is the cast lemma `2p ≤ q² ⟹ 2/q² ≤ 1/p` over positive rationals (cross-multiplied, `p ≥ 1`); watch natural-to-rational casts through `2 * p ≤ q ^ 2` — the gt-track experience is that this is where the time goes, not in the comparisons. Note `q < ℓ` is **not** used in the arithmetic chain — it is a configuration side condition consumed in WS3, not here; do not drop it from the witness predicate and do not use it here.

Zero `set_option` overrides anywhere — a resisting certificate is a stop-and-report, not an override (the gt-brief-07 rule). Numeral sanity checks (`tau 13 < 2/169` by `norm_num`-grade automation, and the failure direction at `q = 11` if cheap) may be included as unregistered private lemmas or left in the report; they are not deliverables.

## Workstream 3. Consumption through `IsConfigMax` (own commit)

Est. 30–60 lines.

`tau_lt_configMax_of_secondFamilyWitness {q : ℕ} {c : ℚ} (hq : q.Prime) (h13 : 13 ≤ q) (hc : IsConfigMax q c) (hw : HasSecondFamilyWitness q) : tau q < c` — unpack the witness, exhibit `IsSGConfigurationValue q (sgConfigValue ℓ p)` from the definition in `GeneralQ/Main.lean` (the side conditions are the witness's own, which is why WS1's match-check is load-bearing), bound it by `c` through `hc`, and chain with WS2.4. Follow `tau_lt_configMax_of_IC` in `TauArithmetic.lean` as the direct template. This is the machine-checked form of the paper's Proposition 9′ — the docstring says so, with the paper numbered result named, in the established style.

## Workstream 4. The frontier theorem and the conditional wrapper (own commit)

Est. 50–90 lines.

1. `generalQ_sharp_of_largeFactorWitness (q : ℕ) (hq : q.Prime) (h13 : 13 ≤ q) (hw : HasSecondFamilyWitness q) (c : ℚ) (hc : IsConfigMax q c) (G : Type u) [Group G] [Fintype G]` with conclusion identical to `generalQ_sharp_of_tau`'s:

```
¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
q ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsGeneralQExtremal q c G)
```

   The proof is the two-line assembly of the scoping's §4.1: `tau_lt_configMax_of_secondFamilyWitness` then `generalQ_sharp_of_tau` (the `5 ≤ q` hypothesis by `omega`). Its docstring states that the witness hypothesis is a per-`q` arithmetic certificate, that the group-theoretic content is machine-checked unconditionally, and that nothing here proves a witness exists for any `q`.
2. `generalQ_sharp_of_secondFamilyWitnesses (q₀ q : ℕ) (hq : q.Prime) (h13 : 13 ≤ q) (hq0 : q₀ ≤ q) (hinput : SecondFamilyWitnessesFrom q₀) (c : ℚ) (hc : IsConfigMax q c) (G : Type u) [Group G] [Fintype G]` — same conclusion, instantiating the input at the ambient `q`. Convenience packaging, not a stronger theorem, and its docstring carries the honesty pattern verbatim in content:

```
This theorem is conditional on SecondFamilyWitnessesFrom q₀, an unproved
number-theoretic input in this repository.  The group-theoretic reduction is
machine-checked; the shifted-prime input is not.  This is not an unconditional
all-q theorem, and it is not evidence about Sophie Germain primes.
```

   Then check — honestly, against the audit output in WS5, not by assumption — that the obligation audit picks the input up as a named premise of the wrapper. If the audit machinery does not recognise the shape (e.g. because the input is a `def` rather than a structure in the usual pattern), stop and report; do not weaken the honesty surface to make the audit pass.

## Workstream 5. The freeze (own commits)

1. **Obligation audit**: new additive `lean/PsiQ2/Audit/ObligationAuditGt12.lean` in the exact `ObligationAuditGt07` pattern, with `headlineTheoremsGt12 := [``PsiQ2.generalQ_sharp_of_largeFactorWitness, ``PsiQ2.generalQ_sharp_of_secondFamilyWitnesses]` (and `tau_lt_configMax_of_secondFamilyWitness` as well if it reads as a headline — decide and say why); `ObligationAuditRun.lean` extended to import it and run `#obligation_audit_gt12` over the concatenated lists, its module docstring extended in the same style; the baseline **regenerated deliberately** with `lake env lean ../scripts/obligation_audit.lean > PsiQ2/OBLIGATIONS_baseline.txt` from `lean/`, the commit message saying why. The wrapper's baseline entry must show the conditional premise; the unconditional endpoints must show none. Paste the new entries verbatim in the report.
2. **Fingerprint**: generate the current fingerprint with `bash PsiQ2/fingerprint.sh`, register it as `lean/PsiQ2/FINGERPRINT_gtbrief12.txt`, and add the corresponding `python3 PsiQ2/fingerprint_check.py PsiQ2/FINGERPRINT_gtbrief12.txt .lake/psiq2-fingerprint-current.txt --extended` line to `check.sh` after the `gtbrief07` line.
3. **Architecture and documentation**: `lean/PsiQ2/ARCHITECTURE.md` module-map entry for `GeneralQ/WitnessArithmetic.lean` in the established style (read the `TauArithmetic`/`FrontierV4` entries first and match them); a dated, additive status note in `docs/gt_tau_witness.md` recording that the §4 scoping is **discharged** at this brief, with the exact declaration names. No other document is edited; the paper is the reviewer's.
4. **Final gate**: `cd lean && bash PsiQ2/check.sh` green in full — artifact scan, build, every frozen series verifying unchanged piecewise, axiom audit, closure check, doc links, obligation baseline. Report `CHECK_EXIT` and the log tail.
5. Commits in the established granularity; standard `Generated with [Devin]` trailer. **Tag `gt-brief-12` created locally at the final commit, not pushed**; master pushed through the penultimate commit per convention.

## Constraints and reporting

- **Frozen means frozen**: nothing existing is edited; everything is additive-alongside. `git diff` of frozen files empty at the end; the only pre-existing files touched are `check.sh`, `PsiQ2/OBLIGATIONS_baseline.txt`, `Audit/ObligationAuditRun.lean`, `ARCHITECTURE.md`, `docs/gt_tau_witness.md` (additive status note), each in the established additive pattern.
- Zero proof artifacts; every endpoint audits to exactly `[propext, Classical.choice, Quot.sound]` — audit each endpoint verbatim in the report, not just the headlines.
- **No existence leakage**: nothing in the development asserts or implies that a witness exists for any `q` — not in a theorem, not in a docstring, not in a numeral. The computation of `scripts/gt_tau_witness.py` is not imported. Any accidental strengthening is reported, not shipped.
- **No `set_option` overrides anywhere.**
- The scoping document is the specification of the mathematics; where this spec and the document disagree beyond elaboration detail, stop and report rather than patching silently.
- Honest line accounting in the report — the gt-brief-04/05/07 standard: per-file counts, priced-vs-actual per workstream against this spec's envelopes, deviations named.
- Report format per the established template: the Step-0 positions and `CHECK_EXIT`s; the CAS outputs of Step 0.3; the workstream correspondence table; deviations; the honest accounting; the freeze results; the axiom audits verbatim; the new obligation-baseline entries verbatim; the final `git diff --name-only` against the starting commit.
