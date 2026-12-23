# Brief 71: independent scoring results

Scored 2026-12-23 against `holdout/brief-71-expectations.md`, from a fresh fetch at `master` = `a9f9dce`. Builder: Claude Code. Tags: `brief-70` = `8315858`, pushed; `brief-71` exists only on the builder's machine.

## Checks

- History is linear from `8315858`.
- The spec, the Brief 70 scoring file and the paper `.docx` (version 32) were committed byte-for-byte unchanged.
- Lean changes:
  - the new `ChenDistribution.lean` (1297 lines);
  - a new audit list file;
  - the axiom audit, the fingerprint, one line in `check.sh`, and the baseline (18 lines added; one status changed, `typeI_obligation` open → reduced).
- LF line endings, no forbidden tokens, no apostrophe-suffixed names.
- `lake build PsiQ2 PsiQ2.Blueprint` succeeded (18602 jobs).
- `check.sh` exits 0 on the reviewer's fresh clone: 3661 fingerprint entries, all earlier ones unchanged, and 0 broken links in 59 files.
- **Statements** (`#check`):
  - `chenRemainder_sum_le_of_siegelWalfisz`, with the spec's shape: odd r ≤ ⌊2x^{1/2−ε}⌋, every A and ε;
  - `wellFactorableBV_of_siegelWalfisz`, `typeI_of_siegelWalfisz` and `typeII_of_siegelWalfisz`, each concluding the frozen obligation as written. The reviewer's one-line conjunction of all three from `siegelWalfisz_obligation` type-checks;
  - `exists_prime_almostPrime_two_mul_add_one_of_siegelWalfisz_and_gap`, with exactly the four hypotheses.
- `#print axioms` gives the standard three.
- **Audit.** The new endpoint's premises are exactly `[almostPrimeDistribution_obligation, chenL3MissingSpan, nonConcentration_obligation, siegelWalfisz_obligation]`, and no closure is unjustified. The builder correctly notes that `almostPrimeDistribution` and `nonConcentration` read "reduced" only through the bundle projections, and records that in STATUS and §28.3.
- **Records.**
  - `docs/corrections.md` gets a table of five places where frozen prose overstated the three obligations, with no frozen file edited.
  - The README says three obligations follow from Siegel–Walfisz and the chain still assumes the linear sieve, the switched sums and non-concentration.
  - No positive count is claimed.

## WS0 and WS4 (assessment)

- **WS0.** MS2017 Hypothesis 6.3 (arXiv v2 p. 15) matches the registered instances, and the reviewer's observation was confirmed against the definitions before any Lean.
- **WS4 is excellent and changes the plan.**
  - Only GSM 203 was opened for sieve theory, and the builder says so rather than citing Friedlander–Iwaniec or Halberstam–Richert unread.
  - The floating-point margin is 0.0614, explicitly labelled not rigorous.
  - The finding that e^γ cancels reduces the Mertens need to a two-sided estimate.
- **New finding: `nonConcentration_obligation` is degenerate.** As registered, it compares two counts that are equal at this instance, via the parity bijection n ↦ 2n + 3. So it is provable outright and carries none of the density content (6.3) the assembly needs. That is a registration defect, in the same family as Brief 62's: not false, but empty. It should be proved, recorded in corrections, and the density stated separately where it is consumed.
- **The plan's Brief 73 is the real crossing.** GSM 203 Corollary 18.13's route (the fundamental lemma plus level-1/2 distribution) gives a positive count of primes p with Ω(2p + 1) ≤ 7, conditional on Siegel–Walfisz alone. That is the project's first lower bound for primes rather than sieve survivors. The reviewer moves it forward to Brief 72.

## Scores

| Item | Prediction | Result |
|---|---|---|
| Step 0 / T0 / WS0 (observation confirmed) | done | Done, confirmed |
| WS1 Chen-sequence BV from SW | ~70% | **Done** |
| WS2 wellFactorableBV from SW | ~65% | **Done** |
| WS2 typeI, typeII from SW | ~65% | **Done** |
| WS3 re-anchored endpoint | ~80% | Done, exactly four hypotheses |
| WS4 extraction, inventory, plan | ~85% | **Done, with two substantive findings** |
| Records honest, no frozen edits | ~95% | Confirmed |

## Failure modes

None triggered.

## Verdict

Full marks. The distribution side of the Chen chain is now reduced to Siegel–Walfisz except for the switched sums. A plan exists that reaches a genuine positive count first, then P₂ modulo one named textbook theorem.
