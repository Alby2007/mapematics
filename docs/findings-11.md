# Brief 11 findings: a focused generalisation run, completed

## Time plan vs actual

| phase | planned | actual |
|---|---|---|
| Part 0 + Part A | at most one hour from 01:15 UTC (hard stop 02:20) | Part 0 about 5 minutes; Part A overran the hard stop, finishing near 02:25 UTC, mostly on the matrix-nilpotence probe rerun and the encard/finiteness-conjunction rewrite |
| freeze 1 (operators+witnesses) | inside Part A | tagged `brief-11-freeze-operators` within the window |
| freeze 2 (candidates+order+plan) | inside Part A | tagged `brief-11-freeze-candidates` shortly after the hard stop |
| the run, 40 positions | rest of session | completed in-session; in-log span roughly 01:25-04:20 UTC |

The frozen order was completed in one session: all 40 candidates processed, no re-freeze, no skipped positions.

## Part A fixes (all in place)

- A1: root-set operator rewritten to the type-correct finite-and-ncard conjunction form (`Set.encard` has no lawful coercion into the degree order; the conjunction is the brief-approved alternative). Test: the operator never emits bare `Set.ncard` on possibly-infinite sets.
- A2: degeneracy guard v2 covering `Nat.card`, `Fintype.card` after finiteness drop, `Set.ncard`, coerced `Finset.card`, `orderOf`.
- A3: exclusion rule v2 against all auto-generated name shapes; the test runs on the frozen candidate list itself.
- A4: order-alignment corrections (`disjoint_compl_right_iff`, `sSup_atoms_le_eq`, supremum/infimum exact) in `data/alignment/order/alignment_v3.jsonl`; A3-006 rescored as a false absence; regression entries added.
- A5: `docs/findings-10-corrections.md` — including the nilpotence-probe rerun: `decide` REDUCED the matrix arithmetic and soundly proved the proposition false. Kernel reduction is sound, so the elaborated statement did not encode the intended arithmetic; the failure is in the probe's statement construction. No `decide` malfunction occurred — the Brief-10 "evaluate incorrectly" phrasing was wrong. The witness row is withdrawn.
- A6: the claims ledger below, enforced by `tests/test_claims_ledger.py`.

## The experiment design, as frozen

- 20+20 candidates exactly matched on operator. The brief asked 24+24; the shortfall is structural — three group-sourced operators have zero blind candidates in the pool — recorded in the freeze.
- Pre-registered power statement: at 20 per arm only large rate differences are detectable (roughly 10% vs 55% or larger for 80% power at one-sided alpha 0.05); small differences are uninformative either way.
- Harness-written start/end records, non-overlapping windows, frozen-order enforcement — machine-tested in `tests/test_attempt_log_integrity.py`.

## Funnel and execution

- 40/40 positions processed in the frozen order. No position skipped; no re-freeze; windows do not overlap.
- Two automated tiers ran uniformly per candidate in one compile each. Tier 2's mechanical instantiation almost never fired — real witness shapes are rarely mechanically substitutable — and is honestly reported as near-inert; the witness library instead functioned as a menu for tier-3 construction (positions 27 and 37 directly used library rows).
- One window overrun: position 13 ran about 23 minutes against the 8-minute cap. It is flagged in the log and excluded in the sensitivity analysis. Position 24's counterexample compile was prepared pre-window and is disclosed in its note. Position 3's window also overran during parallel corrections work early in the session; it ended `open` either way, so no resolution depends on it.

## Outcome census (all 40)

| outcome | count |
|---|---|
| open | 27 |
| generalisation_proved — `lean/generalise_v3/agent/pos004.lean:pos004` et al | 5 |
| refuted — `lean/generalise_v3/agent/pos024_counterexample.lean:pos024_counterexample` et al | 3 |
| equivalent_by_wedderburn | 3 |
| not_testable | 2 |

## The resolutions

### Proofs (compiled, no sorry; triviality/degeneracy/absence checks recorded)

1. pos 4 `MvPolynomial.map_mvPolynomial_eq_eval₂` — finite-drop. Proved by ring-hom extensionality; finiteness spurious in the original proof. Absent on current master (A3-009). `lean/generalise_v3/agent/pos004.lean`
2. pos 11 `Ideal.is_fg_degreeLE` — commring-to-ring. The original two-line noetherian proof transfers verbatim; commutativity spurious. Absent on master (A3-010). `pos011.lean`
3. pos 13 `Ideal.Quotient.maximal_of_isField` — ideal-twosided. NOT verbatim: needs a genuine one-sidedness repair (the inverse must act on the left because ideals are left ideals). Absent on master (A3-011). `pos013.lean`. WINDOW OVERRUN flagged.
4. pos 14 `Polynomial.disjoint_ker_aeval_of_isCoprime` — group-to-monoid on the module. Verbatim transfer; subtraction in M never used. Master still `[AddCommGroup M]` (A3-012). `pos014.lean`
5. pos 16 `Polynomial.sup_aeval_range_eq_top_of_isCoprime` — same family. Verbatim transfer. Master still group-scoped (A3-013). `pos016.lean`

### Refutations (compiled counterexamples with faithfulness checks)

1. pos 24 `FiniteField.card` (field-to-commring): K = ZMod 4, p = 4 — characteristic 4 exists but 4 is not prime. `pos024_counterexample.lean`. Tier 3; pre-window preparation disclosed in the log note.
2. pos 27 `Ideal.Quotient.isDomain_iff_prime` (isdomain-to-nozerodivisors): the TOP ideal — trivial quotients have NoZeroDivisors (`Subsingleton.to_noZeroDivisors`) but ⊤ is never prime. `pos027_counterexample.lean`. The frozen witness library's trivial-ring row productive — exactly the degeneracy the design anticipated.
3. pos 37 `isOfFinOrder_of_finite` (finite-drop): Multiplicative ℕ, the frozen library's finite-drop row — powers of ofAdd 1 injective. `pos037_counterexample.lean`. Completed inside the window.

### Wedderburn closures (excluded from the strict metric, as pre-registered)

pos 7, 20, 39 — finite division rings are commutative, so division-ring forms of finite-field theorems close through the `littleWedderburn` instance (`lean/generalise_v3/agent/pos020.lean:pos020`). pos 7 and 39 were genuine tier-1 `exact?` hits (verified by error-section analysis); pos 20 was a tier-3 closure.

### not_testable (gate-correctness findings)

- pos 17: polynomial `/` does not exist over plain commutative rings — the statement does not elaborate.
- pos 29: `Polynomial.roots` does not exist over plain noncommutative rings — the statement does not elaborate.

Both passed the Brief-10-derived wellformedness gate. The gate's sorry-tolerant elaboration check admits statements whose instances do not resolve in real proofs — a pipeline defect for a future brief.

## B5: the pre-registered comparison

Primary metric — non-trivial resolutions among non-cursory attempted candidates (outcome labels per the frozen plan). All 40 attempts were non-cursory; per-candidate citations in the resolution sections above and below.

| arm | non-trivial resolutions |
|---|---|
| guided | 3/20 |
| blind | 5/20 |

**Pre-registered one-sided Fisher exact test (guided greater than blind): p = 0.88.** No evidence for a map-guided advantage. Sensitivity excluding the overrun position 13: guided 3/20 vs blind 4/19 — same conclusion.

At the intermediate position 18 the numbers had been 0/8 vs 5/10 — an alarming-looking inverse trend produced entirely by random clustering of blind positions in the middle of the frozen order. It diluted to non-significance as the order completed (exploratory inverse p = 0.35). This is exactly the failure mode Brief 10 suffered and Brief 11 was designed to avoid: partial runs of a frozen order can be wildly misleading, and only the complete run is interpretable.

Power honesty, per the pre-registration: with 20 per arm the design cannot detect small effects. What the experiment provides is a failure to find any positive signal under uniform, machine-logged, equal-effort conditions — not evidence that no advantage exists. Descriptive breakdown (small numbers, no inference): all 5 proofs landed in the blind arm, all 3 refutations in the guided arm; tier 1 produced only the two instance-closable Wedderburn hits; tier 3 produced everything else. Whether map evidence correlates with generalisation difficulty is a question for a future experiment, not a finding of this one.

## Claims ledger

| claim | tag | evidence |
|---|---|---|
| five specific statements are generalisations provable in the pin and absent from current mathlib master | machine-checked | pos004/011/013/014/016 .lean files; absence claims A3-009..013 |
| three specific weakened statements are false | machine-checked | pos024/027/037 counterexample files |
| the trivial-ring and Multiplicative-N witness-library rows directly produced refutations | machine-checked | pos027/037 files |
| division-ring forms of finite-field theorems close through Wedderburn | machine-checked | pos007/020/039 files |
| the experiment provides no evidence for map-guided advantage (p = 0.88) | no-null | b5_fisher.json; underpowered for small effects — must not be read as evidence of no advantage |
| pos13 ideal-twosided generalisation required a genuine one-sidedness repair, not verbatim transfer | machine-checked | pos013.lean |
| infinite-CRT, centerless-infinite-p-group, quaternion maximal-ideal, dual-numbers splitting-field, infinite-roots counterexamples exist mathematically | paper-only | fully specified in attempt-log notes; NOT machine-checked |
| verbatim-transfer proof texts can close goals that direct theorem application cannot (instance mismatch) | machine-checked | `lean/generalise_v3/agent/pos011.lean:pos011`, `lean/generalise_v3/agent/pos014.lean:pos014`, `lean/generalise_v3/agent/pos016.lean:pos016` |
| the v2/v3 wellformedness gate admits non-elaborating statements | machine-checked | pos17/pos29 harness compile diagnostics |
| the nilpotence probe Brief-10 failure was statement construction, not a decide malfunction | machine-checked | lean/minprobe.lean error output |

## Blind checks (Brief 3 Part F)

No API key check was performed in this session — recorded as required by the brief. If a key is present the checks should run in a future brief.

## Honest limitations

- 27/40 outcomes are `open`, and for several the correct answer is known mathematically (false statements with fully-specified counterexamples) but the Lean formalization exceeded the 8-minute windows. The window cap trades resolution rate for effort equality.
- Mechanical tier 2 never fired — the harness instantiation machinery is too weak for real witness shapes. The witness library value was as a menu, not as automation.
- pos13 overrun means effort was not perfectly equal across candidates; the sensitivity analysis covers it.
- The random frozen order clustered blind positions in the middle — immaterial for the completed run, but it demonstrates that any stopped-early analysis of a frozen order can be badly misleading.

## Final record

- Final commit before tagging: `9691f973e00eaeacdca71a7a7bed2b45966ca6af`
- Tags: `brief-11`, `brief-11-freeze-operators`, `brief-11-freeze-candidates`
- Full test suite: 176 passed, 1 skipped at the final commit
- Dataset upload: 12 files to cybercatcatcher/mapematics-data, MANIFEST updated
