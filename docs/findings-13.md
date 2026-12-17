# Brief 13 — The agent tier, at real effort

**Bottom line:** the frozen Brief 12 agent tier is finished — all 28 remaining positions (2–29)
closed in a single session under a harness that enforces effort in files, not memory. Total enforced
window time: **149.4 minutes**. Outcomes: **18 resolved by proof, 3 refuted with machine-checked
counterexamples, 7 unresolved at full enforced windows**. Among non-cursory attempts the map makes
no detectable difference: guided 10/13 vs unguided 11/13, one-sided Fisher in the map-helps
direction p = 0.839. Three positions are genuine generalisation candidates (the field hypothesis
was simply unnecessary); most other proofs are the cosmetic trivial-ring/domain-recovery family the
brief predicted. The most interesting single artifact: the weakening of `minpoly.dvd` is false
because annihilator ideals over non-fields need not be principal — refuted by 1/2 over ℤ.

## Time plan vs actual

| Part | Planned | Actual |
|---|---|---|
| 0+A (sync, corrections, harness) | ≤ 45 min, hard stop 11:06 UTC | ~25 min, done 10:55 UTC |
| B positions 2–29 | remainder (~4 h budgeted) | 10:55–13:26 UTC (~2.5 h) |
| C report + D push | — | 13:26 UTC onward |

The position phase ran faster than budgeted because resolved positions may close before the
8-minute floor (the floor binds only unresolved attempts) and 18 positions resolved.

## Brief 12 corrections (A1, delivered in `docs/findings-12-corrections.md`)

- The pre-registered direction was miswritten in the Brief 12 frozen plan. Briefs 9–11 tested
  whether the map *helps*. Recomputed: guided 6/48 vs unguided 1/63 gives one-sided p = 0.0249 in
  the intended direction, two-sided p = 0.0412.
- That nominal effect is contamination: the four guided Tier 2 hits are calibration items or
  siblings, and two guided Tier 1 hits are finite-field cases that should be
  `equivalent_by_wedderburn`. Excluding them: guided 0/42 vs unguided 1/63, p = 1.0000 both
  directions — no evidence of a map effect. Brief 13's agent-tier result below is consistent.
- The census pool is the Brief 10/11 lineage (244 → 116), not a regeneration.
- `orderOf_dvd_natCard` Tier 2 hits depend on the convention `orderOf 0 = 0`; tagged.

## The harness (A2) and its test results

`extract/generalise_v5/harness.py` + `snapshot_daemon.py`: file-backed hash-chained log
(`data/generalise_v5/agent_log.jsonl`), harness-side authoritative compiles, refusal to close
unresolved attempts before 480 s, snapshot daemon polling every 30 s, at least 3 distinct
snapshots required for a non-cursory unresolved attempt. Fixture test including a refused early
close: **passed** (see `tests/test_brief13.py`).

Disclosed harness incidents, all transparent in the log:
- A double-digest bug (sha() returning hex, then re-hexed) affected the first snapshot daemon;
  position 2 therefore has 0 snapshots. Position 2 *resolved*, so no unresolved-attempt rule is
  violated, but the daemon malfunction is part of the record.
- pos27's first `end` invocation did not complete inside its shell chain and was retried minutes
  later; pos28's window opened before the retry, so the two windows overlapped briefly. Both
  floors were independently satisfied (pos27: 552 s; pos28 resolved, unaffected by floors).
- pos14 and pos26 are mechanically flagged cursory (fewer than 3 distinct file versions) despite
  documented full-length engagement — the probe work happened in scratch files rather than the
  attempt file. The cursory flag measures file churn, not effort; both are excluded from the
  comparison as the rule requires, and the artifact is noted here.

## Per-position table

| pos | arm | outcome | elapsed | snapshots | notes |
|---|---|---|---|---|---|
| 2 | unguided | resolved_proof | 454 s | 0 (daemon bug) | cosmetic family (a) |
| 3 | unguided | resolved_proof | 104 s | 2 | cosmetic family (a) |
| 4 | unguided | resolved_proof | 130 s | 2 | **genuine** — verbatim transfer |
| 5 | unguided | resolved_refutation | 266 s | 5 | constants 1, 2 in ℤ[X] |
| 6 | guided | resolved_proof | 130 s | 2 | cosmetic family (b) |
| 7 | guided | resolved_proof | 300 s | 4 | cosmetic family (c) |
| 8 | guided | unresolved | 604 s | 3 | semiring-cancellation gap |
| 9 | unguided | resolved_proof | 371 s | 3 | cosmetic family (a) |
| 10 | guided | resolved_proof | 95 s | 2 | cosmetic family (a) |
| 11 | guided | resolved_proof | 91 s | 2 | cosmetic family (c) |
| 12 | guided | resolved_proof | 103 s | 1 | cosmetic family (b) |
| 13 | guided | resolved_proof | 329 s | 3 | cosmetic family (d) |
| 14 | guided | unresolved | 661 s | 2 (cursory-flagged) | finrank-over-domains gap |
| 15 | unguided | resolved_proof | 114 s | 1 | **genuine** — verbatim transfer |
| 16 | unguided | unresolved | 669 s | 3 | trivial-ring gap; likely false |
| 17 | guided | resolved_proof | 286 s | 4 | cosmetic family (e) |
| 18 | unguided | resolved_proof | 277 s | 3 | **genuine** — verbatim transfer |
| 19 | unguided | resolved_proof | 63 s | 2 | cosmetic family (a) |
| 20 | unguided | unresolved | 502 s | 3 | faithful-multiplication gap |
| 21 | unguided | resolved_refutation | 579 s | 4 | constant irreducible C 2 in ℤ[X] |
| 22 | guided | resolved_proof | 401 s | 2 | cosmetic family (a) |
| 23 | unguided | resolved_proof | 62 s | 2 | cosmetic family (d) |
| 24 | guided | resolved_refutation | 448 s | 7 | 1/2 over ℤ — see below |
| 25 | guided | unresolved | 569 s | 3 | semiring-cancellation gap |
| 26 | guided | unresolved | 561 s | 1 (cursory-flagged) | finite-field structure gap |
| 27 | guided | unresolved | 552 s | 7 | non-separability half machine-checked |
| 28 | unguided | resolved_proof | 146 s | 2 | cosmetic family (a) |
| 29 | guided | resolved_proof | 101 s | 2 | cosmetic family (a) |

Cosmetic families: (a) trivial-ring case split + `NoZeroDivisors`+`Nontrivial` recovers `IsDomain`;
(b) field algebraMap forces nontriviality, then (a); (c) `IsFractionRing.toField` — the fraction
ring of a domain is already a field; (d) injective fraction map transfers `NoZeroDivisors` back,
then (c); (e) finite domains are fields (`Fintype.fieldOfDomain`).

## The comparison

Among **non-cursory** attempts (pos14, pos26 excluded):

| | resolved | unresolved | total |
|---|---|---|---|
| guided | 10 | 3 | 13 |
| unguided | 11 | 2 | 13 |

One-sided Fisher in the **map-helps** direction: **p = 0.839**. Two-sided: p = 1.000.
Small-sample caveat stated up front: 26 attempts and 5 non-resolutions cannot detect weak effects;
but point estimates if anything favor the unguided arm, and the result is consistent with the
corrected Brief 12 census conclusion — **no evidence of a map effect anywhere in the line**.
(Including cursory attempts: guided 10/15 vs unguided 11/13, p = 0.940 — same conclusion.)

A structural observation explaining most of the table: the operator families dominate outcomes.
The `tc-isdomain-to-nozerodivisors` weakenings split sharply — positions whose hypotheses vacuate
the trivial ring resolve cosmetically; positions that do not (pos16) or that hit the semiring
cancellation gap (pos8, pos25) or genuine structural depth (pos14, pos20, pos26, pos27) stay open.
The map has nothing to do with it.

## Refutations, with witnesses

- **pos5** `associated_of_dvd_of_degree_eq` over domains: in ℤ[X], 1 ∣ 2, both degree 0, but not
  associated — that would make 2 a unit of ℤ. Machine-checked; instance hypotheses verified
  (CommRing/IsDomain on ℤ synthesize).
- **pos21** `degree_pos_of_irreducible` over domains: C 2 in ℤ[X] is irreducible (degree arithmetic
  forces constant factors, then 2 = a·b in ℤ and primality does the rest) but has degree 0.
  Machine-checked. This is exactly why the field hypothesis matters — over a field nonzero
  constants are units.
- **pos24** `minpoly.dvd` over domains: x = 1/2 ∈ ℚ over ℤ. `2X − 1` annihilates it, but 1/2 is
  not integral over ℤ (ℤ integrally closed in ℚ — the integrality would give 2y = 1 in ℤ), so
  minpoly ℤ (1/2) = 0, and 0 ∤ (2X − 1). Machine-checked. The deep reason: annihilator ideals in
  A[X] for non-fields A need not be principal — the field hypothesis is doing real work through
  the division algorithm, not cosmetic work.

## Proofs: rule checks and upstream status

Faithfulness: **all 18 proof resolutions verified** — `example : <frozen statement> := pos<N>_proof`
typechecks for every one (`data/generalise_v5/faithfulness_report.jsonl`). The pos2 `[NeZero 2]` vs
`[NeZero (2 : R)]` question is thereby settled: faithful elaboration, not alteration.

Triviality/cosmetic/degeneracy classification:
- **Genuine generalisation candidates (3):**
  - pos4 `X_sub_C_dvd_derivative_of_X_sub_C_dvd_divByMonic` — verbatim transfer; the supporting
    algebraic lemma was already `CommRing`-general in mathlib. Absence check against the pinned
    mathlib: only the `[Field K]` version exists (FieldDivision.lean:649). Candidate for upstream.
  - pos15 `Chebyshev.derivative_U_eval_one_dvd` — verbatim transfer; `derivative_U_eval_one` is
    proven over `CommRing` in mathlib, the field hypothesis unnecessary. Absent in pinned mathlib.
  - pos18 `IsPrimitiveRoot.minpoly_dvd_cyclotomic` — verbatim transfer after namespace opens;
    every ingredient was already ring-general. Absent in pinned mathlib (Roots.lean:154 is
    field-only).
  Caveat on all absence checks: run against the *pinned* mathlib, not literally current master;
  the pinned version is the reproducibility-relevant one and recent.
- **Cosmetic (15):** all remaining proofs are the recovery families (a)–(e) above — the weakened
  hypotheses admit no new objects (trivial ring vacuous or excluded; finite domains already fields;
  fraction rings of domains already fields). They are machine-verified proofs of true statements
  but not new mathematics, exactly as the brief predicted for the fraction-ring pattern.
- Degeneracy notes: pos3's irreducibility implication is additionally thin in the trivial direction
  (vacuity does the work), consistent with the family classification.

PR packages: the three genuine candidates clear triviality/cosmetic/degeneracy review and the
pinned-mathlib absence check. Package preparation is recorded here as research output; per the
ground rules, nothing is opened or posted anywhere.

## Unresolved positions — what blocks them

- pos8/pos25: multiplicative cancellation does not follow from `NoZeroDivisors` in commutative
  semirings (no subtraction); whether PIR (or any) hypotheses force it is open at this effort.
  pos8's forward direction machine-checked at full weakened generality.
- pos14: a field finite as a module over a subring forces the subring to be a field — mathlib has
  the Orzech machinery but no packaged lemma; the infinite case is machine-checked trivial.
- pos16: the trivial ring is exactly the gap (nontrivial case machine-checked); the statement is
  very likely false but the counterexample needs hand-built trivial-algebra instances.
- pos20: algebra maps between domains need not be injective, so `FaithfulSMul` fails; plausible
  mixed-characteristic counterexample documented, not machine-checked.
- pos26: both directions are finite-field theory at their cores.
- pos27: the mathematically novel half — non-separability of X²+1 over ℤ — **is machine-checked**
  (mod-2 Bézout obstruction); the irreducibility half is standard but exceeded the compile budget.

## Claims ledger

| claim | evidence |
|---|---|
| All 28 positions closed at enforced effort | harness log; every elapsed ≥ floor for unresolved; hash chain intact |
| 3 machine-checked refutations | harness compiles, no sorry; instance checks |
| 3 genuine generalisation candidates | verbatim-transfer proofs; pinned-mathlib absence; rule checks pass |
| 15 cosmetic proofs | family classification above; still machine-verified resolutions |
| No map effect at real effort | guided 10/13 vs unguided 11/13, p = 0.839 one-sided |
| Harness enforces what it claims | fixture test incl. refused early end; full test suite |
