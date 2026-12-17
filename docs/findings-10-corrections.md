# Findings-10 corrections note (Brief 11 A5)

Corrections to `docs/findings-10.md` required by the independent review of Brief 10
(`review/independent_scoring/brief-10-scoring-results.md`). findings-10 itself is never edited.

1. **The "quaternion rows carried over from Brief 9" sentence is false.** Brief 9 had no
   quaternion probes. The sentence is withdrawn; no quaternion rows exist in the v2 boundary
   table beyond what probe_batch1/2 contain.

2. **The matrix-nilpotence probe re-run.** The original text said "decide failed to evaluate
   the matrix product correctly", which is not a possible failure mode: `decide` either
   reduces or does not. The re-check (`lean/boundaries_v2/probe_nilpotence_recheck.lean`)
   establishes what actually happened — see the note appended at the bottom of this file
   once the re-check compiles. [updated below]

3. **"holds" rows relabelled.** Rows in the boundary table that said "holds" or
   "holds (witness)" on the strength of one example cannot establish a universal statement.
   They are relabelled **witness only** here: the kernel-absorption row
   (`zmod4_ideal_absorption` — this one IS a universal decide-verified statement over ZMod 4,
   so it stands as machine-checked content about ZMod 4, but it does not by itself answer
   the pair-level transfer question) and the idempotence/torsion witnesses. The pair-level
   "which kinds of statement transfer" question remains open for all pairs.

4. **Order bridges: no above-chance claim is supported.** The real count (99 families) is
   BELOW the label-permutation null (mean 557). Whether that null is misspecified is
   unresolved; until a correct null runs, findings-10's "order bridges are real and dense"
   is unsupported and is withdrawn. The correct statement: 99 order-involving
   correspondence families were detected, 98 of them by a single shape
   (`order_correspondence` firing on ≃o/↪o notation), with no evidence they exceed chance.

5. **Part B restated.** The B5 result is **uninformative** — 6 guided and 10 blind
   candidates really attempted, zero proofs, zero refutations — not a null. The
   effort-artifact conclusion about Brief 9 rests on the Brief 9 reanalysis alone, not on
   Brief 10 data. Also within Part B: the semiring-cancellation observation is a standard
   textbook fact (ℕ∪{∞} has no zero divisors and is not cancellative) and was reported as
   a "boundary" while still open, which Brief 10's own rule forbids; it is neither a
   finding nor a boundary, it is an explanation of why one proof does not transfer.

6. **A3-006 was false.** `sSup_atoms_le_eq` (Mathlib/Order/Atoms.lean:522, present in our
   own order extraction) is exactly the lemma the claim said was absent. Rescored as
   refuted in a new absence-claims record. The protocol's failure mode: search patterns
   anchored on the textbook phrasing ("join of atoms", "decomposition") instead of the
   mathlib phrasing.

7. **The trivial-ring "load-bearing" observation** is an operator-design note, not a
   mathematical finding.
