# Corrections to findings-10.md

Per Brief 11 A5. findings-10.md is frozen and not edited; the corrections live here.
Each item carries the claim-ledger tag the corrected statement would receive under the
Brief 11 A6 ledger rules.

## C1. The quaternion carryover sentence is false

findings-10.md says quaternion rows "carried over from Brief 9". Brief 9 ran no
quaternion probes; the quaternion analysis in findings-10 was new in Brief 10.
Corrected statement: no quaternion probes existed before Brief 10. [paper-only]

## C2. The matrix-nilpotence probe: what `decide` actually did

The Brief 10 text implied a `decide` evaluation problem ("evaluate incorrectly").
Re-running the probe in isolation (lean/minprobe.lean) shows the truth:

```
error: Tactic `decide` proved that the proposition
  ![![0, 1], ![0, 0]] * ![![0, 1], ![0, 0]] = 0
is false
```

`decide` did reduce the instance arithmetic and soundly refuted the proposition as
elaborated. Kernel reduction is sound: if `decide` proves a proposition false, the
elaborated statement is false. Since strict upper-triangular 2×2 matrices are
genuinely nilpotent, the elaborated term did not encode the intended arithmetic —
the failure is in the probe's statement construction (numeral or instance resolution
inside the matrix literal), not in `decide`. The `native_decide` path separately fails
with `cannot evaluate code because 'sorryAx' uses 'sorry'` — the matrix-multiplication
instance chain does not compile to executable code through that path.

Corrected statement: the nilpotent-matrix witness row is withdrawn as unverified.
No `decide` malfunction occurred; `decide` cannot "evaluate incorrectly". [machine-checked
for the error-message fact; the row itself is withdrawn, i.e. untested]

## C3. "Holds" rows that are single examples are witness-only

Every boundary-map row in findings-10 whose evidence is a single compiled example is a
witness, not a boundary result: the example shows the weakening does not hold vacuously
there, nothing more. They are relabelled accordingly here. [machine-checked as witnesses]

## C4. Order bridges do not exceed chance

The label-permutation null in Brief 10 Part D was inverted (null mean ~557 detections vs
99 real). No claim that order-bridge detections exceed chance is supported. The count of
99 families is a measurement, not an excess-over-null result; the null design itself was
misspecified for this quantity, so the correct tag is no-null. [no-null]

## C5. Part B is uninformative, not a null

The B5 comparison (guided 0/8 vs blind 1/12 non-trivial resolutions among attempted
candidates, Fisher p = 1.0) rests on 6 vs 10 real attempts — most of the 120 frozen
candidates were never reached (agent attempts stopped at position 16), the effort log
shows batch-written entries, and at least one easy refutation (position 10) was missed.
Corrected statement: Brief 10 Part B is uninformative — the experiment was too incomplete
and too unevenly executed to support either a null or a positive conclusion. The
"clean null" phrasing in findings-10 is withdrawn. [untested]

## C6. The semiring-cancellation observation

The observation that no-zero-divisors does not imply multiplicative cancellation in
mere semirings (subtraction unavailable) is a textbook-level structural fact, not a new
boundary result; it was not tested against a null and is tagged accordingly. [paper-only]
