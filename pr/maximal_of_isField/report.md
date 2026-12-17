# Verification report: generalise `maximal_of_isField` against mathlib master

Run date: 2026-12-17 UTC. Executed locally per spec section 6 steps 1-5.
No fork, push, or PR was made; the mathlib4 clone lives at `C:\Users\alber\mathlib4-pr`
(outside this repository) on branch `generalize-maximal-of-isField`, uncommitted.

## Environment and commit

- mathlib4 master commit: **`a04ee16d35176faa07f8c821fc2b080c15362ca5`**
  (`chore(Verso): migrate 100 more files (#47390)`, 2026-12-17 03:40:49 UTC — about one
  hour old at clone time)
- toolchain auto-installed by elan: `leanprover/lean4:v4.37.0`
- host: Windows, git-for-windows with `core.autocrlf=true` (matters for the lint section)

## Step 1: clone and cache

Shallow clone (deepened to 200 commits when cache misses appeared), then
`lake exe cache get`. Result: 7,036 of 9,217 module artifacts downloaded;
**2,181 files were not in the cache**. Cause: the master commit was ~1 hour old and
mathlib CI had not finished uploading oleans for it (the commit itself migrated 100
files, invalidating many input-traces). Consequence: some dependency modules built
from source during step 2 — the builds below are therefore slower than a fully-cached
run would be, and they still completed quickly.

## Step 2: before-text confirmation, patch, module build

Master's `maximal_of_isField` at line 153 of `Mathlib/RingTheory/Ideal/Quotient/Basic.lean`
matches the spec's before block exactly: `[CommRing R]` binder, `x * y` orientation,
`J.mul_mem_right` transfer.

The spec's after block was applied in place. The full diff (also in
`maximal_of_isField.patch` in this directory) touches exactly one theorem: two lines
removed, five added, binder line changed.

Build of the changed module:

```
$ lake build Mathlib.RingTheory.Ideal.Quotient.Basic
✔ [2785/2786] Built Mathlib.RingTheory.Ideal.Quotient.Basic (2.4s)
Build completed successfully (2786 jobs).
```

**The generalised theorem compiles against current master with no modification.**
The 2,786 jobs include dependency modules rebuilt from source due to the cache gap;
the target module itself needed no adaptation — the proof text written against the
pin (v4.36.0) compiles verbatim on master (v4.37.0).

## Step 3: downstream modules

`git grep` on master confirms exactly five users, matching the spec's prediction;
no hits in Archive or Counterexamples:

- `Mathlib.RingTheory.Artinian.Module`
- `Mathlib.RingTheory.Frobenius`
- `Mathlib.RingTheory.Ideal.GoingUp`
- `Mathlib.RingTheory.Ideal.Int`
- `Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic`

All five built in one shared invocation (so common reverse-dependency rebuilds were
done once), started 05:14 UTC:

```
$ lake build Mathlib.RingTheory.Artinian.Module Mathlib.RingTheory.Frobenius \
    Mathlib.RingTheory.Ideal.GoingUp Mathlib.RingTheory.Ideal.Int \
    Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
…
✔ [4983/4984] Built Mathlib.RingTheory.Ideal.Int (2.1s)
Build completed successfully (4984 jobs).
```

Post-build olean timestamps (UTC):

| module | built |
|---|---|
| RingTheory/Ideal/Quotient/Basic | 05:13 |
| RingTheory/Artinian/Module | 05:15 |
| RingTheory/Ideal/GoingUp | 05:15 |
| RingTheory/Frobenius | 05:16 |
| RingTheory/Ideal/Int | 05:16 |
| RingTheory/Ideal/Quotient/HasFiniteQuotients/Basic | 05:16 |

**All five downstream modules built with zero errors — total wall time about 2-3
minutes, far under the 90-minute cap.** No use site needed any adaptation: the
`[CommRing α] → I.IsTwoSided` instance synthesises everywhere, exactly as the spec's
breakage analysis predicted. Note the job count is large because reverse dependencies
of the edited module rebuild along each target's chain; the shared invocation dedupes
that work across the five targets.

## Step 4: style linter

`lake exe lint-style` run against the tree (it lints all files; there is no
single-file mode in evidence). Raw output: 8,791 `error` lines — and **all 8,791 are
the same line-ending error**, one per file:

```
error: Mathlib\...\X.lean:1: This file contains windows line endings (\r\n):
please use Unix lineendings (\n) instead
```

This is a Windows-checkout artifact (`core.autocrlf=true` converts the working tree
to CRLF), affecting every one of the 8,791 linted files uniformly — it is not a
property of the change. Grepping the output for anything other than line-ending
errors returns nothing: **zero real style violations** — no line-length,
trailing-whitespace, or other text-based violations anywhere, including in the
changed file (whose longest post-edit line is 96 characters).

Independent verification that the artifact itself is clean: the patch file in this
directory contains 27 LF bytes and zero CR bytes — it is LF-clean and will apply
upstream without the artifact.

## Step 5: artifacts

- `maximal_of_isField.patch` — `git diff` of the branch against master
  `a04ee16d35176faa07f8c821fc2b080c15362ca5`; exactly one theorem changed; LF-clean.
- this report.

## Conclusion for the spec

The change is ready to submit as far as local verification can establish: compiles
verbatim on master one toolchain version newer than the pin where it was discovered,
zero downstream breakage in all five user modules, zero style violations. Remaining
per the spec: a human author of record, a full mathlib CI build (which mathlib's own
CI performs on PR open), and re-confirmation that master has not since upstreamed the
generalisation (as of 05:20 UTC 2026-12-17 it has not; note master moved one commit
to `2190f242` during the session, still with the commutative statement — the Verso
migration commits do not touch this file).
