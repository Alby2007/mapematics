# Release candidate (refreshed at Brief 113, state at Brief 113)

A factual record of the state that the tag `brief-110` freezes, written for Alby. It asserts only
what `check.sh` checks, or what the commands in §2 print. It supersedes the Brief 92 version, which
described the tag `brief-92`. **Nothing in this file has been posted, and nothing will be posted
from it.** What is released, and where, is Alby's decision.

## 0. Which results are conditional, in one paragraph

There is **one unconditional headline** (Theorem 41, §2.1) and **one conditional headline**
(Theorem 42, §2.2). The conditional one now assumes `wellFactorableWeights_obligation (29/50)`, H₂, the weights form of the hypothesis (Brief 113), which is implied by the corrected `wellFactorableLevelBounded_obligation (29/50)` of Brief 112, so H₂ is the weaker premise; it is open and no published theorem covers it (the fixed-class level is 4/7 < 29/50); its predecessor `wellFactorableLevel_obligation (29/50)` is refuted (`wellFactorableLevel_obligation_false`) and its theorems are vacuous.
[Brief 112: the corrected H is open at 29/50 and true at every level at most 1/2. Brief 113: the same holds for H₂.] H is **open** in the intended sense (no proof is known to us, and none for the residue class of
2p + 1), and, separately, **H as written in Lean and in the paper v58 is false for every θ** because
its quantifier over ε is unrestricted (`docs/corrections.md`, 2026-12-27; §5 below). Until a
corrected statement is adopted, every theorem with H as a premise is vacuously true, and Theorem 42
should not be read as a conditional result with content. Nothing here is evidence toward the Sophie
Germain conjecture.

## 1. What is frozen

- **Commit.** The commit tagged `brief-110` (`git rev-parse brief-110^{commit}`), at `978dd8e`. The
  tag is pushed. Brief 111 (this refresh) changes records, the fidelity map and no Lean theorem; its
  local tag `brief-111` is not pushed.
- **Lean.** `leanprover/lean4:v4.36.0` (`lean/lean-toolchain`).
- **mathlib.** Revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lean/lake-manifest.json`),
  obtained as a prebuilt cache, never built from source.

## 2. The headlines

These lines were produced fresh by a scratch file under the gitignored `tmp/`, which imports
`PsiQ2.SanityChen311` and runs `#check` and `#print axioms`. The output is verbatim (shortened
only by the elided `PsiQ2.` prefixes that Lean prints itself).

### 2.1 Unconditional: Theorem 41, with no hypothesis

```
exists_prime_almostPrime_two_mul_add_one : ∀ (P₀ : ℕ), ∃ p, P₀ < p ∧ Nat.Prime p ∧ IsAlmostPrime 2 (2 * p + 1)
'PsiQ2.exists_prime_almostPrime_two_mul_add_one' depends on axioms: [propext, Classical.choice, Quot.sound]
ChenCount1396.chenCount1396_lower : ∃ X₀,
  ∀ X ≥ X₀,
    MertensTwoSided.vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * ↑X / Real.log ↑X ^ 2 ≤
      ↑(Finset.card
          ({p ∈ Finset.Ioc X (2 * X) |
            Nat.Prime p ∧ IsAlmostPrime 2 (2 * p + 1) ∧ ∀ (r : ℕ), Nat.Prime r → r ∣ 2 * p + 1 → ↑X ^ (13 / 96) ≤ ↑r}))
'PsiQ2.ChenCount1396.chenCount1396_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Declarations (paper Theorem 41): `siegelWalfisz_proved`, `exists_prime_almostPrime_two_mul_add_one`,
`infinite_prime_almostPrime_two_mul_add_one`, `chenCount1396_lower`, `chenCount1396_lower_omega`
(the count with every prime factor at least X^{13/96}, the second with the multiplicity written
out). The count has the explicit constant K = vConst·2e^γ/1600, about 3.6 × 10⁻⁸, and an
ineffective threshold X₀ (the proof rests on Siegel's theorem). Weaker counts follow by the chain
`chenCount1396_chain`.

*Brief 116 addition (not part of the state frozen at `brief-110`; the paper has not been updated).*
Two further unconditional counts, in new files, with no hypothesis and only the standard three axioms:
`chenCount1394_lower` (every prime factor of `2p + 1` at least `X^{13/94}`, at Theorem 41's constant
`K`) and `chenCount748_lower` (at least `X^{7/48}`, at the smaller constant `(21/100)·K`). Both have
ineffective thresholds. Theorem 41 itself, `chenCount1396_lower`, is unchanged (notes §71).

### 2.2 Conditional: Theorem 42, on one named premise

```
ChenCount311.chenCount311_lower_of : wellFactorableLevel_obligation (29 / 50) →
  ∃ X₀,
    ∀ X ≥ X₀,
      MertensTwoSided.vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * ↑X / Real.log ↑X ^ 2 ≤
        ↑(Finset.card
            ({p ∈ Finset.Ioc X (2 * X) |
              Nat.Prime p ∧ IsAlmostPrime 2 (2 * p + 1) ∧ ∀ (r : ℕ), Nat.Prime r → r ∣ 2 * p + 1 → ↑X ^ (3 / 11) ≤ ↑r}))
'PsiQ2.ChenCount311.chenCount311_lower_of' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Declarations (paper Theorem 42): `chenCount311_lower_of`, `chenCount311_lower_of_omega`, over
`iwaniecSieve_lower` and `chenMainGenWF_lower`. **The one open premise is
`wellFactorableLevel_obligation (29/50)`** (H); the baseline lists it as the only premise of both
statements. The unconditional exponent is 13/96, not 3/11. The audit records that H, as stated, is
false for every θ (§5), so the theorem is currently vacuous.

## 3. The gate

Recorded from `bash PsiQ2/check.sh`, run from `lean/` at the freeze of Brief 110 (commit
`978dd8e`):

| check | result |
|---|---|
| exit status | 0 (`CHECK_EXIT:0`); last line "PsiQ2 integrity checks passed" |
| forbidden artifacts (`sorry`, `admit`, `axiom`, `native_decide`, …) | none |
| frozen-statement fingerprint | 6975 entries, all earlier entries unchanged |
| obligation audit baseline | 620 headline theorems, no difference from `OBLIGATIONS_baseline.txt` |
| documentation links | 0 broken |
| records, endpoint map | 36 registry entries, 0 disagreements; 42 endpoints, up to date |
| fidelity catalogue | up to date (54 items at Brief 110; 56 items from Brief 111, which adds Theorem 42 and Hypothesis (WF<sub>θ</sub>)) |

## 4. The paper

The paper in the working tree at Brief 111 is v58 (`paper/Sophie Germain primes and the arithmetic
input.md`, with its generated `.docx`), which adds the numbered Theorem 42 and Hypothesis
(WF<sub>θ</sub>). Findings for the reviewer are in `docs/corrections.md` (2026-12-27) and
`docs/fidelity_audit.md` §7; the paper is not edited by the builder.

## 5. Open obligations (`status=open` in the baseline)

| name | what it is | does anything depend on it |
|---|---|---|
| `wellFactorableLevel_obligation` | H: bilinear level of distribution x^θ for {2p + 1} in Iwaniec's form; open for the intended statement, and **false for every θ as written** (ε unrestricted) | yes: the premise of `chenCount311_lower_of`, `_omega`, `chenMainGenWF_lower`, `chenMain311WF_lower`, `chenCount311_lower_of_margin` |
| `largeSieve_obligation` | the additive large sieve at the classical constant N + Q² | no: stronger than the proved πN + Q² form that every consumer uses |
| `bilinearDistribution_obligation` | Harper's Proposition 7.4 shape | no: the project took the chapter-26 route to Bombieri–Vinogradov |
| `typeIICharacterSum_obligation` | Theorem 26.6 with the bracket misread; superseded by the proved corrected form | no: only an implication to the corrected form |
| `RestrictionAwareSmallConductorInput` | a predicate on any sequence, not a claim | no: its one instance is reduced to Siegel–Walfisz |
| `SGDyadic` | positive lower density of Sophie Germain primes in dyadic intervals | only conditional statements about Sophie Germain primes |
| `Thm9Statement` | Herzog–Longobardi–Maj, Theorem 9 (ψ′(G) ≤ f(q)) | only `main_conditional` and `main_conditional_with_lemma24` |
| `chenL3MissingSpan` | an open Chen-route lemma | only the older conditional Chen endpoints, since superseded by Theorem 41 |

`siegelWalfisz_obligation` and `linearSieve_obligation` are **proved** (Theorem 41 and Theorem 40),
not open. The register with every status is `docs/STATUS.md` §3.

## 6. Limitations, in plain words

- **The unconditional result is known.** It is the case (a, b, c) = (2, 1, 1) of
  Friedlander–Iwaniec's linear-form Chen theorem, *Opera de Cribro*, Theorem 25.11, as reproduced
  by Garcia–Luca–Shi–Udell, J. Number Theory 208 (2020), Theorem 6, assuming its "at most two prime
  factors" counts with multiplicity (`docs/fidelity_audit.md` §3.1.1). The project's contribution is
  the formalisation. The published size condition is t^{3/11}; the unconditional formal count has
  X^{13/96}.
- **The constants are ineffective** (Siegel's theorem), so no numerical threshold for p follows.
- **The conditional count is not unconditional**, and, as written, is vacuous (§0, §5).
- **The Sophie Germain conjecture remains open.** Nothing here concerns primes p for which 2p + 1
  is itself prime. Every π_SG endpoint in the project is an upper bound.

## 7. Reproduction from a fresh clone

Requirements: elan (installs the toolchain named in `lean/lean-toolchain`); Git Bash or another
POSIX shell (on Windows); `python3` on PATH; network access for the mathlib cache.

```
git clone https://github.com/Alby2007/mapematics.git
cd mapematics
git checkout brief-110       # pushed; brief-111 is local until Alby pushes it
cd lean
lake exe cache get           # prebuilt mathlib; never build mathlib from source
lake build
bash PsiQ2/check.sh; echo CHECK_EXIT:$?   # expect "PsiQ2 integrity checks passed", then CHECK_EXIT:0
```

Expected time: a full `lake build` in a fresh clone took about 18 minutes at Brief 92 (the project has
grown since, and the figure was not re-measured); `lake exe cache get` adds the download time; on an
already-built tree `check.sh` takes roughly 10 minutes at Brief 110. If `lake build` stops with
"failed to read file" errors on mathlib `.olean` files that exist, run it again.

**Small machines (Brief 117).** The two grid modules of Brief 116, `SwitchedGrid1394` and
`SwitchedGrid748`, need a peak working set of about 6 GB each when compiled alone (about 3.2 GB of it
is the mapped mathlib `.olean` files every module loads), and plain `lake build` can run out of
memory on an 8 GB machine. Lake 5.0.0 (the pinned version) has no option to limit parallel builds, so
use `bash tools/build_lowmem.sh` from the repository root instead of `lake build`: it builds those
two modules alone, one after the other, then everything else. Measured on a 12-thread, 31 GB
machine: 149 s and 142 s for the two grid modules, 1,006 s for the rest, about 40 minutes for a
complete build of the project's own modules from an empty project build directory (mathlib's cache
untouched). The README ("Building on a small machine") has the memory table and the notes.

## 8. Tags

`brief-63` to `brief-110` are pushed to `origin` (checked with `git ls-remote origin`). `brief-111`
is created locally at the end of Brief 111 and is not pushed.
