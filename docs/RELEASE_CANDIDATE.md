# Release candidate (refreshed at Brief 117, state at Brief 116)

A factual record of the state that the tag `brief-116` freezes, written for Alby. It asserts only
what `check.sh` checks, or what the commands in §2 print. It supersedes the Brief 113 version, which
described the tag `brief-110` and, for Theorem 42, the refuted hypothesis H. **Nothing in this file
has been posted, and nothing will be posted from it.** What is released, and where, is Alby's
decision.

## 0. Which results are conditional, in one paragraph

**Unconditional** (no hypothesis, only `propext`, `Classical.choice`, `Quot.sound`; thresholds
ineffective, since the proof rests on Siegel's theorem): Theorem 41 at **X^{13/94} with constant
K** (`chenCount1394_lower`), the **X^{7/48} count with the smaller constant (21/100)·K**
(`chenCount748_lower`), and the earlier forms at 13/96, 1/8, 1/10 (`chenCount1396_lower`,
`chenCount8_lower`, `chenCount_lower`), each implied by the one above it in the chain; the Brief 90
infinitude endpoint; Siegel–Walfisz and the linear sieve as theorems. **Conditional**: Theorem 42,
the count with every prime factor at least X^{3/11}, on one open premise,
`wellFactorableWeights_obligation (29/50)` (H₂, Brief 113), which no published theorem is known to us
to cover for the residue class of 2p + 1 (notes §68). Two superseded forms are kept and marked:
H₁, `wellFactorableLevelBounded_obligation` (Brief 112; H₂ follows from it), and the original H,
`wellFactorableLevel_obligation`, which is **false for every θ as written** because its quantifier
over ε is unrestricted (`wellFactorableLevel_obligation_false`, `docs/corrections.md`, 2026-12-27);
`chenCount311_lower_of`, which takes H, is vacuously true and is listed as superseded. The
unconditional exponent is 13/94, not 3/11. Nothing here is evidence toward the Sophie Germain
conjecture.

## 1. What is frozen

- **Commit.** The commit tagged `brief-116` (`git rev-parse brief-116^{commit}`), at `0dccda4`; the
  tag is pushed. Brief 117 (this refresh) changes records, the fidelity map and a build script and no
  Lean file; its local tag `brief-117` is not pushed.
- **Lean.** `leanprover/lean4:v4.36.0` (`lean/lean-toolchain`).
- **mathlib.** Revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`lean/lake-manifest.json`),
  obtained as a prebuilt cache, never built from source.

## 2. The headlines

These lines were produced fresh by a scratch file under the gitignored `tmp/`, which imports
`PsiQ2.SanityChen116`, `PsiQ2.SophieGermain.LowerBound.ChenCount311WF` and
`PsiQ2.SophieGermain.LowerBound.ChenCount311Bounded` and runs `#check` and `#print axioms`. The
output is verbatim (shortened only by the elided `PsiQ2.` prefixes that Lean prints itself).

### 2.1 Unconditional: Theorem 41, with no hypothesis

```
ChenCount1394.chenCount1394_lower : ∃ X₀,
  ∀ X ≥ X₀,
    MertensTwoSided.vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * ↑X / Real.log ↑X ^ 2 ≤
      ↑{p ∈ Finset.Ioc X (2 * X) |
            Nat.Prime p ∧
              IsAlmostPrime 2 (2 * p + 1) ∧ ∀ (r : ℕ), Nat.Prime r → r ∣ 2 * p + 1 → ↑X ^ (13 / 94) ≤ ↑r}.card
'PsiQ2.ChenCount1394.chenCount1394_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
ChenCount748.chenCount748_lower : ∃ X₀,
  ∀ X ≥ X₀,
    21 / 100 * (MertensTwoSided.vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600) * ↑X / Real.log ↑X ^ 2 ≤
      ↑{p ∈ Finset.Ioc X (2 * X) |
            Nat.Prime p ∧
              IsAlmostPrime 2 (2 * p + 1) ∧ ∀ (r : ℕ), Nat.Prime r → r ∣ 2 * p + 1 → ↑X ^ (7 / 48) ≤ ↑r}.card
'PsiQ2.ChenCount748.chenCount748_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Declarations (paper Theorem 41, v62): `siegelWalfisz_proved`,
`exists_prime_almostPrime_two_mul_add_one`, `infinite_prime_almostPrime_two_mul_add_one`,
`chenCount1394_lower`, `chenCount1394_lower_omega` (the count with every prime factor at least
X^{13/94}, the second with the multiplicity written out). The count has the explicit constant
K = vConst·2e^γ/1600, about 3.6 × 10⁻⁸, and an ineffective threshold X₀. The X^{7/48} count
(`chenCount748_lower`, `_omega`) has the **smaller** constant (21/100)·K: it trades constant for
exponent and is not a count at constant K; the paper mentions it in the remark after Theorem 41. The
earlier counts follow by the chains `chenCount1394_le_chenCount1396`, `chenCount1396_chain`,
`chenCount748_le_chenCount1394` (notes §71).

### 2.2 Conditional: Theorem 42, on one named premise

```
ChenCount311WF.chenCount311_lower_of_wf : wellFactorableWeights_obligation (29 / 50) →
  ∃ X₀,
    ∀ X ≥ X₀,
      MertensTwoSided.vConst * (2 * Real.exp Real.eulerMascheroniConstant) / 1600 * ↑X / Real.log ↑X ^ 2 ≤
        ↑{p ∈ Finset.Ioc X (2 * X) |
              Nat.Prime p ∧
                IsAlmostPrime 2 (2 * p + 1) ∧ ∀ (r : ℕ), Nat.Prime r → r ∣ 2 * p + 1 → ↑X ^ (3 / 11) ≤ ↑r}.card
'PsiQ2.ChenCount311WF.chenCount311_lower_of_wf' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Declarations (paper Theorem 42): `chenCount311_lower_of_wf`, `chenCount311_lower_of_wf_omega`, over
`iwaniecSieve_lower` and `chenMainGenWFW_lower`. **The one open premise is
`wellFactorableWeights_obligation (29/50)`** (H₂); the baseline lists it as the only premise of both
statements, and the status of H₂ is "reduced" (it follows from H₁ and holds at every level at most 1/2;
that records the reduction and the side condition, not a proof at 29/50). The superseded forms
`chenCount311_lower_of_bounded` (premise H₁, valid under a stronger premise) and
`chenCount311_lower_of` (premise H, refuted) stay in the library, frozen. The unconditional exponent
is 13/94, not 3/11.

The dependency audit of these headlines, and a check of every place the `3/11` count is described,
is in `docs/release_audit.md` (Brief 118).

## 3. The gate

Recorded from `bash PsiQ2/check.sh`, run from `lean/` at the freeze of Brief 116 (commit
`0dccda4`); Brief 117 changes no Lean file, no fingerprint and no baseline, and its freeze gate is
recorded in the Brief 117 commit message:

| check | result |
|---|---|
| exit status | 0 (`CHECK_EXIT:0`); last line "PsiQ2 integrity checks passed" |
| forbidden artifacts (`sorry`, `admit`, `axiom`, `native_decide`, …) | none |
| frozen-statement fingerprint | 7663 entries, all 7014 earlier entries unchanged |
| obligation audit baseline | 661 headline lines (Brief 116 added 26, additions only), no difference from `OBLIGATIONS_baseline.txt` |
| documentation links | 0 broken |
| records, endpoint map | 38 registry entries, 0 disagreements; 46 endpoints, up to date |
| fidelity catalogue | up to date (56 items), Theorem 41 mapped to `chenCount1394_lower` against paper v62 |

## 4. The paper

The paper in the working tree at Brief 117 is v62 (`paper/Sophie Germain primes and the arithmetic
input.md`, with its generated `.docx`), which states Theorem 41 at X^{13/94} with constant K and
mentions the X^{7/48} count with constant 21K/100 in the remark after it; the fidelity audit
(`docs/fidelity_audit.md`) finds every occurrence of 13/96, 13/94 and 7/48 in it exact against the
Lean. The paper is not edited by the builder.

## 5. Open obligations (`status=open` in the baseline, plus H₁ and H₂, which the baseline marks "reduced" but which are open in substance)

| name | what it is | does anything depend on it |
|---|---|---|
| `wellFactorableLevel_obligation` | H: the original hypothesis; **refuted as encoded** (`wellFactorableLevel_obligation_false`: false for every θ, take ε = \|θ\| + 1); kept frozen, status "open" in the baseline | only the superseded, vacuous `chenCount311_lower_of` |
| `wellFactorableLevelBounded_obligation` | H₁, the corrected H (ε < θ added); open at 29/50, true at every level at most 1/2 (status "reduced") | `chenCount311_lower_of_bounded`, under this stronger premise |
| `wellFactorableWeights_obligation` | **H₂**, the well-factorable-weights form (Brief 113); open at 29/50, true at every level at most 1/2, implied by H₁ (status "reduced") | yes: the one premise of Theorem 42, `chenCount311_lower_of_wf` |
| `largeSieve_obligation` | the additive large sieve at the classical constant N + Q² | no: stronger than the proved πN + Q² form that every consumer uses |
| `bilinearDistribution_obligation` | Harper's Proposition 7.4 shape | no: the project took the chapter-26 route to Bombieri–Vinogradov |
| `typeIICharacterSum_obligation` | Theorem 26.6 with the bracket misread; superseded by the proved corrected form | no: only an implication to the corrected form |
| `RestrictionAwareSmallConductorInput` | a predicate on any sequence, not a claim | no: its one instance is reduced to Siegel–Walfisz |
| `SGDyadic` | positive lower density of Sophie Germain primes in dyadic intervals | only conditional statements about Sophie Germain primes |
| `Thm9Statement` | Herzog–Longobardi–Maj, Theorem 9 (ψ′(G) ≤ f(q)) | only `main_conditional` and `main_conditional_with_lemma24` |
| `chenL3MissingSpan` | an open Chen-route lemma | only the older conditional Chen endpoints, since superseded by Theorem 41 |

`siegelWalfisz_obligation` and `linearSieve_obligation` are **proved** (Brief 90 and Brief 82), not open. The register with every status is `docs/STATUS.md` §3.

## 6. Limitations, in plain words

- **The unconditional result is known.** It is the case (a, b, c) = (2, 1, 1) of
  Friedlander–Iwaniec's linear-form Chen theorem, *Opera de Cribro*, Theorem 25.11, as reproduced
  by Garcia–Luca–Shi–Udell, J. Number Theory 208 (2020), Theorem 6, assuming its "at most two prime
  factors" counts with multiplicity (`docs/fidelity_audit.md` §3.1.1). The project's contribution is
  the formalisation. The published size condition is t^{3/11}; the unconditional formal count has
  X^{13/94} (and X^{7/48} at a constant 21/100 as large).
- **The constants are ineffective** (Siegel's theorem), so no numerical threshold for p follows.
- **The conditional count (Theorem 42) is not unconditional.** Its premise H₂ is open at 29/50 and is not
  known to us to be covered by any published theorem; the older forms on H are vacuous (§0, §5).
- **The Sophie Germain conjecture remains open.** Nothing here concerns primes p for which 2p + 1
  is itself prime. Every π_SG endpoint in the project is an upper bound.

## 7. Reproduction from a fresh clone

Requirements: elan (installs the toolchain named in `lean/lean-toolchain`); Git Bash or another
POSIX shell (on Windows); `python3` on PATH; network access for the mathlib cache.

```
git clone https://github.com/Alby2007/mapematics.git
cd mapematics
git checkout brief-116       # pushed; brief-117 is local until Alby pushes it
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

`brief-63` to `brief-116` are pushed to `origin` (checked with `git ls-remote origin`). `brief-117` is
created locally at the end of Brief 117 and is not pushed.
