# Release audit (Brief 118)

An audit of what the release candidate (`docs/RELEASE_CANDIDATE.md`) says against what the Lean proves, at
the state of tag `brief-117`. No Lean file, fingerprint or baseline entry is changed by it, and nothing
here is evidence toward the Sophie Germain conjecture. The paper is read, not edited.

## 1. Dependencies of the headlines, from Lean

Produced by the scratch metaprogram in §4 (not library code), run from `lean/` with
`lake env lean ../tmp/b118/deps.lean`. For each headline: `#print axioms`, the binder premises of its
type, and every named hypothesis (a name in the baseline's `HYP` lines, or any constant whose name ends
in `_obligation`) reachable from its type or its proof term, with the status the baseline gives that
hypothesis. The last column is the baseline's own closure line (`HEADLINE_CLOSURE`, from
`scripts/obligation_audit.lean`), which classifies each reachable hypothesis as *assumed* (a premise the
theorem does not discharge) or *proved* (discharged inside the proof term).

| headline | axioms | binder premises | named hypotheses reachable (baseline status) | closure: assumed |
|---|---|---|---|---|
| `chenCount1394_lower` | `propext`, `Classical.choice`, `Quot.sound` | none | `siegelWalfisz_obligation` (proved), `linearSieve_obligation` (proved), `switchedDistributionGen_obligation` (proved), `corollary13_4_obligation`, `smallConductorInput_obligation`, `theorem13_2_obligation`, `primeInputForThm13_2`, `pntLogPowerError` (each "reduced") | `[]` |
| `chenCount1394_lower_omega` | same | none | same eight | `[]` |
| `chenCount748_lower` | same | none | same eight | `[]` |
| `chenCount748_lower_omega` | same | none | same eight | `[]` |
| `chenCount1396_lower` | same | none | same eight | `[]` |
| `siegelWalfisz_proved` | same | none | `siegelWalfisz_obligation` (proved), as its own type | `[]` |
| `exists_prime_almostPrime_two_mul_add_one` | same | `P₀ : ℕ` only | the same chain, with `switchedDistribution_obligation` (reduced) | `[]` |
| `chenCount311_lower_of_wf`, `_omega` | same | exactly `wellFactorableWeights_obligation (29 / 50)` | that premise (reduced), `siegelWalfisz_obligation`, `linearSieve_obligation`, `switchedDistributionGen_obligation` (proved) | `[wellFactorableWeights_obligation]` |
| `chenCount311_lower_of_bounded` (superseded) | same | exactly `wellFactorableLevelBounded_obligation (29 / 50)` | that premise (reduced) and the same three proved ones | `[wellFactorableLevelBounded_obligation]` |
| `chenCount311_lower_of` (superseded, vacuous) | same | exactly `wellFactorableLevel_obligation (29 / 50)` | that premise (**open**, refuted as encoded) and the same three | `[wellFactorableLevel_obligation]` |

**Verdicts.**

- *No unconditional headline has a premise*, and none has an assumed hypothesis. The only premises of the
  3/11 headlines are exactly the one named.
- **A difference from the expected shape, recorded rather than smoothed over.** The brief expected every
  hypothesis an unconditional headline references to read `proved` in the baseline. Five read "reduced":
  `corollary13_4_obligation`, `smallConductorInput_obligation`, `theorem13_2_obligation`,
  `primeInputForThm13_2`, `pntLogPowerError`. The baseline's per-hypothesis status is global: "reduced"
  means every theorem concluding it has premises (here the implications of Briefs 66, 67, 69 and 70, for
  example `corollary13_4_of_theorem13_2 : theorem13_2_obligation → siegelWalfisz_obligation → …`). Inside
  each unconditional headline's proof term those premises are supplied by theorems with none, ending in
  `siegelWalfisz_proved`, and the closure line says so: `assumed = []` and all eight listed under
  `proved`. None is *open*, none is an assumed premise, so the stop rule of the brief does not apply. A
  reader should read "reduced" as "not asserted outright anywhere, only as a step", and the closure line as
  the statement that matters for a headline.
- The only "open" hypothesis any headline references is `wellFactorableLevel_obligation`, and only the
  superseded `chenCount311_lower_of`, which takes it as a premise and is vacuous as stated.

## 2. Where the headlines are described

Method: every sentence mentioning `3/11` (also `3 / 11`) in `README.md`, `docs/STATUS.md`,
`docs/RELEASE_CANDIDATE.md`, `docs/ENDPOINTS.md`, the paper v62, and the notes §§68–72 was extracted and
checked for a conditional marker in the same sentence or the one it belongs to; every unmarked sentence
was read in context. Counts: README 22 sentence-level mentions, STATUS 17, release candidate 5, endpoint
map 3, paper 11, notes §§68–72 26.

| place | mentions of `3/11` | verdict |
|---|---|---|
| `README.md` | 22 | Every claim of a count at `X^{3/11}` (Brief 110, 112, 113 entries) is marked conditional, with the premise named. The remaining mentions are the literature's `t^{3/11}`, "cannot reach `3/11`", or what the `3/11` argument needs (Briefs 96, 104, 114): none claims a count. **Exact.** |
| `docs/STATUS.md` | 17 | Same split. One entry (Brief 110) said "the unconditional exponent is `13/96`" and did not say that its premise `H` was refuted in Brief 112: **fixed** (it now says `13/94` from Brief 116 and that `H` is refuted as encoded, so the theorem is vacuous as stated). |
| `docs/RELEASE_CANDIDATE.md` | 5 | The verbatim `#check` of `chenCount311_lower_of_wf` shows its premise in the line above; the prose names `H₂` and its openness each time. **Exact.** |
| `docs/ENDPOINTS.md` | 3 | The `chenCount311_lower_of` entry states the count and, in the same passage, that it is conditional on the open `H` and then that `H` is refuted so the theorem is vacuous. The rest are "cannot reach". **Exact.** |
| `lean/PsiQ2/ARCHITECTURE.md` | 4 entries listing `wellFactorableLevel_obligation` | Described as "open" or as a premise without saying it was refuted in Brief 112: **fixed** (each now says refuted as encoded; the `ChenCount311` entry also says superseded by `chenCount311_lower_of_wf`). |
| notes §§68–72 | 26 | The claims of a count (§68) are marked conditional in the sentence, `H₂` named and "open". The rest are computation about what the argument needs (§69, §70) or the literature's exponent. **Exact.** |
| paper v62 | 11 | Theorem 42 is headed "(conditional)" and begins "Assume Hypothesis (WF<sub>29/50</sub>)"; the hypothesis paragraph says "Hypothesis (WF<sub>θ</sub>) is open" and that no proof is known to us above level `x^{1/2}`; the abstract ("Conditionally on an explicit, unproved distribution hypothesis for 2p + 1 at level x<sup>29/50</sup>"), the introduction ("conditionally on a named distribution hypothesis … that is not known") and the §10 declaration list ("conditional on Hypothesis (WF<sub>29/50</sub>)") each state the conditional status where the `3/11` count is mentioned; the other mentions are the literature's `t^{3/11}` and "out of reach of this weighting". **No overstatement found; nothing for the reviewer to change.** |

The notes' historical sections (before §68) keep the wording of their time; where one says the premise is
`H` it is followed in the notes by the Brief 112 correction (§67, `docs/corrections.md`).

## 3. Obligations register

`docs/hypothesis_audit.md` has a row for each of the eight hypotheses the baseline records as `open`
(`RestrictionAwareSmallConductorInput`, `SGDyadic`, `Thm9Statement`, `bilinearDistribution_obligation`,
`chenL3MissingSpan`, `largeSieve_obligation`, `typeIICharacterSum_obligation`,
`wellFactorableLevel_obligation`) and for every headline premise
(`wellFactorableWeights_obligation`, `wellFactorableLevelBounded_obligation`, and the proved
`siegelWalfisz_obligation` and `linearSieve_obligation`); `tools/check_records.py` also fails if one is
missing. `wellFactorableLevel_obligation` is described as refuted in that file, in
`docs/RELEASE_CANDIDATE.md` §5, in `docs/STATUS.md` (the obligation table) and now in every entry of `ARCHITECTURE.md`.

## 4. The scratch metaprogram

```lean
import PsiQ2.SanityChen116
import PsiQ2.SophieGermain.LowerBound.ChenCount311WF
import PsiQ2.SophieGermain.LowerBound.ChenCount311Bounded
import PsiQ2.SophieGermain.LowerBound.ChenCount311
import PsiQ2.SophieGermain.LowerBound.ChenCount1396
import PsiQ2.SophieGermain.LowerBound.ChenCount8
import PsiQ2.SophieGermain.LowerBound.ChenChain1396
import PsiQ2.SophieGermain.LowerBound.ChenChain1394
import PsiQ2.SophieGermain.LowerBound.ChenChain748
open Lean Elab Command Meta

/-- every constant reachable from `n` through types and values (a closure over the whole
environment), as a set of names. -/
partial def closureOf (env : Environment) (start : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : List Name := [start]
  while !todo.isEmpty do
    match todo with
    | [] => pure ()
    | n :: rest =>
      todo := rest
      if seen.contains n then continue
      seen := seen.insert n
      match env.find? n with
      | none => pure ()
      | some ci =>
        let mut cs := ci.type.getUsedConstants
        match ci.value? (allowOpaque := true) with
        | some v => cs := cs ++ v.getUsedConstants
        | none => pure ()
        for c in cs do
          if !seen.contains c then todo := c :: todo
  return seen

elab "#release_audit" : command => do
  let env ← getEnv
  let txt ← IO.FS.readFile "PsiQ2/OBLIGATIONS_baseline.txt"
  -- baseline statuses of the named hypotheses
  let mut status : Std.HashMap String String := {}
  for l in txt.splitOn "\n" do
    if l.startsWith "HYP " then
      let parts := (l.drop 4).toString.splitOn " | "
      match parts with
      | n :: _ :: st :: _ => status := status.insert n (st.drop 7).toString
      | _ => pure ()
  let heads : List Name :=
    [`PsiQ2.ChenCount1394.chenCount1394_lower, `PsiQ2.ChenCount1394.chenCount1394_lower_omega,
     `PsiQ2.ChenCount748.chenCount748_lower, `PsiQ2.ChenCount748.chenCount748_lower_omega,
     `PsiQ2.ChenCount1396.chenCount1396_lower, `PsiQ2.siegelWalfisz_proved,
     `PsiQ2.ChenCount311WF.chenCount311_lower_of_wf, `PsiQ2.ChenCount311WF.chenCount311_lower_of_wf_omega,
     `PsiQ2.ChenCount311Bounded.chenCount311_lower_of_bounded,
     `PsiQ2.ChenCount311.chenCount311_lower_of,
     `PsiQ2.exists_prime_almostPrime_two_mul_add_one]
  for h in heads do
    let some ci := env.find? h | logInfo m!"MISSING {h}"; continue
    let axsA ← collectAxioms h
    let axs := axsA.toList.map (·.toString)
    let ty ← liftCoreM <| MetaM.run' <| do
      let f ← ppExpr ci.type
      pure (f.pretty 140)
    -- the premises: the explicit binder types of the statement before the conclusion
    let prem ← liftCoreM <| MetaM.run' <| forallTelescope ci.type fun xs _ => do
      let mut out := #[]
      for x in xs do
        let t ← inferType x
        out := out.push ((← ppExpr t).pretty 120)
      pure out
    let cl := closureOf env h
    let refs := (cl.toList : List Name).filter (fun n => status.contains n.toString || n.toString.endsWith "_obligation")
    let refsS := (refs.map fun n => s!"{n} [{status.getD n.toString "?"}]")
    IO.println s!"## {h}"
    IO.println s!"axioms: {axs}"
    IO.println s!"binder-premises: {prem}"
    IO.println s!"referenced named hypotheses: {refsS}"
    IO.println s!"type: {ty.take 140}"
    IO.println ""

#release_audit
```
