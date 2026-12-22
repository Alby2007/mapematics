# Math Atlas: Brief 61

The type-II character sum — the first proof brief of the K-frame, Perron first

This is a **proof brief**: discharge `typeIICharacterSum_obligation` exactly as frozen at `brief-60`. The arrangement is fully fixed — `docs/sg_character_large_sieve.md` §15.1 extracted Koukoulopoulos' proof line by line, the sole non-elementary input (`characterLargeSieve_holds`) is machine-checked, and the interface is typed. What remains is formalization: elementary classical analysis and finite algebra, costed at 1500–3000 lines with the Perron lemma the dominant uncertainty. **The ordering is mandatory: the Perron lemma first, alone, with a stop-and-report clause** — it is a kind of mathematics the project has never formalized (contour deformation, residues, oscillatory estimation), and if it fractures, nothing else should be built on top of it. The honesty frame is unchanged: this is a general-sequence character-sum inequality, not a distribution estimate; nothing about primes is proved; the Brun survivor lower bound remains the project's only unconditional lower-bound result.

## Step 0. Push the preceding state

Verify `git status` clean. `git push origin master` (never force) — master carries the Brief-60 commits through `c05f299` plus review-side commits through `cbcc4e5`; if rejected, stop and report. Then push the `brief-60` tag (at `c05f299a0e44c92ef10212ca9e55bb320e9aeb33`) and verify both with `git ls-remote`. For this brief's own tag `brief-61`: create it locally at the end, **do not push** until the reviewer asks.

## T0. Housekeeping (own commit)

Commit `specs/math-atlas-brief-61.md` unchanged.

## Workstream 1. The Perron lemma, alone (own commits)

Formalize Lemma 7.1 in the exact shape the §15.1 extraction consumes (re-extracted verbatim at §16.4 item 1): uniformly for `y > 0` real, `α > 0`, `T ≥ 1`,

```
(1/2πi) ∫_{Re s = α, |Im s| ≤ T} y^{-s}/s ds = 1_{0<y<1} + O(y^{-α}/max{1, T·|log y|})
```

with the `y = 1` case as in the source (`1/2 + O(α/T)`), the implicit constant absolute and explicit in the proof. The proof is the source's: deform the segment into a rectangle, pick up the residue at `s = 0`, estimate the three moved sides elementarily.

Rules for this workstream:

- **It comes first and alone.** Nothing of the engine algebra is written until the lemma is machine-checked. If the contour machinery fractures — mathlib API gaps, unexpected depth in the oscillatory estimates, anything costing beyond the costed 500–1000 lines — **stop and report**: freeze what exists, document the exact obstruction, and close the brief unresolved rather than improvising around it. The fallback plan (Vaughan next while the fracture is assessed) is the reviewer's decision, not this brief's.
- Probe-first discipline throughout: rectangle contour integrals, the residue of `y^{-s}/s` at `s = 0`, and the vertical/horizontal side estimates verified in `tmp/` probes before any library line is written. Zero `sorry` ever enters the library.
- The elementary-attack check is **discharged by reference**: §16.4 items 2–4 already investigated and eliminated the substitutes (Sobolev/Gallagher not applicable to step functions, boundary-slab arrangement-unwritten, dropping the maximum does not remove the coupling). Record this in the notebook section; do not redo it.

## Workstream 2. The truncation algebra and the twisted sums (own commits)

Per §15.1 steps 1–4, in order: the support reduction; the discretization — the truncated sum at integer `y` equals the sum at the half-integer evaluation point, since integers `mn` cannot equal `y + 1/2`, whence `|log((y+1/2)/(mn))| ≥ c/x` in the Perron error term; the Perron expansion with `α = 1/log x`, `T = x²`; the construction of the twisted sums `F_t(χ)`, `G_t(χ)` and their support bookkeeping. Every step exact finite algebra or verbatim application of WS1's lemma.

## Workstream 3. The mean-square assembly (own commits)

Per §15.1 steps 5–7: the error control by Cauchy–Schwarz; the `y`-independence discharge (`|y^{α+it}| ≪ 1`, `|α+it| ≍ max{α,|t|}`); the per-`t` Cauchy–Schwarz separation of `|F_t||G_t|` into the two second moments; **two applications of `characterLargeSieve_holds`** — one to each twisted sequence, with the norm-monotonicity of the twist (`|m^{-α-it}| = m^{-α} ≤ 1`, so the twisted ℓ² norm does not exceed the original) machine-checked as the exact content of the twist absorption. The sieve invocation glue is new but the input is discharged — no hypothesis may be added anywhere.

## Workstream 4. The integration and the discharge (own commits)

Per §15.1 step 8: the `t`-integral `∫_{-x²}^{x²} dt/max{α,|t|} ≪ log x` with the one logarithm exactly accounted; the expansion `√((M+Q²)(N+Q²))` into the four-term bracket; the final constant assembly. Then `typeIICharacterSum_holds : typeIICharacterSum_obligation` — **exactly as frozen**: no restatement, no weakening, no added hypothesis. If the frozen shape resists at any point, stop and report — do not adjust the target.

## Workstream 5. Freeze (own commits)

1. `FINGERPRINT_brief61.txt` for exactly the new declarations, wired into `check.sh`; axiom audit extended to all of them (expected: the standard three).
2. Notebook Brief-61 section: what is proved, in what generality, with the honesty frame in full — a general-sequence inequality, not a distribution estimate, no prime content.
3. Route pointer; README one accurate sentence; INDEX and obligation register updated — `typeIICharacterSum_obligation` discharged.
4. Full `check.sh`; report `CHECK_EXIT`.
5. Local tag `brief-61`. Do not push.

## Constraints

- Zero `sorry`, zero proof artifacts, probe-first — the standing discipline.
- The arrangement is **fixed, not discovered**: follow §15.1 literally. Rearrangement is scope creep; if a step proves impossible as written, that is a stop-and-report event, not an invitation to redesign.
- No edit to any fingerprint-pinned declaration or frozen document.
- Small green commits. Nothing pushed except Step 0.

## Out of scope

- Vaughan's identity (the next independent proof brief).
- The small-conductor input, the BV assembly, the L3 machine.
- Any use of the discharged theorem downstream — consumption is later work.

## Report

Per workstream: what was machine-checked with exact declaration names; where the compile friction actually was versus the 1500–3000 costing, honestly itemized; the Perron lemma's actual cost against the 500–1000 estimate, with the mathlib API surface that was consumed; the frozen-target fidelity confirmation; reuse inventory (what was reused versus rewritten); stalls and deviations; freeze results. If the brief stopped at the Perron clause: the exact obstruction, what was tried, and the state of the tree.

## Rules (unchanged)

- Do not post anything anywhere. No public claims, no "novel"/"new"/"discovery" wording in committed text.
- Scratch files live only inside the repository at gitignored paths (`tmp/`).
