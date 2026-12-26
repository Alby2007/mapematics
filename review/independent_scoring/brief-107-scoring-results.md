# Brief 107: independent scoring results

Scored 2026-12-26 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `ec27aaf`.

## Verdict

**Full marks.** The main terms of Iwaniec's boxed weights are machine-checked against the Jurkat–Richert functions:
- `boxUpperMain_le` gives ≤ Vb·(FF(s) + E) for s ≥ 1;
- `boxLowerMain_ge` gives ≥ Vb·(ff(s) − E) for s ≥ 2;
- the explicit error is E = `boxMainErr` ε ε₁;
- `boxMainError_small` makes E arbitrarily small.

**WS3 ran:** `iwaniecSieve_upper` and `iwaniecSieve_lower` assemble Iwaniec's Theorem 1 for the {2p + 1} sequence:
- the main term with E;
- plus at most (⌊ε⁻¹¹⌋ + 2)^⌊ε⁻²⌋ bilinear remainders, with `IwaniecCoeff` coefficients.

All unconditional, in 1,429 lines. Classes A and B disappear because the weights live on sets; C and D merge into one shell. The (1 + η) relaxation enters only as the shell width. All of this is clearly recorded as "our completion".

## Checks

| Check | Result |
|---|---|
| History linear from `9986c0d`, no merges, 6 commits | yes |
| T0 (`5e98748`): spec and Brief 106 scoring, byte-identical | yes (2 files) |
| Paper changed | no |
| Lean files | additions only (`IwaniecMain.lean`, `IwaniecSieve.lean`, the audit file) plus the registries |
| Obligation baseline | additions only (0 removed) |
| PDFs in git | none |
| `lake build` | OK, 18803 jobs |
| `bash PsiQ2/check.sh` | exit 0; 0 broken references; records at brief 107, 0 disagreements; 41 endpoints; fidelity up to date |
| **`#print axioms`** (mine): `boxUpperMain_le`, `boxLowerMain_ge`, `boxMainError_small`, `iwaniecSieve_upper`, `iwaniecSieve_lower` | all `[propext, Classical.choice, Quot.sound]` |
| Freeze commit | freeze files only; message describes them |

## Statements, read by `#check` and `#print`

- **`boxMainErr ε e1`** = 8ε + 1440·cDecay·ε² + e1·(29600 + 16/ε⁶ + 118400/ε⁴).
- **`boxMainError_small`:** ∀η₀ > 0, ∃ε ∈ (0, 1/3], ∃e10 ∈ (0, 1/150], ∀e1 ∈ [0, e10], boxMainErr ε e1 ≤ η₀. This has the right quantifier order: ε first, then the dimension parameter. Downstream, e1 → 0 as D → ∞ for fixed ε.
- **`boxUpperMain_le`:**
  - premises: 1 < D, 0 < ε ≤ 1/3, primes, 0 ≤ δ < 1, and the project's dimension hypothesis with parameter e1 ≤ 1/150 (the same `hdim` form as `rosserG_upper_le`); also p < z, 1 < z, gridPt D ε 0 = D^{ε²} ≤ z, and s ≥ 1;
  - conclusion: Σ_S boxUpperW·∏δ ≤ Vb·(FF s + boxMainErr ε e1).

  The normalisation matches `rosserG_upper_le`, and there is no hidden premise on δ. The dimension hypothesis is the existing one, not Iwaniec's (2).

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS0 plan and error form | ~90% | yes |
| WS1 small primes via the fundamental lemma | ~80% | yes (via `rosserG_*` at s = 1/ε) |
| WS2 classes formalised | ~55% | yes (A and B vacuous; C and D one shell) |
| Main-term headlines with explicit E | ~50% | yes |
| `boxMainError_small` | ~50% | yes |
| An extra δ-hypothesis | ~45% | no, only the existing dimension hypothesis |
| WS3 Theorem 1 assembled | ~40% | yes |
| Scope guard | ~30% | no |
| Stall | ~25% | no |
| Lines 1,500–4,000 | | 1,429 (slightly under) |

## For Brief 108: one thing to plan for

The dimension hypothesis is required **for all 1 < u ≤ v** with a small e1. For δ(p) = 1/(p − 1) over all odd primes, Mertens gives Vb(u)/Vb(v) = (log v/log u)·(1 + O(1/log u)). So the hypothesis with a small e1 holds only if **the primes below some w are removed from P**. Then e1 ≈ C/log w, not 1/(ε² log D) as the builder's note suggests.

The project's existing linear-sieve proof handles this by removing the primes below w = exp(1 + 6C/ε) and using inclusion–exclusion over them (paper, the proof of Hypothesis (LS)). Brief 108 must do the same with the boxed sieve:
- the inclusion–exclusion over d | P(w) gives at most 2^{π(w)} extra terms;
- each term shifts the sequence to the multiples of d;
- the remainders remain bilinear forms in H's class, with the d-factor absorbed into m. Check `IwaniecCoeff`'s support and length, since lenM grows by at most P(w), a constant.

A count multiplied by a constant depending on ε and w is harmless against H's (log x)^{−A}. Alternatively, Brief 108 may find that e1 ≪ 1/log(D^{ε²}) suffices, if the hypothesis is applied only to the large primes ≥ D^{ε²}. It must check which form `boxUpperMain_le` actually needs, since its hdim quantifies over all u > 1 for the whole P.

## Paper

No change.
