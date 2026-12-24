# Brief 91: independent scoring results

Scored 2026-12-24 by the reviewer, from a fresh clone (`/tmp/mp`) at `master` = `31fbbf9`.

## Verdict

**Full marks.** The audit is careful and honest:
- 47 items, each with a verdict on Lean against paper;
- 19 attributed items, each with a verdict on paper against source;
- definitions, junk values and vacuity swept;
- 19 sanity anchors in Lean;
- every claim sentence classified, and the records corrected where they overstated.

**It found five real gaps between the paper and Lean (F1–F5).** None affects an endpoint, and the paper is corrected for all of them in v48 (below). No frozen statement changed, and the paper was untouched beyond T0.

## Checks

| Check | Result |
|---|---|
| History linear from `af977f0`, no rewrites | yes |
| T0 (`e3a5cb8`): spec, Brief 90 scoring, paper md and docx v47; byte-identical; nothing else | yes (4 files) |
| Paper changed after T0 | no (verified on the device: no diff between `e3a5cb8` and HEAD under `paper/`) |
| Lean changes | only `Sanity.lean`, the audit, the fingerprint, the axiom audit and `check.sh`; the tools `gen_fidelity.py` (new) and `gen_endpoints.py` (prose only) |
| `lake build` | OK, 18713 jobs |
| `bash PsiQ2/check.sh` | exit 0; 5663 fingerprint entries (all earlier unchanged); 0 broken links in 65 files; records check at brief 91; endpoint map 32, up to date; "gen_fidelity: 54 items, 116 mapped declarations, 172 project definitions, 257 section-10 names; up to date" |
| Baseline | only 19 `sanity_*` HEADLINE lines and their closures added, all premises=[]; no existing line changed |
| **Does the fidelity check really fail?** | yes. In my clone I prefixed Theorem 41's row with `nonexistentDecl_xyz`, and `gen_fidelity.py --check` exited 1. Restored afterwards. |
| **My own sanity checks** (scratch file in /tmp) | all pass: `IsAlmostPrime 2 1` (so n = 1 is allowed, as the audit says), ¬`IsAlmostPrime 2 8`, and `primeCountAP 10 1 0 = 4` |

## The findings, checked

- **F1, Theorem 19.** This is real and the most important finding. The declaration §10 listed, `chen_exception_dominance_witnessed`, proves an existential that z(x) = x² satisfies, so as listed it carries none of the theorem's content. The exact statement is proved as `chenWitnessZ_tendsto` and `chenWitness_dominance_eventually`. The theorem is not on any endpoint's closure. **Paper §10 is fixed.**
- **F2, Proposition 3.** The lemmas behind it were proved but not listed. **§10 is fixed.**
- **F3, Theorem 15.** "Explicit c" against Lean's ∃ c. **The paper now says "c > 0" in the theorem, and "some positive c" in the abstract.** The paper's "explicit level z(x)" is accurate and stays.
- **F4, Theorem 18.** The Lean count is restricted to 2p + 1 with no prime factor below z. **The paper's statement is changed to match.**
- **F5, Theorem 22.** The sharper "in fact" clause is not a formal statement. **The paper now says the proof gives it, and that it is not stated separately.**
- **Theorem 34.** Lean is stronger (aᵢ = 0 allowed); `Dset_log_le` is added to §10.
- **Theorem 12.4.** The audit's verdict (different: the S7 term, and the narrower range q ≤ e^{√log x}) matches my prediction. The paper's Theorem 41 sketch already states the range.

## The endpoint's literature status, re-checked independently

The audit's conclusion stands: no source opened states Ω(2p + 1) ≤ 2 infinitely often as a separate theorem. I checked two more sources.

1. **Halberstam, "A proof of Chen's theorem"** \[11\] (Astérisque 24–25, numdam, opened via fetch). It states Chen's theorem for ap + h with a = ±1 and h even. **It does not include 2p + 1.** The paper's Theorem 41 remark now says so.
2. **Friedlander–Iwaniec, *Opera de Cribro*** \[3\], Theorem 25.11. A secondary source (a HAL preprint, seen only as a search snippet; the page itself blocked fetching) reports that it states a Chen variant for ap + b = cP₂ with 2 ∣ abc and |abc| ≤ (log x)^A. **That would cover 2p + 1.** I have not opened \[3\], so the paper does not claim it.

   **Open action for Alby:** if you have *Opera de Cribro*, check Theorem 25.11 at the page. If it states the case, the paper can cite \[3, Theorem 25.11\] for "known", which would replace "a consequence of the method". That is a more precise citation, not a stronger result.

## Paper v48 (reviewer)

`paper/…md` is edited on the device, uncommitted, for Brief 92's T0. It is exported to `Downloads/Sophie Germain primes and the arithmetic input 48.docx`, and p. 23 was render-checked. The changes:
- **Abstract:** "for an explicit positive c" becomes "for some positive c".
- **Theorem 15:** "There are an explicit c > 0 and an x₀" becomes "There are c > 0 and x₀".
- **Theorem 18:** adds "2p + 1 has no prime factor below z and" to the counted set.
- **Theorem 22:** the "in fact" clause is moved out of the theorem into a sentence saying that the proof gives it and that it is not a separate formal result.
- **Theorem 38's remark:** "which is known [1, 9]" becomes "known as a consequence of Chen's method [9] rather than stated as a separate theorem in the sources we opened".
- **Theorem 41's closing paragraph:** "The result is known (…)" becomes "known as a consequence of Chen's method … [9]; no source we opened states it for 2p + 1 as a separate theorem. Halberstam's account [11] states Chen's theorem for ap + h with a = ±1 and h even, which does not include 2p + 1."
- **§10:**
  - Proposition 3 gains its lemmas;
  - Theorem 19 now lists the exact lemmas, and describes `chen_exception_dominance_witnessed` as the weaker existential form;
  - Theorem 34 gains `Dset_log_le`.
- **Checks:** 0 nested sub/sup and 0 em dashes.

## Against predictions

| Item | Predicted | Result |
|---|---|---|
| WS1 | ~85% | done |
| WS2, all 47 | ~75% | done |
| WS3, the mandatory five | ~80% | done |
| WS4 sanity | ~80% | done (simp rather than decide) |
| Stop-rule finding | ~10% | none |

My expected findings 1–10 were all borne out, except one: I did not foresee F1, which is the most useful thing the audit found.
