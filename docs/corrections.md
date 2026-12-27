# Corrections register

Post-publication corrections to frozen documents. Frozen files are never edited;
corrections live here.

## 2026-12-17 — findings-14 header date

`docs/findings-14.md` header reads "Date: 2026-04-26". The correct date is
**2026-12-17** (the day Brief 14 was executed and pushed, commit `58f45da`).
Error type: stale template date. Caught by the independent reviewer
(`review/independent_scoring/brief-14-scoring-results.md`). No other content
of findings-14 is affected.

## 2026-12-17 — Brief 14 uncommitted files note

The reviewer observed `.gitignore` and `data/alignment/v3/assembly_report.json`
modified-but-uncommitted at review time. `.gitignore` was committed in the
packaging commit `58f45da` (adds gitignore entries for the HF-carried invariant
tables — intentional). `assembly_report.json` is a regenerated artifact whose
diff is incidental output, committed in the same packaging pass. Working tree
verified clean at Brief 15 start.

## 2026-12-18 — withdrawal of the Brief 15 spec-loss erratum

`docs/decisions.md` (Brief 15 outcomes) records: "specs/math-atlas-brief-15.md was
never committed; unrecoverable (git history, dangling objects, pre-rewrite bundle all
checked). Protocol reconstructed from conjecture/FREEZE15_2.md." **This erratum is
withdrawn.** Briefs are kept in the claude.ai project; the reviewer copied
`specs/math-atlas-brief-15.md` into the repo. The spec is not and was never lost —
the search simply looked in the wrong places (git objects rather than the project
where briefs originate). The Brief 15 protocol as executed is the spec's protocol;
the reconstruction note in decisions.md is superseded. The lesson stands in corrected
form: commit specs at freeze time *into the repo*.

## 2026-12-18 — post-freeze spec-file correction (Brief 16)

The freeze commit `ee0b324` (tag `brief-16-freeze-families`) froze the family list
and decision rules correctly, but the generated `specs_all.txt` committed with it
contained 490 product specs whose base ids were synthetic iso/stress identifiers
(e.g. `lib,10,805|cycl,243`), not SmallGroups-library ids — such members can never
be constructed. These leaked in through a base-extraction implementation bug.
The frozen mathematical rules did not change; the generated spec file was corrected
post-freeze (16,697 -> 16,207 specs over 1,044 -> 1,029 valid bases) and the fix
was committed in `6de6921` with a note. Recorded here per the ground rules: an
implementation bug fix in generated data, not a rule change. No evaluation used
the invalid specs (they would have failed construction anyway).

## 2026-12-18 — lattice coverage scope note (Brief 16)

The stress design computes subgroup lattices only for members of order <= 2048
(pass structure documented in findings-16); large-member `nsub`/`nnorm` fields are
-1 (missing) and treated as missing in evaluation, never as zero. In addition the
2-heavy orders {512, ..., 2048} complete slowly; the nsub evidence window per row
is the tested-member count recorded in `stress_v1.json` and quoted on the expert
sheet. This is a coverage limitation, not a data error.

## 2026-12-18 — wrong "rigid extremal" claims in sheet v4 (Brief 16c)

The first version of `candidates_for_review_v4.md` claimed SL(2,3) and A4 are
"rigid" extremals with no cyclic-factor growth families, because Aut(Q8) and
Aut(V4) have no elements of order 9. **This was wrong**: it silently demanded
faithful actions. The acting cyclic group C_{3^k} can act non-faithfully
through its C3 quotient — the same construction the stress generator itself
uses (semiu family) and the construction behind the nsub refutation family.
Q8 : C_{3^k} and V4 : C_{3^k} exist for all k. Corrected values GAP-verified in
`conjecture/gap/verify_grow16d.csv`: the Q8 family has psi' 837/2623 (k=2),
7479/23521 (k=3), 67257/211603 (k=4) decreasing towards 41/129, all below
99/301; the V4 family keeps exactly 3 involutions, so inv_ratio decreases
3/35, 3/107, 3/323. Both extremals are peaks of their growth families — the
corrected conclusion is *stronger* evidence for entries 1 and 4, not weaker;
but the intermediate reasoning error is recorded here. Sheet v4 corrected in
place (it is the current living document; v3 and earlier are untouched in
history). Error caught by the user.

## 2026-12-18: citation fix for the f(q) bound (reviewer)

The non-cyclic bound psi'(G) <= f(q) = (q^4+q^3-q^2+1)/(q^5+1) is Theorem 9 of HLM arXiv:1905.12291, proved in "The second maximal groups with respect to the sum of element orders" (arXiv:1901.09662, JPAA 225 (2021)). Brief 16e, the v5 sheet and the sketch header had attributed it to arXiv:1610.03669 (JPAA 222 (2018)), which contains only the 7/11 and 1/(q-1) bounds. The error originated in the reviewer's Brief 16e spec. Fixed in the working tree of candidates_for_review_v5.md and sketch_q2_case_16e.md; commit with the next brief.

## 2026-12-19 — strict prime index in the general-`q` SG configuration

`IsSGConfigurationValue` in `lean/PsiQ2/GeneralQ/Main.lean` (introduced in Brief 22)
incorrectly allowed `ℓ = q`.  At `ℓ = q`, the complementary cyclic `q²` factor is
not coprime to `C_p ⋊ C_q`, so `sgConfigValue q p` is not the `ψ′` value of the
intended direct-product configuration in the general-`q` scope; at `q = 3` this
mis-encoded the restricted maximum as `85/301` rather than `679/2623`.  The
definition has been corrected in place to require `q < ℓ`.  This was a Brief 22
definitions-only interface with no downstream uses, so no theorem or proof is
affected.  Error caught by the independent reviewer.

## 2026-12-22 — the frozen type-II obligation misread the source bracket (Brief 62)

`typeIICharacterSum_obligation` in
`lean/PsiQ2/SophieGermain/LowerBound/KFrameInterface.lean` (frozen at Brief 60)
registers Koukoulopoulos' Theorem 26.6 with the bracket
`√(MN) + √(MQ) + √(NQ) + Q²`. The source — GSM 203, book page 283 (the
statement page; PDF page index 293 of the preliminary version in circulation) —
prints `(√MN + √M Q + √N Q + Q²)(log x)‖f‖₂‖g‖₂` with the second and third
radicals' vinculums extending over `M` and `N` **only**: the true bracket is
`√(MN) + Q√M + Q√N + Q²`. The extraction that fed the registration misread the
vinculum extents. Evidence: the glyph-level check of the rendered page in
Brief 61 (recorded in `docs/sg_character_large_sieve.md` §17.2), the proof's
own expansion `√((M+Q²)(N+Q²))` — whose radicals carry `Q²`, resolving to
`Q√M` with no algebra path to `√(MQ)` — the book's own application in
Corollary 26.7 (book page 285), where the per-dyadic-block middle term prints
as `2^{j/2}Q` with no radical over the `Q`, and the reviewer's numerical test
(`review/independent_scoring/typeII-bracket-test.py`), whose rising ratios
indicate the frozen form is false for every constant. The frozen form is
strictly stronger than the theorem since `√(MQ) ≤ Q√M` for `Q ≥ 1`.
Correction mechanism, following the `largeSieve_obligation` →
`largeSieveUniform_obligation` precedent: the frozen registration stays
bit-identical; the corrected registration
`typeIICharacterSumCorrected_obligation` lives alongside it in
`lean/PsiQ2/SophieGermain/LowerBound/TypeIIBridge.lean` and is discharged as
`typeIICharacterSumCorrected_holds` (explicit constant 150). The downstream
consumption re-audit is `docs/sg_character_large_sieve.md` §18: every use
survives, the supply side verbatim intact. Frozen material untouched; this
entry is the correction.

## 2026-12-23 — page references for Theorem 26.4, Corollary 13.4 and Theorem 12.1 (Brief 66)

Re-reading the sources at the page in Brief 66 WS0
(`docs/sg_character_large_sieve.md` §22.1) found three page citations that do
not give the book page. The pages, for GSM 203's preliminary copy, use the
convention book page = zero-based PDF index − 10.

- **Theorem 26.4** is on book page **281** (zero-based PDF index 291,
  one-based PDF page 292). `lean/PsiQ2/SophieGermain/LowerBound/KFrameInterface.lean`
  (frozen at Brief 60) cites "p. 292" in its module and declaration
  docstrings. That is the one-based PDF page number, not the book page.
  §15.2 of the large-sieve notes cites p. 281 correctly.
- **Corollary 13.4** is on book page **135** (PDF index 145). §15.2 cites
  "p. 153".
- **Theorem 12.1** (Siegel–Walfisz) is on book page **118** (PDF index 128).
  §15.2 cites "p. 131".

The statements recorded there are unaffected; only the page numbers are
wrong. The frozen Lean file and the earlier sections stay unedited; this
entry is the correction.

## 2026-12-23 — GSM 203 page citations, the full table (Brief 68)

Brief 68 searched every page citation in `docs/` and `lean/PsiQ2/`
(`grep -rn "p\. [0-9]"`, and the "book page" and "PDF index" forms) and
checked each GSM 203 citation against the page of the author's preliminary
copy, at the image where the text extraction left any doubt. The convention
throughout: **book page = zero-based PDF index − 10**, so the one-based PDF
page is the book page + 11. Every wrong citation found is in a frozen file or
in an earlier, closed section of the large-sieve notes; none is edited.

| where | result | cited | book page | zero-based PDF index | how the wrong number arose |
|---|---|---|---|---|---|
| `lean/PsiQ2/Analytic/Perron.lean`, module docstring (Brief 61) | Lemma 7.1 | p. 82 | **71** | 81 | one-based PDF page |
| `lean/PsiQ2/SophieGermain/LowerBound/KFrameInterface.lean`, module docstring and the `typeIICharacterSum_obligation` docstring (Brief 60) | Theorem 26.6 | p. 294 | **283** | 293 | one-based PDF page |
| `KFrameInterface.lean`, module docstring, the `oneConvTruncMangoldtAbove` docstring, and the `RestrictionAwareSmallConductorInput` docstring (Brief 60) | Theorem 26.4 | p. 292 | **281** | 291 | one-based PDF page (already recorded, for this file's module and declaration docstrings in general, in the Brief 66 entry above) |
| `docs/sg_character_large_sieve.md` §15.2 | Corollary 13.4 | p. 153 | **135** | 145 | recorded in the Brief 66 entry above |
| `docs/sg_character_large_sieve.md` §15.2 | Theorem 12.1 | p. 131 | **118** | 128 | recorded in the Brief 66 entry above |
| `docs/sg_character_large_sieve.md` §15.3 | Theorem 25.15 | p. 276 | **270** | 280 | not a PDF-offset error; p. 276 (index 286) carries Exercise 25.4 |

Checked and correct: Theorem 26.2 (p. 280), Corollary 26.3, Theorem 26.4 and
Remark 26.5 (p. 281), Theorem 26.6 (p. 283, proof to p. 284), Corollary 26.7
(p. 285), the parameter choice (p. 286), Lemma 23.1 (p. 237), Theorem 24.3
(pp. 253–254), Theorem 18.9 (p. 189), Theorem 13.2 (p. 134), Corollary 13.4
(p. 135, in the Brief 66 and 67 material), Theorem 12.1 (p. 118, same), and
the "repetition problem" discussion of chapter 25 (pp. 259–260). The
Montgomery–Vaughan Vol. 2 citations of §13.2 of the large-sieve notes are to
a different book and were not part of this check.

## 2026-12-23 — a test file cited by findings-10 (Brief 68)

`docs/findings-10.md` (frozen) says the source-exclusion rule is tested in
a file named test_source_exclusion.py under `tests/`. No file of that name has ever existed in
the repository's history. The tests it describes are in
`tests/test_source_rules.py` (`test_exclusion_rule_catches_compiler_names`
and its neighbours). Found by `tools/check_doc_links.py`, which lists this
reference among its documented known exceptions.

## 2026-12-23 — the stated difficulty of three Chen distribution obligations (Brief 71)

Brief 71 proved `wellFactorableBV_obligation`, `typeI_obligation` and
`typeII_obligation` from `siegelWalfisz_obligation`
(`wellFactorableBV_of_siegelWalfisz`, `typeI_of_siegelWalfisz`,
`typeII_of_siegelWalfisz` in
`lean/PsiQ2/SophieGermain/LowerBound/ChenDistribution.lean`). All three
are stated at level `x^{1/2−ε}`. At that level each one weights the Chen
remainder `msRemainder x r` with coefficients bounded by `1` or by `τ(r)`
on odd moduli up to `2x^{1/2−ε}`, and so follows from the Bombieri–Vinogradov
theorem for the Chen sequence by Cauchy–Schwarz (the reviewer's observation,
checked against the definitions in §28.1 of `docs/sg_character_large_sieve.md`).
Several sentences in the frozen file
`lean/PsiQ2/SophieGermain/LowerBound/AnalyticObligations.lean` (Brief 50)
describe these obligations as harder than that. They are left unedited;
this entry is the correction.

| where | frozen text says | correction |
|---|---|---|
| `wellFactorableBV_obligation` docstring | a sum of absolute remainders is "a strictly stronger, different, and incorrect-at-this-level statement" | At level `x^{1/2−ε}` the sum of absolute remainders over odd moduli is true under Siegel–Walfisz (`chenRemainder_sum_le_of_siegelWalfisz`). It is stronger than the weighted form, not incorrect. The weighted form with well-factorable weights matters beyond level `1/2`, which these obligations do not state. |
| module docstring, the obligation list | well-factorable BV is "assembled *from* type-I, type-II, Siegel–Walfisz … and the large sieve; depends on all four. **This is the critical obligation.**" | At the stated level it follows from Siegel–Walfisz alone, through Bombieri–Vinogradov for `Λ` (Briefs 61–70) and the Brief 71 reduction. |
| module docstring, the obligation list | type-II is "strictly harder in kind, independent of type-I" | At level `x^{1/2−ε}` it reduces exactly like type-I: grouping by `d = mn` gives coefficients at most `τ(d)`. The edge conditions `x^δ ⩽ M, N` are not needed. |
| `typeII_obligation` docstring | type-II is "strictly harder in kind than type-I: it is not a primes-in-progressions statement at all but cancellation in the bilinear form itself" | At the stated level it is a divisor-weighted primes-in-progressions statement. Genuine bilinear cancellation is needed only beyond level `1/2`. |
| `AnalyticObligations.lean` header (the dependency picture) | the three are presented as independent inputs needing the large sieve and oscillation arguments | At the stated level all three are consequences of `siegelWalfisz_obligation`. Their statements are unchanged and stay frozen. They are now reduced, not proved, because Siegel–Walfisz is not proved here. |

Nothing here changes what the Chen chain assumes beyond these three:
`almostPrimeDistribution_obligation`, `nonConcentration_obligation` and
`chenL3MissingSpan` are untouched, and no positive Chen-weighted count is
proved.

## 2026-12-23 — `nonConcentration_obligation` is degenerate at its instance (Brief 72)

`lean/PsiQ2/SophieGermain/LowerBound/AnalyticObligations.lean` (frozen, Brief
48) registers `nonConcentration_obligation` as the instance of [MS2017]
Hypothesis 6.3(3). Its docstring, and `docs/sg_chen_bridge.md` O3, treat it as
carrying the prime-number-theorem-scale content of the density count (6.3).
At the registered instance (`ω ≡ 1`, `L₂(n) = 2n + 3`) it carries none.
- It compares `msBTotal x B = #{n ∈ [x, 2x) : 2n + 3 ∈ B}` with
  `msBValueCount x B = #{m ∈ [2x + 3, 4x + 3) : m ∈ B}`.
- The map `n ↦ 2n + 3` sends the first set injectively into the second, for
  every `B`. So the obligation holds trivially, with threshold `0`.
- It is machine-checked as `nonConcentration_obligation_holds`
  (`NonConcentration.lean`).

The density asymptotic (6.3), `|B_j ∩ [L₂(x), L₂(2x))| = (δ(B_j) + o(1))u₂x/log x`
([MS2017] p. 16), is a separate statement. It is not part of the registered
obligation. When the Chen assembly needs it, it must be stated and proved on its
own. The frozen file is not edited.

## 2026-12-23 — the odd-moduli filter of `almostPrimeDistribution_obligation`, and a reading of GSM 203 p. 202 (Brief 74)

**The odd-moduli filter.** `AnalyticObligations.lean` (frozen, Brief 48)
registers `almostPrimeDistribution_obligation` as [MS2017] Hypothesis 6.3(2)
at the instance `L₁(n) = n + 1`, `L₂(n) = 2n + 3`, and its weighted remainder
sum `msSwitchedWeightedRemSum` runs over odd squarefree `r`. The docstring
calls the oddness "the instance's coprimality condition", which is part (1)'s
`(r, u₂(u₂v₁ − u₁v₂)) = (r, 2) = 1`. Part (2)'s condition is
`(r, u₁(u₁v₂ − u₂v₁)) = (r, 1) = 1` ([MS2017] p. 15), which excludes no `r`.
- The registered statement is still implied by the printed one (apply the
  print to `λ·1_{odd}`, well-factorable whenever `λ` is), so it is faithful.
- It is not what the switched sieve of [MS2017] §A.4 consumes: that sieve
  sifts the prime 2 at density `g₂(2)/2 = 1/2` (p. 32) and needs remainders
  at even `r`. Details and the statement that would serve: §31.1(d) of
  `docs/sg_character_large_sieve.md`. The frozen file is not edited, and
  nothing new is registered for it in Brief 74.

**A reading of GSM 203 p. 202.** The displayed inequality of the linear sieve
divides `S(A, P)` by `Π_{p∈P}(1 − ν(p)/p)` with no factor `X`. Read with the
factor `X` (as in Theorem 18.11, p. 190, and (19.22), p. 201), which is the
only homogeneous reading. `linearSieve_obligation` (Brief 74) carries the
`X`. The book is not a project document; this entry records the reading so
that the registration can be checked against it (§31.1(a), §31.2).

## Source notes

Points about the *sources* (not about project documents) that a reader
checking a registration or a proof against them should know.

### 2026-12-23 — Kumchev–Tolev (4.11) at single primes (Brief 77)

Kumchev–Tolev, arXiv math/0412220, (4.11) (PDF p. 31) states that Rosser's
weights satisfy `λ±(d) = 0` for `d ⩾ y` (the level). For `λ⁻` this fails at
a single prime: by (4.18) no condition applies when `r = 1`, so
`λ⁻(p) = −1` for every prime `p`, including `p ⩾ y`. It is harmless where the
source applies the weights, on `d ∣ P(z)` with `z ⩽ y`, since then every
prime is below the level. `RosserWeights.rosserLower_support` (Brief 77)
carries the hypothesis that every prime of `P` is below the level;
`rosserUpper_support` needs none. Details: §34.1 item 1 of
`docs/sg_character_large_sieve.md`.

### 2026-12-23 — Bordignon–Johnston–Starichkova, Lemmas 9 and 12 (Brief 78)

Bordignon–Johnston–Starichkova, arXiv 2207.09452v6:
- **Lemma 9 (PDF p. 8)** sets `γ_{s₀} = e^{s₀−2}` for `2 ⩽ s₀ ⩽ 2.8` and states
  `h(s − 1) ⩽ γ_{s₀}h(s)` for `2 ⩽ s ⩽ s₀ + 0.2`. On `[2, 3]`,
  `h(s − 1)/h(s) = e^{s−2}`, which exceeds `e^{s₀−2}` on `(s₀, s₀ + 0.2]`. For
  example, at `s₀ = 2` and `s = 2.2` the ratio is `e^{0.2} = 1.2214 > γ₂ = 1`.
  The value that works is `e^{s₀−1.8}`. The `γ₃ = 4e/3` part (`s ⩾ 3`) is
  correct.
- **Lemma 12 (PDF p. 13)** compares `κ̃ + (5 + 4ε)ε ⩽ κ₂ + (γ₂ + κ₂)ε` "provided
  `ε ⩽ 1/74`". With the printed `γ₂ = 1` this fails at `1/74`
  (`0.98970 > 0.98720`) and holds for `ε ⩽ 1/78.6`. With `γ₂ = e^{0.2}` it holds
  at `1/74`.
- In both cases the multipliers stay below `1`, so the paper's qualitative
  conclusion stands; only the printed constants `C₁`, `C₂` are affected.
- The project uses neither constant: its B4 uses `4e/3` on all of `[2, ∞)`, and
  its Stage D uses a single ratio, valid for `ε ⩽ 1/150`. Details: §35.1 of
  `docs/sg_character_large_sieve.md`.

### 2026-12-23 — arXiv 2007.08774, Lemma 7: the hypothesis `Φ(w) ⩾ 0` (Brief 81)

arXiv 2007.08774, Lemma 7 (PDF pp. 9–10), Nathanson's partial-summation
inequality (Lemma 9.8), is printed without the hypothesis `Φ(w) ⩾ 0`. Without
it the inequality fails: for `Φ ≡ −1` it reduces to `V(w) ⩾ K·(log z/log w)·V(z)`,
which contradicts the dimension condition unless that condition is an equality.
`LinearSieveMain.partial_summation` (Brief 81) assumes `Φ(w) ⩾ 0`, and the
hypothesis holds in every use in the project (there `Φ ⩾ 0`). Details: §38.1
item 3 of `docs/sg_character_large_sieve.md`.

## Source notes, consolidated (Brief 83)

One entry per source note, in one format. The dated entries above are the
original records and stay as they are (this register is append-only); each entry
here points back to its original. Where a point was recorded twice, the entry
below merges the two and names both.

### S1. Koukoulopoulos, GSM 203, p. 202: the linear sieve as printed

- **Source.** Koukoulopoulos, *The Distribution of Prime Numbers*, GSM 203,
  book p. 202 (zero-based PDF index 212), the statement of the linear sieve.
- **Issue.** The displayed inequality divides `S(A, P)` by `∏_{p∈P}(1 − ν(p)/p)`
  with no factor `X`; read literally it is not homogeneous. The range of `u`, the
  exponent in the remainder condition and what the `o(1)` is uniform in are not
  stated.
- **Effect on the project.** `linearSieve_obligation` (Brief 74) carries the
  factor `X`, as in Theorem 18.11 (p. 190) and (19.22) (p. 201), bounds the
  range of `u`, asks for the remainder condition for every `A`, and takes the
  limit along one family at a time. It is a reading the printed statement
  implies (§31.1(a) and §31.2 of `sg_character_large_sieve.md`). Brief 82
  proved it as registered.
- **Found in.** Brief 74. Original entry: "2026-12-23 — the odd-moduli filter
  of `almostPrimeDistribution_obligation`, and a reading of GSM 203 p. 202
  (Brief 74)", second paragraph.

### S2. Koukoulopoulos, GSM 203, Theorem 26.6: the bracket (the Brief 60 registration)

- **Source.** GSM 203, book p. 283 (PDF index 293), Theorem 26.6.
- **Issue.** The source is correct: the bracket is `√(MN) + Q√M + Q√N + Q²`. The
  project's Brief 60 extraction misread the extents of the second and third
  radicals and registered `√(MN) + √(MQ) + √(NQ) + Q²`, which is strictly
  stronger.
- **Effect on the project.** `typeIICharacterSum_obligation` (frozen,
  `KFrameInterface.lean`) is misregistered and very probably false (the
  reviewer's numerical test, `review/independent_scoring/typeII-bracket-test.py`);
  it is never proved and is classified (c) in §3.1 of `docs/STATUS.md`. The
  corrected `typeIICharacterSumCorrected_obligation` is proved (Brief 62), and
  every downstream use survives (§18 of `sg_character_large_sieve.md`).
- **Found in.** Brief 62 (registration in Brief 60). Original entry:
  "2026-12-22 — the frozen type-II obligation misread the source bracket
  (Brief 62)".

### S3. Kumchev–Tolev, (4.11): `λ⁻` at single primes

- **Source.** Kumchev–Tolev, arXiv math/0412220, (4.11), PDF p. 31, with (4.18).
- **Issue.** (4.11) states `λ±(d) = 0` for `d ⩾ y`. For `λ⁻` this fails at a
  single prime: no condition applies when `r = 1`, so `λ⁻(p) = −1` for every
  prime, including `p ⩾ y`.
- **Effect on the project.** Harmless where the source uses the weights (every
  prime below the level). `RosserWeights.rosserLower_support` (Brief 77) assumes
  every prime of `P` is below the level; `rosserUpper_support` needs no such
  hypothesis. Brief 82's lower cases satisfy it.
- **Found in.** Brief 77. Original entry: "Source notes", "2026-12-23 —
  Kumchev–Tolev (4.11) at single primes (Brief 77)".

### S4. Bordignon–Johnston–Starichkova, Lemmas 9 and 12: two printed constants

- **Source.** Bordignon–Johnston–Starichkova, arXiv 2207.09452v6, Lemma 9
  (PDF p. 8) and Lemma 12 (PDF p. 13).
- **Issue.** Lemma 9's `γ_{s₀} = e^{s₀−2}` is too small on `(s₀, s₀ + 0.2]`
  (the value that works is `e^{s₀−1.8}`); Lemma 12's comparison fails at the
  printed `ε ⩽ 1/74` with `γ₂ = 1`. The paper's qualitative conclusion stands;
  only its constants `C₁`, `C₂` are affected.
- **Effect on the project.** None: the project uses `4e/3` on all of `[2, ∞)`
  and a single-ratio Stage D valid for `ε ⩽ 1/150` (§35.1 of
  `sg_character_large_sieve.md`).
- **Found in.** Brief 78. Original entry: "Source notes", "2026-12-23 —
  Bordignon–Johnston–Starichkova, Lemmas 9 and 12 (Brief 78)".

### S5. arXiv 2007.08774, Lemma 7: the omitted hypothesis `Φ(w) ⩾ 0`

- **Source.** arXiv 2007.08774, Lemma 7 (PDF pp. 9–10), Nathanson's
  partial-summation inequality (his Lemma 9.8).
- **Issue.** Printed without the hypothesis `Φ(w) ⩾ 0`; for `Φ ≡ −1` the
  inequality contradicts the dimension condition.
- **Effect on the project.** `LinearSieveMain.partial_summation` (Brief 81)
  assumes `Φ(w) ⩾ 0`; it holds in every use, including the main-term bounds that
  Brief 82's assembly consumes.
- **Found in.** Brief 81 (relied on in Brief 82). Original entry: "Source
  notes", "2026-12-23 — arXiv 2007.08774, Lemma 7: the hypothesis `Φ(w) ⩾ 0`
  (Brief 81)", written in Brief 82's T0.

### S6. Matomäki–Shao, Hypothesis 6.3(2): the coprimality condition of part (2)

- **Source.** Matomäki–Shao [MS2017], Hypothesis 6.3, p. 15, and the switched
  sieve of §A.4, p. 32.
- **Issue.** The source is correct. Part (2)'s coprimality condition excludes no
  modulus at the instance `L₁(n) = n + 1`, `L₂(n) = 2n + 3`, while the project's
  registration of `almostPrimeDistribution_obligation` filters to odd moduli,
  and the switched sieve needs even moduli.
- **Effect on the project.** The registration is still implied by the print, but
  it is not what the switched sieve consumes; `switchedDistribution_obligation`
  (Brief 75) includes even moduli, and Brief 76 proves it from Siegel–Walfisz.
- **Found in.** Brief 74. Original entry: the same Brief 74 entry as S1, first
  paragraph.

### S7. Koukoulopoulos, GSM 203, Theorem 12.4: the exceptional term

- **Source.** GSM 203, Theorem 12.4, book p. 121 (PDF index 131), and its proof,
  p. 122 (PDF index 132); compared with Davenport, *Multiplicative Number Theory*,
  ch. 20, (9), p. 123.
- **Issue.** The statement prints the main term as `(x − χ₁(a)x^{β₁})/φ(q)`. The
  proof ends at `x/φ(q) − χ₁(a)x^{β₁}/β₁ + R` (the display also omits the factor
  `1/φ(q)` on the `β₁` term, which orthogonality supplies), and no step passes from
  `x^{β₁}/β₁` to `x^{β₁}`. The difference, `χ₁(a)x^{β₁}(1/β₁ − 1)/φ(q)`, is
  `≍ x/(φ(q) log x)` for an exceptional zero with `1 − β₁ = 1/log x`, which
  Theorems 12.3 and 12.8 do not exclude when, for instance, `q ≍ (log x)³`; it is
  then not `O(x e^{−c₂√log x})`. So the printed form does not follow, uniformly in
  `q`, without an extra input bounding `(1 − β₁)x^{β₁−1}` (it is not shown false).
  Davenport's (9) has the `x^{β₁}/(φ(q)β₁)` form.
- **Effect on the project.** Brief 88's E3 and E4 (`PerronShift.lean`) use the
  `x^{β₁}/β₁` form, which the residue gives; the derivation is §45.0 of
  `sg_character_large_sieve.md`. For Siegel–Walfisz the two forms agree up to the
  error once Siegel's theorem bounds `x^{β₁}` (Stage A).
- **Found in.** Brief 88 (WS0); the concern was raised in the brief and checked
  independently at the page.

### Page citations

The wrong GSM 203 page citations in frozen files (Theorem 26.4, Corollary 13.4,
Theorem 12.1) are errors in project documents, not in the source; they are in
the entries of Brief 66 and Brief 68 above, which this section does not repeat.

### S8. Goldston–Graham–Pintz–Yıldırım: the `2p + 1` form attributed to the method

- **Source.** [9] of the paper, read as arXiv:0803.2636v1, p. 2 (the IMRN version
  was not opened).
- **Issue.** Not an error. The introduction states that Chen's method, citing
  Halberstam–Richert ch. 11, gives infinitely many primes `p` with `2p + 1`
  prime or a product of two distinct primes. It is an attribution to the
  method, not a theorem proved or stated with proof in [9]. No opened source
  states the `2p + 1` form as a separate theorem. Matomäki–Shao, Theorem 6.4
  (arXiv:1512.03213v2, p. 16), is a general two-linear-form Chen theorem, but it
  is conditional on their Hypothesis 6.3, which they do not verify for
  `(n, 2n + 1)`.
- **Effect on the project.** "The result is known" for the endpoint
  `exists_prime_almostPrime_two_mul_add_one` rests on the method. The README,
  STATUS and ENDPOINTS sentences are qualified (entry below). Details: §3.1 of
  `docs/fidelity_audit.md`.
- **Found in.** Brief 91 (WS3).
- **Amended 2026-12-24 (Brief 92).** A reproduction of the general theorem has
  been found and opened: Garcia–Luca–Shi–Udell, J. Number Theory 208 (2020),
  Theorem 6, pp. 408–409, attributed there to Friedlander–Iwaniec, *Opera de
  Cribro*, Theorem 25.11 ([3] of the paper). For pairwise coprime a, c ≥ 1 and
  b ≠ 0 with 2 ∣ abc, it bounds below the number of primes p ≤ t with
  ap + b = cs, where s has at most two prime factors, each larger than t^{3/11}.
  The case (a, b, c) = (2, 1, 1) satisfies every hypothesis and implies the
  endpoint, provided "at most two prime factors" counts with multiplicity (P₂,
  the standard sense for Chen-type theorems). The 2020 paper does not settle
  that, so it is to be confirmed in *Opera de Cribro*, which has not been opened
  on the project; the statement is taken from the 2020 reproduction. The
  endpoint is therefore a known theorem, with a citable statement, under that
  proviso. The Lean endpoint states infinitude only, not the lower bound and not
  the size condition. The first paragraph of S8 stands as a record of Brief 91.
  Details: §3.1.1 of `docs/fidelity_audit.md`.

S1–S7 were re-read against the sources in Brief 91 and stand as recorded. No
further misprint was found in the sources opened for the audit.

## 2026-12-24 — Brief 91: corrections from the statement-fidelity audit

Living documents corrected (WS5 of `docs/fidelity_audit.md`, §6):
- **`docs/STATUS.md` §1, the Brun survivor bound.** "This is the project's only
  unconditional lower bound" has been false since Brief 90. It now says the Brun
  bound is the only unconditional lower bound for sieve survivors, and was the
  only unconditional lower bound until Brief 90.
- **`docs/STATUS.md`, "Chen-chain pieces proved outright".** "No positive
  Chen-weighted count is proved" is a Brief 71 snapshot. It is now marked as
  such, with a pointer to Briefs 82–90.
- **`README.md`, the history list.** "The first explicit `x/(log x)^2` upper
  bounds" now reads "the project's first", so it cannot be read as a priority
  claim.
- **The endpoint's "known".** In `README.md` "Current status",
  `docs/STATUS.md` §1 and `tools/gen_endpoints.py` (hence `docs/ENDPOINTS.md`),
  "a known theorem" and "the result is known" now say known as a consequence of
  Chen's method (S8).

Points about the paper, for the reviewer. The paper is not edited by the
builder.
- **Theorem 38's remark, "which is known [1, 9]".** [9] attributes the result
  to the method, and [1] was not opened.
- **Theorem 41's remark, "the result is known (Chen's method, …)".** It has no
  citation; paper §4 has the accurate form.
- **Theorem 15's "explicit c".** It is `∃ c` in Lean.
- **Theorem 19 in §10.** §10 lists `chen_exception_dominance_witnessed`, whose
  Prop is trivially satisfiable (any `z` growing faster than `(log x)²` works).
  The exact statements are `chenWitnessZ_tendsto` and
  `chenWitness_dominance_eventually`.
- **Theorem 22's "in fact NQ + Q(Q + 1)/2".** It is not a stated Lean result.
  It follows from `perModulus_coprime_variance_le`.
- **Theorem 18.** The Lean count is restricted to `2p + 1` coprime to the primes
  below `z`.

The brief cites the reviewer's audit without its `independent_scoring/` folder.
The file is at `review/independent_scoring/hypothesis-fidelity-audit.md`, and it
is not edited.

## 2026-12-24 — Brief 92: the endpoint's citation

Source note S8 is amended (above): Friedlander–Iwaniec, *Opera de Cribro*
Theorem 25.11, as reproduced by Garcia–Luca–Shi–Udell (2020), Theorem 6,
specialises at (a, b, c) = (2, 1, 1) to the endpoint, provided "at most two prime
factors" counts with multiplicity. Living documents corrected:
- **`README.md` "Current status", `docs/STATUS.md` §1 and
  `tools/gen_endpoints.py` (hence `docs/ENDPOINTS.md`).** "Known as a consequence
  of Chen's method; no opened source states it as a separate theorem" (Brief 91)
  is replaced by the citation, with the multiplicity proviso, the statement that
  the primary source has not been opened, and the statement that the
  formalisation proves the infinitude only, not the lower bound or the size
  condition on the prime factors.
- **`docs/fidelity_audit.md`.** §3.1.1 records the source at the page. Theorem
  38's relation, and that of Theorem 41's endpoint half, change from related only
  to source implies paper, with the proviso. The Brief 91 text is kept and marked
  as superseded.

Points about the paper, for the reviewer (paper v48 is not edited by the
builder):
- **Theorem 38's remark.** "Known as a consequence of Chen's method [9] rather
  than stated as a separate theorem in the sources we opened" can now cite
  [3, Theorem 25.11] via the 2020 reproduction, with the proviso.
- **Theorem 41's closing paragraph.** "No source we opened states it for 2p + 1
  as a separate theorem" is no longer accurate: Theorem 6 of the 2020 paper
  states the general linear-form theorem, of which 2p + 1 is the case (2, 1, 1).
  Its remark on Halberstam's account [11] still stands.
- **References.** The 2020 paper (S. R. Garcia, F. Luca, K. Shi and G. Udell,
  J. Number Theory 208 (2020), 400–417) is not yet in the list. [3] is already
  *Opera de Cribro*.

## 2026-12-24 — Brief 93: the endpoint's count is formalised

Brief 93 formalises the count: `chenCount_lower`, with no premises, gives at least
`vConst·2e^γ/1600 · X/(log X)²` primes `p ∈ (X, 2X]` with `Ω(2p + 1) ⩽ 2` and every prime
factor of `2p + 1` at least `X^{1/10}`, for all large `X`. The constant is explicit; the
threshold `X₀` is ineffective.

Living documents corrected. Each said that the formalisation proves the infinitude only,
or that the Lean endpoint states infinitude only. That was accurate at Brief 92 and is
superseded by the count, with the size condition `X^{1/10}` rather than the source's
`t^{3/11}`:
- `README.md` "Current status";
- `docs/STATUS.md` §1;
- `tools/gen_endpoints.py` (hence `docs/ENDPOINTS.md`, which also lists the new current
  endpoints);
- `docs/RELEASE_CANDIDATE.md` §5;
- `docs/fidelity_audit.md` §3.1.1, where the Brief 92 text is kept and marked as
  superseded in part.

The Brief 92 entry above, and the amendment to S8, stand as records of Brief 92.

Points about the paper, for the reviewer. Paper v49 is not edited by the builder.
- **Theorem 41's statement** asserts infinitude only. The count (`chenCount_lower`), with
  explicit `K = vConst·2e^γ/1600` and ineffective `X₀`, could be added as a further
  consequence. It would state `X^{1/10}`, not `t^{3/11}`.
- **The closing paragraph after Theorem 41** says that the Lean endpoint states
  infinitude only, and not the lower bound or the size condition. It is now superseded:
  the lower bound is formalised in dyadic and cumulative forms, and the size condition is
  formalised only at `X^{1/10}`.
- **The abstract's endpoint sentence**, "there are infinitely many primes p for which 2p +
  1 has at most two prime factors", could add the count of order `X/(log X)²` with an
  explicit constant and an ineffective threshold.
- **§10** should list `chenCount_lower`, `chenCount_lower_plain`, `chenCountUpTo_lower`
  (and `chenCountUpTo_lower_exists`), `dyadicWeighted_ge_quant` /
  `dyadicWeighted_ge_quant_proved`, `dyadicWeighted_sub_exc_le` and
  `exists_prime_almostPrime_two_mul_add_one_of_chenCount`. The fidelity map already maps
  the count to Theorem 41 as a consequence.

## 2026-12-25 — Brief 96: reference [18] of the paper (v52)

Paper v52's reference 18 reads "J. Théor. Nombres Bordeaux 18 (2006), 147–187". The page
range is wrong. The journal's record on Numdam
(`https://www.numdam.org/articles/10.5802/jtnb.538/`, opened 2026-12-25) gives:

> B. Green and T. Tao, Restriction theory of the Selberg sieve, with applications,
> J. Théor. Nombres Bordeaux 18 (2006), no. 1, 147–182. DOI 10.5802/jtnb.538.

Authors, title, volume and year are correct. The end page is 182, not 187. The arXiv
listing (math/0405581v2) says only "to appear" and gives no page range. For the reviewer
to apply; the builder does not edit the paper.

## 2026-12-27 — Brief 111: `wellFactorableLevel_obligation` is false as encoded (a finding, not a change)

**Finding.** `wellFactorableLevel_obligation θ` (`WellFactorableHyp.lean`) begins
`∀ ε : ℝ, 0 < ε → ∃ μ : ℝ, 0 < μ ∧ μ < θ - ε ∧ …`. For ε ≥ θ no such μ exists, so the statement is
false for **every** θ. Checked in scratch (`tmp/notH.lean`, not in the library): taking
`ε = |θ| + 1` refutes it. Paper v58's Hypothesis (WF<sub>θ</sub>) ("For every ε > 0 there is μ
with 0 < μ < θ − ε") has the same defect. Iwaniec's Theorem 1 (Acta Arith. 37, p. 309) has
`0 < ε < 1/3`, which the encoding dropped.

**Consequence.** Every theorem with `wellFactorableLevel_obligation` as a premise
(`chenMainGenWF_lower`, `chenMain311WF_lower`, `chenCount311_lower_of`,
`chenCount311_lower_of_omega`, `chenCount311_lower_of_margin`, `chenCount311_lower_named`) is
vacuously true as stated. The brief-by-brief honesty framing ("conditional on an open hypothesis")
is therefore not yet the true state: the *intended* hypothesis is open, the *encoded* one is
refutable.

**Candidate correction, not adopted** (notes §66.1): restrict to `0 < ε < θ` (or `ε ≤ 1/3`). The
library uses the hypothesis only at ε = (θ − θ′)/2 = 1/2000 (`ChenMainTermsWF.lean`), so the
consumers would go through unchanged. Neither `WellFactorableHyp.lean` nor the paper was edited;
the frozen fingerprint pins the statement, so any adoption is a new declaration alongside, decided
by the reviewer and Alby.

**Smaller wording points (paper v58, for the reviewer):** "weighted count of primes" in
Hypothesis (WF<sub>θ</sub>) describes an unweighted count (only the main term is log-weighted);
x is an integer in the Lean.

## 2026-12-27 — Brief 111, second finding: `H` as encoded asks for more than the opened fixed-class theorems give

**Finding.** Notes §66.1. Beyond the quantifier defect above, `wellFactorableLevel_obligation θ`
is a bilinear-in-the-moduli statement at **one** split with **arbitrary** coefficients, at the
effective level `θ − ε = 0.5795`. The opened single-split theorems, BFI I Theorem 8 (p. 208:
`θ₁ + θ₂ < 29/56`) and Maynard I Theorem 1.1 (p. 3: total level at most `11/21`), stop at
`0.518` and `0.524`. The well-factorable theorems (BFI I Theorem 10, `4/7`; Maynard II
Theorems 1.1 and 1.2, `3/5` and `7/12`; Lichtman 2309.08522, `66/107`) concern weights
factorable at every split, a different class, and their proofs choose the split per piece. The
intended hypothesis, Iwaniec's remainder for **his own** coefficients at a split of the user's
choice (Acta Arith. 37, Theorem 1, p. 309), is weaker than the encoded one; whether a published
theorem covers those coefficients for the lower-bound weights at `0.5795` is not settled.

**Not changed.** No library declaration, no paper text. Candidate corrections C1 (`ε < θ`) and
C2a/C2b are in notes §66.1, labelled "not adopted"; the paper's Hypothesis (WF<sub>θ</sub>) is
for the reviewer.


## 2026-12-27 — Brief 112: candidate C1 adopted; the repair is by addition

**What changed.** Notes §67. The first Brief 111 finding (the quantifier defect: `ε` unrestricted)
is repaired by **addition**. `wellFactorableLevel_obligation_false` records that the encoded
hypothesis is false for every `θ`. The corrected `wellFactorableLevelBounded_obligation` is the
old body with `ε < θ` added (candidate C1; C2a and C2b are not adopted). Theorem 42's Lean
endpoint is now `chenCount311_lower_of_bounded` (and `_omega`), conditional on
`wellFactorableLevelBounded_obligation (29/50)`, which is open. The corrected statement is true at
every level `θ ≤ 1/2` (`wellFactorableLevelBounded_of_le_half`), so it is satisfiable; that is
not a result at `29/50`.

**Not changed.** `WellFactorableHyp.lean`, `ChenMainTermsWF.lean`, `ChenCount311.lean`,
`ChenAssemblyL.lean`, `IwaniecInstance.lean` and every other existing declaration are untouched.
The old declarations (`wellFactorableLevel_obligation`, `chenMainGenWF_lower`,
`chenMain311WF_lower`, `chenCount311_lower_of_margin`, `chenCount311_lower_of`,
`chenCount311_lower_of_omega`) stay as frozen records of the defect; theorems that take the old
obligation are vacuously true as stated and are listed as superseded in `docs/ENDPOINTS.md`.

**For the reviewer.** The paper v58's Hypothesis (WF<sub>θ</sub>) and Theorem 42 carry the old
wording; the fidelity map now points them at the new declarations, so the catalogue's quoted
wording differs from the Lean until the paper is revised (v59). Not edited here.

**The audit.** `docs/hypothesis_audit.md`: no other open hypothesis was refuted; no row there is a
verification.

## 2026-12-27 — Brief 114: §68.3's exact-density rows at level 4/7

**What changed.** Notes §69.5. §68.3 reported the largest exponent at level `4/7` as `17/63` (full
budget) and `31/114` (positive), both for the exact switched density, and concluded that the model's
best exponent at that level is below `3/11`. Those two rows were produced by `frontier.py`'s
`alpha_max_lv` with `spec = None`, which evaluates the margin with a coarse `n = 100` interval
enclosure; the reported margins are valid lower bounds but the search stops early. With `n = 3200` the
exact-density margin at `(α, L) = (3/11, 4/7)` is `⩾ 0.000229`, positive, and the exact positive frontier
is about `α ≈ 0.27285` (full budget about `0.27023`). The two grid rows (`27/101`, `10/37`, formal grid
`1/400`, `Tc = 201/200`) are unaffected.

**Not changed.** §68.3 itself (a section of a living document, left as written); every Lean
declaration; the obligation baseline; the fingerprints. `H₂` is open at `29/50` and at `4/7`.
