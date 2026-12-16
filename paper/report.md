# Mapping mathematics with an AI: extraction, alignment and machine-checked transfer testing

Technical report of the Math Atlas project, Briefs 1 to 9.

Every quantitative claim in this report cites the repository file the number
comes from; the citation table is in Appendix A. Nothing was recomputed for
this document. The project repository is
<https://github.com/Alby2007/mapematics>.

## 1. Question and approach

Can an AI extract the dependency structure of a mathematics textbook well
enough that the result is useful, and can the map it builds be used to say
new, true things about mathematics?

The approach taken here is to treat mathlib, the Lean mathematics library,
as a machine-checked reference ontology. A textbook's dependency structure
is extracted by an AI reading the text; the extracted concepts are aligned
to mathlib declarations; and the alignment lets mathlib act as an
independent witness: extracted edges can be checked against mathlib paths,
extracted statements can be re-proved in Lean, and translations of results
across disciplines can be tested by machine for truth.

Three design rules were enforced from the start and sharpened after each
independent review:

1. **Machine checking over plausibility.** Whenever a number can be backed
   by a Lean compilation, a null model, or a seeded comparison, it is.
2. **Independent review.** A different AI model scores samples of the
   alignment and the outputs against holdout lists written before the work
   exists and kept private until scoring. The reviewer is an AI, not a
   human mathematician; see Section 5.
3. **Pre-registration.** For the discovery experiments, dictionaries,
   candidate lists and ranking formulas are frozen in tagged commits before
   any truth test, and the freeze order is enforced by tests.

## 2. Pipeline

The pipeline has six stages, each developed and repaired across briefs.

**Extraction (Brief 1).** The AI reads Judson's *Abstract Algebra: Theory
and Applications* (GFDL) chapter by chapter and records, for every
theorem-like block, which earlier concepts and results its statement and
proof depend on: 693 LLM edges over 107 theorem-like blocks of the group
theory chapters (`docs/findings.md`). A second, independent textbook,
Ernst's *An Inquiry-Based Approach to Abstract Algebra* (CC BY-SA 4.0), was added in Brief 5 as a control
author.

**Concept layer (Brief 2).** Extracted terms and results are merged into a
concept graph, concepts are aligned to mathlib declarations, and the
textbook edges are lifted onto mathlib's dependency graph. Alignment
quality is measured on seeded 40-item samples scored by the independent
reviewer.

**Lean checks (Briefs 3-6).** For a sample of aligned rows, the textbook
statement is written in Lean and proved against the pinned mathlib, with a
hypothesis audit comparing the formal statement's assumptions to the
textbook's. `verified_full` means the formal statement is faithful;
`verified_partial` records lost or strengthened hypotheses.

**Scoring with null models (Briefs 2, 4-6).** Every headline agreement
number is reported next to a null: same source concepts, random targets
earlier in the book, matched out-degree, fixed seed.

**Analogy detection (Briefs 4-6).** Three detectors: statement-similarity
over textbook sentences, structural similarity over the dependency graph,
and a mathlib-side detector over declaration statements. In textbooks,
analogies also appear as proof dependencies of the form "as for groups";
a proof-reuse detector captures those.

**Discovery (Briefs 7-8).** A dictionary of concept pairs across
disciplines is frozen; results about one side are translated into the
other, gated for well-formedness and circularity, frozen with rankings,
and then tested, first by `exact?` retrodiction, then by proof and
disproof attempts.

## 3. Results

### 3.1 Textbook dependencies are confirmed by mathlib far above chance

For each edge of the extracted Judson concept graph restricted to the 138
aligned concepts, Brief 2 asked whether a mathlib dependency path exists
between the aligned declarations (`docs/findings-2.md`):

| metric | real | null baseline |
|---|---|---|
| mathlib path of length 1 exists | 37.8% | 6.2% |
| length at most 2 | 38.7% | 6.9% |
| mathlib direct edges Judson has | 20.8% | 3.0% |

The extraction beats the null by a factor of about 6 on both metrics. Hop
depth saturates at 2: almost everything a longer path confirms is already
confirmed by a direct edge, so the hop-1 number is the honest one. The
same file records the negative side: 62% of aligned Judson edges have no
mathlib path at all, and the disagreement is structured (mathlib's
typeclass discipline merges concepts the textbook keeps apart), not
random.

Lean verification backs the alignment itself: in the fields pipeline,
15 of 15 sampled Lean checks verified against the pinned mathlib (10
verified_full, 5 verified_partial under the audited vocabulary) with the
hypothesis audit separating faithful checks from partial ones
(`docs/findings-6.md`).

### 3.2 Two independent authors produce the same dependency structure, and agreed edges are the reliable ones

Brief 5 compared Judson's and Ernst's extracted dependency graphs on their
shared coverage. The consensus structure is far above chance
(`docs/findings-5.md` and the reviewer's rescoring in
`review/independent_scoring/brief-5-scoring-results.md`): 73 consensus
edges against a null mean of 15.4 (null maximum 26). The confirmation
rates (how often an extracted edge is mathlib-confirmed, within 3 hops)
are 56.2% for consensus edges, 55.6% for Judson-only edges, and 14.7% for
Ernst-only edges. After the Brief 6 cleanup with per-hop nulls
(`review/independent_scoring/brief-6-scoring-results.md`): consensus
60.0% versus a 3.0% null at hop 1, Judson-only 57.4%, Ernst-only 18.4%,
over 80 consensus edges.

The interpretation the numbers support: an edge two independent authors
both extract is mathlib-real at the same rate as the stronger single
author, but a weak-author-only edge is right barely one time in six.
Consensus is a reliability filter, not a reliability boost; that is the honest
statement of the claim.

### 3.3 Statement-similarity analogy detection survives a change of author for core concepts

Brief 4's statement-similarity detector placed 5 distinct gold-standard
analogies in its top 10 within one author
(`review/independent_scoring/brief-4-scoring-results.md`, sample space
57,800 group/ring concept pairs). Brief 5 reran it across authors
(`review/independent_scoring/brief-5-scoring-results.md`): for the core
definitions: kernel (rank 2 in the Judson-groups x Ernst-rings run,
rank 1 in the reverse), isomorphism (ranks 9 and 3), homomorphism (44 and
20), subgroup/subring (89 and 386), normal subgroup/ideal (81 and 511),
the detection survives the change of author within roughly the top 0.5%
of pairs. Theorem-level matches driven by one author's mirrored wording
drop to ranks 46-1,416 across authors: those were largely a single-author
artifact, and the claim is restricted to core concepts accordingly.

The structural detector failed its null model (the review agrees with the
project's own null: hub-degree coincidence explains its top ranks), and
the mathlib detector put no gold pair in its top 30 in any run. Both are
negative results, reported as such in Section 4.

The textbook-specific form of analogy is proof reuse: Judson's cross-
discipline proof edges of the form "as for groups" are tier-A analogies
in 4 of 11 cases (`review/independent_scoring/brief-4-scoring-results.md`),
and the proof-reuse detector's top 4 are all gold tier-A pairs (kernel,
canonical homomorphism, first isomorphism theorem, quotient).

### 3.4 Dictionary translation lands on real mathlib theorems, and the failures are machine-checkable

Brief 8 froze an 18-pair dictionary (10 tier-1 cross-author-evidenced,
8 tier-2 agent-justified) and 102 hand-written candidate translations,
then ran `exact?` on every candidate (`docs/findings-8.md`):

| tier | n | known | circular | not known | rate |
|---|---|---|---|---|---|
| tier 1 (cross-author) | 51 | 31 | 2 | 18 | 0.61 |
| tier 2 (agent-proposed) | 36 | 11 | 1 | 24 | 0.31 |
| all | 102 | 48 | 3 | 51 | 0.47 |

After the agent phase reclassified existential-packaged misses, 67 of 102
candidates were found to exist in mathlib in some form. The ranking did
not separate hit rates (top 0.75 versus baseline 0.70).

Two genuine, machine-checked analogy breaks were found. Both are known
results in the mathematical literature that the pipeline found again;
neither is a new discovery (`docs/findings-8.md`, proofs in
`lean/predictions_v2/agent/`):

1. **Units of a finite ring need not be cyclic.** `(ZMod 8)ˣ` is the
   Klein four group: every unit squares to 1 but the group has order 4.
   The finite-field to finite-ring transfer breaks exactly at cyclicity
   of units (`t-fin-1_disproof.lean`).
2. **A surjective ring homomorphism with nonzero kernel can still have
   isomorphic domain and codomain**: the shift endomorphism of the
   sequence ring `ℕ → ZMod 2` is surjective with nonzero kernel while the
   ring is trivially self-isomorphic: a non-Hopfian ring
   (`s-kernel-iso_disproof.lean`). The independent reviewer calls this
   the best result of the brief
   (`review/independent_scoring/brief-8-scoring-results.md`).

Two further Brief 8 disproofs were scored by the reviewer as refuting
mistranslations rather than genuine statements; they are corrections, not
results, and are in Section 4.

### 3.5 Alignment precision under independent review

Every alignment version was sampled (40 items, seeded, hash-pinned) and
scored by the independent reviewer:

| alignment | precision | high-confidence precision | file |
|---|---|---|---|
| group theory v1 | 27/40 (68%) | n/a | `review/alignment_sample.claude.md` scored by `scripts/score_review.py` |
| group theory v3 | 34/40 (85%) | 23/23 | `review/alignment_sample_v3.claude.md` scored by `scripts/score_review.py`; high-confidence row in `review/independent_scoring/brief-4-scoring-results.md` |
| ring | 25/40 (62%) | 18/25 (72%); 22/25 (88%) excluding unity-convention items | same |
| Ernst to mathlib | 30/40 (75%) | 26/33 (79%) | `review/independent_scoring/brief-5-scoring-results.md` |
| Ernst to Judson v1 / v2 | 17/30 (57%) / 29/30 (97%) | n/a | same |
| fields v1 | 28/40 (70%) | 18/21 (86%) | `review/independent_scoring/brief-6-scoring-results.md` |
| fields v2 | 34/40 (85%) | n/a | `review/independent_scoring/brief-7-scoring-results.md` |
| fields v3 | 32/40 (80%) | n/a | `review/independent_scoring/brief-8-scoring-results.md` |

### 3.6 Brief 9: generalisation mining, first pass

Brief 9 (post-dating the main narrative of this report) tried a new
direction: instead of asking whether the map predicts mathematics that
exists, it asked where mathlib results could be stated more generally and
where they cannot. Weakening operators (typeclass weakenings, hypothesis
drops) were frozen, applied to aligned declarations, gated, and tested.
The independent scoring of that brief
(`review/independent_scoring/brief-9-scoring-results.md`) is blunt, and
its verdict is reported here as it stands:

- **What held up.** The one non-trivial machine-verified refutation:
  "every subgroup of a commutative group is normal" fails for groups in
  general, witnessed by the order-2 subgroup generated by a transposition
  in S3. Three further valid but trivial refutations. The correction
  pipeline itself (retests, rescoring, regression file) was scored as
  correct.
- **What was corrected.** All four claimed `upstream_gap` generalisations
  are restatements of the axioms of a congruence taken from
  compiler-generated auxiliary declarations, counted twice: zero genuine
  contributions. One of five refutations was invalid (an instance-synthesis
  failure is not a counterexample). The map-guided versus blind comparison
  measured where the agent spent its time, not the map: on the only tier
  where both arms received equal treatment, the rates are 2/20 against
  2/64 (one-sided Fisher p = 0.24), a null. A "key finding" that the
  finite Boolean algebra classification theorem is missing from mathlib
  is false; the theorem exists and was in the project's own extraction.
- **The methodological yield.** Typeclass weakening cannot express the
  interesting analogy breaks (the polynomial root bound was generated and
  then silently rejected by the well-formedness gate because
  `Polynomial.roots` needs a commutative domain); effort allocation in a
  guided-versus-blind comparison has to be pre-registered; findings
  tables drifted from their own Lean files. Brief 10 rebuilds the
  experiment around those three lessons.

## 4. Negative results and corrections

This section matters as much as the results. Each entry is a correction
the independent review process made; numbers are before/after.

1. **The self-check measured name resolution, not extraction.** Brief 1's
  recall of xref-cited dependencies was 26/26 = 1.00, but the caveats in
  `docs/findings.md` itself note the theorem names survive in the stripped
  text, so the measurement is a lookup, and one chapter's authoring was
  not cleanly blind. The headline extraction-quality numbers are the
  mathlib-null comparisons of Section 3.1, not this recall figure.
2. **The structural analogy detector failed its null.** Its ranking is
  explained by hub-degree coincidence; it was retained in the combined
  ranking anyway in Brief 4, which made the combined detector *worse*
  than statement alone (3 gold in the top 30 versus 6). Correction: the
  combined ranking was dropped as evidence in
  `review/independent_scoring/brief-4-scoring-results.md`.
3. **The mathlib analogy detector passed its null but finds nothing.** No
  gold pair in the top 30 of any run, in any brief. Passing a generic
  null does not mean a detector finds analogies
  (`review/independent_scoring/brief-5-scoring-results.md`).
4. **The unity-convention mislabels.** Judson's rings need not have 1;
  mathlib's do. Core ring concepts were labelled `exact` at 0.95
  confidence although `NonUnitalRing` exists. Ring high-confidence
  precision is 18/25 (72%) as scored, 22/25 (88%) excluding the unity and
  generality items (`review/independent_scoring/brief-4-scoring-results.md`).
5. **A stale review sample measured nothing.** The fields v1 sample
  reused generated files; corrected in later versions (decisions log,
  `docs/decisions.md`).
6. **The circular Brief 7 "hit".** transfer-t19, reported as the one
   genuine hit of the first discovery experiment, is vacuous: its
   dictionary pair maps both sides to the same declaration, so exact?
   found the source theorem itself. The 4 unification "known" outcomes of
   the same brief are likewise vacuous. Corrected count of genuine Brief
   7 prediction outcomes: **zero** real predictions tested, not one
   (`review/independent_scoring/brief-7-scoring-results.md`).
7. **The Brief 7 disproof refuted a statement created by a bug.**
   structural-t20 dropped the `IsAlgClosed` hypothesis in substitution;
   the disproof is real Lean but marks a generator bug, not an analogy
   boundary (`review/independent_scoring/brief-7-scoring-results.md`).
8. **Two Brief 8 disproofs refuted mistranslations, not analogies.**
   u-closure-induction drops the second argument's induction hypotheses
   by construction; u-semiconj claims a distribution over ring operations
   that mathlib's semiconjugation lemmas never assert. Both are rescored
   `ill_formed_after_test`, reducing the genuine Brief 8 analogy-break
   count from 4 to 2
   (`review/independent_scoring/brief-8-scoring-results.md`).
9. **The "mathlib boundary" in the dimension cluster was an import-scope
   artifact.** The report that `StrongRankCondition` is unavailable for
   commutative rings is wrong: `commRing_strongRankCondition` exists in
   mathlib; the check files did not import it. The affected candidates
   are retested in Brief 9 Part A
   (`review/independent_scoring/brief-8-scoring-results.md`).
10. **Unfaithful Lean checks.** Across briefs: an added surjectivity
    hypothesis in the Ernst first-isomorphism witness; the splitting-field
    uniqueness check verifying an internal implementation equivalence;
    the tower-law check verified_full while missing the finite-extension
    hypothesis; the Galois-group-order check assuming IsGalois in place
    of the textbook's hypothesis. Each was corrected to partial or
    re-proven in the version after its review (reviews in
    `review/`, scoring in `review/independent_scoring/`).
11. **Retrodiction expectations inverted.** The pre-registered expectation
    was that agent-proposed (tier-2) pairs would retrodict better; they
    retrodicted at 0.31 against tier-1's 0.61. The reviewer notes the
    confound: tier 1 is all group/ring, where mathlib's API is
    systematically mirrored, while tier 2 includes riskier generalisations
    (`review/independent_scoring/brief-8-scoring-results.md`).
12. **Book-to-book alignment was initially poor.** Ernst-to-Judson v1
    scored 17/30 (57%); after the matching rules were repaired, v2 scored
    29/30 (97%), the largest single-version precision change in the
    project (`review/independent_scoring/brief-5-scoring-results.md`).

## 5. Limitations

1. **Corpus.** One main textbook (Judson) plus a second author (Ernst)
   for group/ring only. Fields and order theory have no second author, so
   single-author channels can rank but not admit evidence on their own
   (the Brief 8 evidence rule).
2. **The reviewer is a different AI model, not a human mathematician.**
   Review precision numbers measure inter-model agreement, not truth;
   the holdout lists are AI-written too. Human review has not been
   obtained for any part of this project.
3. **The blind second-model checks were never run.** No
   `ANTHROPIC_API_KEY` was present in the environment for any brief, so
   the blind-check protocol of Brief 3 Part F was skipped every time.
4. **mathlib is pinned to one commit** for the pipeline (the Lean
   toolchain is fixed for reproducibility); Brief 9 begins checking
   discovery-relevant claims against current mathlib master.
5. **Scope.** The mapped mathematics is undergraduate group theory, ring
   theory, fields and, from Brief 9, order theory; nothing in this report
   generalises beyond that scope.
6. **Extraction is single-pass.** The textbook dependency extraction was
   authored once per chapter; no multi-sample agreement or extraction
   confidence was measured.

## 6. Reproducibility

Repository: <https://github.com/Alby2007/mapematics>. Tags: `brief-8`
(final Brief 8 state), `brief-8-freeze-dictionary` (`f81a146`),
`brief-8-freeze-candidates` (`c4b1fe7`), `group-theory-v3.1`, and
`report-v1` for this document. The pre-Brief-8 history was rewritten once,
before the first push, to remove three regenerable blobs over 100 MB;
`docs/history-rewrite.md` maps old hashes to new ones. Large regenerable
outputs (extractions, mathlib scope) are not in git; they are in the
private Hugging Face dataset `cybercatcatcher/mapematics-data` with a
checksum manifest at `data/MANIFEST.md`. The mathlib pin and toolchain
are recorded in `lean/`; extraction caches in `cache/`; every frozen
artifact carries a sha256 recorded in `docs/decisions.md`. Test suite:
141 passed, 1 skipped at the `brief-8` tag, including freeze-ordering,
circularity-fixture, and credential-scan tests.

## Appendix A: citation table

| number in this report | source file |
|---|---|
| 693 edges, 107 blocks, 26/26 recall | `docs/findings.md` |
| 37.8% / 6.2%, 38.7% / 6.9%, 20.8% / 3.0%, 62% | `docs/findings-2.md` |
| 138 aligned concepts | `docs/findings-2.md` |
| 73 consensus edges, null mean 15.4, max 26 | `review/independent_scoring/brief-5-scoring-results.md` |
| 56.2% / 55.6% / 14.7% confirmation | same |
| 60.0% / 3.0% / 57.4% / 18.4%, 80 consensus | `review/independent_scoring/brief-6-scoring-results.md` |
| 57,800 pairs; 5 gold in top 10; 6 in top 30 | `review/independent_scoring/brief-4-scoring-results.md` |
| cross-author ranks (2, 1, 9, 3, 44, 20, 89, 386, 81, 511, 46-1416) | `review/independent_scoring/brief-5-scoring-results.md` |
| 4 of 11 proof edges tier-A; proof-reuse top 4 gold | `review/independent_scoring/brief-4-scoring-results.md` |
| 51/31/2/18, 36/11/1/24, 102/48/3/51; 0.61, 0.31, 0.47 | `docs/findings-8.md` |
| 67 of 102; 0.75 vs 0.70 | `docs/findings-8.md` |
| 18-pair dictionary, 10/8 tier split | `docs/findings-8.md` |
| alignment precisions (23/23, 25/40, 18/25, 22/25) | `review/independent_scoring/brief-4-scoring-results.md` |
| alignment precisions (30/40, 26/33, 17/30, 29/30) | `review/independent_scoring/brief-5-scoring-results.md` |
| alignment precisions (28/40, 18/21) | `review/independent_scoring/brief-6-scoring-results.md` |
| alignment precision (34/40) | `review/independent_scoring/brief-7-scoring-results.md` |
| alignment precision (32/40) | `review/independent_scoring/brief-8-scoring-results.md` |
| 141 passed, 1 skipped | `docs/decisions.md` |
| 27/40 (68%) group v1 precision | `review/alignment_sample.claude.md` via `scripts/score_review.py` |
| 34/40 (85%) group v3 precision | `review/alignment_sample_v3.claude.md` via `scripts/score_review.py` |
| Brief 9 scoring verdicts (0 of 4 gaps, p = 0.24, 2/20 vs 2/64) | `review/independent_scoring/brief-9-scoring-results.md` |
| 15 of 15, 10 verified_full, 5 verified_partial | `docs/findings-6.md` |
| freeze hashes f81a146, c4b1fe7 | `docs/decisions.md` |
