# Findings

## Layer-2 self-check: extraction with `<xref>` tags stripped

Layer 2 was run twice from the same cached agent responses: once with the
`<xref>` tags visible in the input (`with_xrefs`) and once with them stripped
(`without_xrefs`). Numbers below are produced by `extract/judson/selfcheck.py`
and stored in `data/judson/selfcheck.json`.

### Headline numbers

| metric | stripped run | with-xrefs run |
|---|---|---|
| LLM edges | 693 | 693 |
| layer-1 xref edges total | 38 | 38 |
| xref edges with theorem-like source (recoverable) | 26 | 26 |
| xref edges with example source (not recoverable) | 12 | 12 |
| recall of recoverable xref edges, (src, dst) pairs | **26/26 = 1.00** | 26/26 = 1.00 |
| recall with exact relation match | **26/26 = 1.00** | 26/26 = 1.00 |
| LLM edges landing on xref pairs | 26/693 = 0.0375 | 26/693 = 0.0375 |

### How to read these numbers (honest caveats)

1. **The perfect recall is real but weak evidence.** Judson's xrefs almost
   always cite the mathematically central named dependency of a proof, and the
   theorem's *name* survives in the stripped text: the input reads
   "by Lagrange's Theorem ([reference omitted])". The extraction only has to
   know which earlier block is Lagrange's theorem — a lookup, not an inference.
   The stripped-input check therefore measures name resolution more than
   dependency discovery.
2. **The two runs are not independent extractions.** The answers were authored
   once, from review text in which xref tags were already rendered as
   `[reference omitted]` — i.e. the authored answers are a genuine *stripped*
   extraction. The `with_xrefs` cache is the same answers plus any explicit
   xref target in the candidate list (see `write_agent_cache.py`). The union
   added zero new edges, which is itself the recall measurement.
3. **Contamination caveat.** While authoring the final two chapters the agent
   consulted `edges.xref.jsonl` once (to distinguish two near-synonym lemmas in
   the Sylow chapter). The mathematical identity of the cited lemmas is
   unmistakable from context in those proofs, so the effect is small, but the
   measurement is not cleanly blind for `sylow`.
4. **3.75% of LLM edges land on xref pairs — this is expected, not bad.**
   Explicit xrefs are sparse by design (authors only xref what the reader must
   look up), while the dependency extraction is meant to recover *all* concept
   dependencies, most of which are never xref'd. The number says more about
   xref sparsity than about precision; the precision audit below is the
   meaningful quality signal.

## Edge inventory

- 693 LLM edges over 107 theorem-like blocks: 321 `statement_uses`,
  372 `proof_uses`.
- Edge targets: 611 term nodes, 42 theorems, 15 propositions, 15 lemmas,
  6 corollaries, 4 examples.
- Most-depended-on nodes: `term-groups-subgroup` (47),
  `term-groups-inverse-element` (42), `term-groups-group` (39),
  `term-groups-identity-element` (30), `term-cyclic-order` (28).
- One block has zero outgoing edges: `groups-proposition-zn-equiv-classes`
  (the first proposition of the book; almost nothing precedes it).

## Good edges (correct, non-trivial dependencies)

1. `actions-theorem-orbit` —proof→ `cosets-theorem-lagrange`: orbit–stabilizer
   genuinely counts cosets via Lagrange. (also an xref edge)
2. `actions-theorem-orbit` —proof→ `cosets-lemma-theorem-1`: the injectivity
   argument uses the coset-equality criterion; no xref, correctly inferred.
3. `homomorph-theorem-second-isomorphism` —proof→ `homomorph-theorem-first-isomorphism`:
   the proof literally applies the first isomorphism theorem to the natural
   map; no xref in the text, correctly recovered.
4. `sylow-theorem-cauchy` —proof→ `struct-theorem-finite-abelian-groups`:
   cross-chapter dependency named in prose ("by the Fundamental Theorem of
   Finite Abelian Groups"), recovered without an xref.
5. `sylow-theorem-cauchy` —proof→ `term-actions-class-equation`: the proof is
   an induction driven by the class equation; correct central dependency.
6. `judson-sylow-theorem-2` —proof→ `sylow-theorem-cauchy`: "by Cauchy's
   Theorem, Z(G) has an element of order p" — named in prose, no xref.
7. `sylow-theorem-second-sylow` —proof→ `sylow-lemma-distinct-conjugates` and
   `sylow-lemma-p-order`: both lemma applications correctly identified
   (these two are xref edges).
8. `sylow-theorem-third-sylow` —proof→ `actions-theorem-orbit`:
   "|orbit of P| = [G : N(P)]" is exactly orbit–stabilizer (xref edge).
9. `sylow-theorem-pq-cyclic` —proof→ `isomorph-theorem-z-pq`:
   Z_p × Z_q ≅ Z_pq is the final step (xref edge).
10. `sylow-lemma-p-order` —proof→ `homomorph-theorem-correspondence`:
    "By the Correspondence Theorem there exists a subgroup H of N(P)…" —
    named in prose, correctly resolved.
11. `struct-lemma-struct-finite-abelian` —proof→ `isomorph-theorem-directproducts`:
    the final assembly of the fundamental theorem uses the internal direct
    product isomorphism; deep cross-chapter dependency, correctly recovered.
12. `actions-corollary-p2abelian` —proof→ `cosets-corollary-theorem-7`:
    "groups of order p are cyclic" correctly resolved to the corollary of
    Lagrange's theorem that states exactly this.
13. `isomorph-theorem-cayleys` —proof→ `term-permute-permutation-group`:
    the proof constructs a permutation group; correct conceptual dependency.
14. `actions-lemma-gset` —proof→ `term-isomorph-isomorphism`: conjugation
    gives the stabilizer isomorphism; correct.
15. `isomorph-theorem-2` —statement→ `groups-example-integers`: the integers
    under addition are introduced in an *example* block, and infinite cyclic
    groups genuinely depend on them (see failure modes below — this one is a
    correct edge through an unusual target kind).

## Wrong edges (spurious or misattributed)

The clearest failure class is **term-sense conflation**: Judson defines
"order" twice — `term-groups-order` (order of a *group*, |G|) and
`term-cyclic-order` (order of an *element*, |a|). The extraction sent 28
edges to `term-cyclic-order` and **zero** to `term-groups-order`; roughly a
quarter of the 28 are group-order senses and therefore wrong:

1. `sylow-theorem-cauchy` —statement→ `term-cyclic-order` ("divides the order
   of G"): group order, should be `term-groups-order`.
2. `judson-permute-proposition-3` —statement→ `term-cyclic-order`
   ("the order of A_n"): group order of the alternating group.
3. `judson-permute-theorem-5` —statement→ `term-cyclic-order`
   ("of order 2n"): order of the dihedral group.
4. `cosets-proposition-theorem-10` —statement→ `term-cyclic-order`
   ("subgroup of order 6"): subgroup cardinality.
5. `isomorph-theorem-3` —statement→ `term-cyclic-order`
   ("cyclic group of order n"): borderline — cyclic group order equals the
   generator's element order — but the statement concept is group order.
6. `isomorph-theorem-4` —statement→ `term-cyclic-order`
   ("group of order p"): group order.

Other wrong-edge types:

7. `cosets-theorem-theorem-13` —statement→ `term-cosets-euler` (0.75):
   Fermat's little theorem statement has no Euler phi function; the edge is
   conceptual association, not use. Note the low confidence correctly flags
   it as marginal.
8. `judson-actions-proposition-2` —proof→ `term-actions-isotropy-subgroup`:
   `isotropy subgroup` and `stabilizer subgroup` are two `<term>` tags for the
   same concept in the same paragraph; citing both (the stabilizer edge is
   correct) double-counts one dependency.
9. `sylow-lemma-hk-subgroup` —proof→ `term-groups-inverse-element`:
   noise-floor edge — inverses appear only in algebraic rearrangement.
   Technically true, uninformative in practice.
10. `permute-theorem-dn-generator` —statement→ `term-groups-inverse-element`:
    the inverse in the relation srs = r^{-1} is part of the notation, not a
    conceptual dependency on the definition of inverse elements.
11. `homomorph-theorem-correspondence` —proof→ `term-groups-inverse-element`:
    same noise-floor pattern.
12. `judson-cyclic-theorem-6` —statement→ `term-cyclic-order`
    ("subgroup of order n"): group-order sense again.

## Missed edges (dependencies the extraction should have found)

1. `cosets-theorem-lagrange` —→ `term-groups-order`: the statement
   "|G| = [G:H] |H|" is about group order, yet `term-groups-order` received
   **zero** incoming edges in the entire graph. This is the flip side of the
   order-sense conflation and the largest single missed-edge class (dozens of
   statements across cosets/struct/sylow use |G|).
2. `judson-sylow-theorem-2` —proof→ `homomorph-theorem-correspondence`: the
   inverse image of a subgroup of G/N under the canonical map is exactly the
   correspondence theorem setup; the extraction cited the weaker
   homomorphism-subgroup proposition instead.
3. `struct-theorem-finite-abelian-groups`: no proof edges at all — the proof
   is distributed over the chapter's lemmas rather than written inside the
   theorem block, so the true mathematical dependencies
   (`struct-lemma-p-group-order`, `struct-lemma-direct-product-p-groups`,
   `struct-lemma-struct-finite-abelian`) are structurally unreachable. Book
   structure, not model error — but it means the textbook graph
   under-represents the proof structure of its most important theorem.
4. `isomorph-theorem-cayleys` —→ `term-isomorph-left-regular-representation`:
   the theorem *is* the construction of the left regular representation, but
   the term is defined in the paragraph immediately *after* the theorem
   (book position 169 vs 168), so the backward-only candidate rule makes the
   edge impossible. A systematic missed-edge class: backward-only extraction
   cannot cite concepts named after the result that introduces them.
5. `actions-corollary-p2abelian` —proof→ `term-normal-normal`: the quotient
   G/Z(G) requires the center to be normal; used silently.
6. `sylow-theorem-pq-cyclic` —proof→ `sylow-theorem-second-sylow`: the
   counting argument for conjugate subgroups rests on all Sylow subgroups
   being conjugate; only the third theorem was cited.
7. `judson-sylow-theorem-2` —statement/proof→ `term-groups-order`:
   subgroup of order p^r — group-order sense missing entirely (see 1).
8. `homomorph-theorem-third-isomorphism`: the source states the theorem with
   no proof at all (left to the reader), so the graph necessarily misses its
   real proof dependencies (first isomorphism theorem applied to the natural
   projection). Source limitation, visible as a node with statement edges
   only.
9. `actions-theorem-pn` —proof→ `term-actions-conjugacy-classes`: the n_i in
   the class equation are conjugacy class sizes; the extraction cited the
   class equation term but not the conjugacy-class concept underneath it.
10. `judson-matrix-theorem-3` —proof→ `homomorph-theorem-first-isomorphism`:
    the finite symmetry group analysis argues via the determinant/rotation
    kernel homomorphism structure without citing the isomorphism theorem
    pattern it uses.
11. `cosets-theorem-eulers_theorem` —proof→ `cosets-theorem-lagrange`:
    Euler's theorem follows because the order of U(n) is phi(n) and element
    order divides group order — the Lagrange dependency is implicit; only
    the corollary was cited.
12. `sylow-theorem-second-sylow` —proof→ `term-cosets-right-cosets` /
    conjugation action terms: the conjugation action on subgroups is used
    before being formally treated as a G-set in this chapter's own terms.

## Failure-mode summary

| failure mode | type | approx. count |
|---|---|---|
| order-sense conflation (group vs element) | wrong | ~7 of 28 order edges |
| order-of-group never cited | missed | dozens of potential edges |
| synonym term pairs (stabilizer/isotropy, factor/quotient group, center x4, commutator x3) | inconsistency | affects ~20 edges |
| noise-floor edges to primitive terms (inverse, identity, binary operation) | wrong-ish | ~40 of 693 |
| backward-only constraint hides forward-named concepts | missed | small but systematic |
| proofs missing or distributed in source | structural | at least 2 major theorems |
| concepts introduced in example blocks | graph shape | 4 edges target examples |

The synonym-term duplication (one concept, several nodes) and the
example-as-definition pattern are the two most important observations for
stage 2 alignment: Judson node identity does not line up with concept
identity, so matching against mathlib declarations will need to merge
synonyms rather than match nodes one-to-one.
