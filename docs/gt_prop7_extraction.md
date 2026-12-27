# Proposition 7 of the second-maximal paper and the `q > 3` equality classifications — extraction and consumption map

**gt-brief-10, 2026-12-27. A living extraction document of the
group-theory track.** This document extracts Proposition 7 of Herzog,
Longobardi and Maj's second-maximal paper, the two external inputs its proof
uses, and the exact consumption of that proposition by the equality halves of
the odd-order paper at `q > 3`. It is an extraction and costing document only:
**nothing is proved here, no Lean file is created or modified, and no statement
in this document is a new result or a discovery**. Page citations are to the
arXiv-v1 pagination of the two arXiv sources. Critical statements and proofs
are checked against rendered pages, not only against extracted text; where a
source cannot be opened, the statement is marked **UNVERIFIED** and attributed
to the citing paper, never to the unopened source.

## Bibliographic data and reference-key disambiguation

The two principal sources are:

- **[4]** M. Herzog, P. Longobardi, M. Maj, *The second maximal groups with
  respect to the sum of element orders*, arXiv:1901.09662v1 [math.GR],
  28 January 2019, 12 pages; published in J. Pure Appl. Algebra 225 (2021),
  106531. Local working copy `tmp/hlm-second-maximal-1901.09662.pdf`
  (temporary, uncommitted).
- **[5]** M. Herzog, P. Longobardi, M. Maj, *Sums of element orders in groups
  of odd order*, arXiv:1905.12291v1 [math.GR], 29 May 2019, 14 pages;
  published in Internat. J. Algebra Comput. (2021),
  doi:10.1142/S021819672140004X. Local working copy
  `tmp/hlm-odd-order-1905.12291.pdf` (temporary, uncommitted).

The bracket numbers **[4]** and **[5]** are those of the project paper's
bibliography. The internal keys differ:

| work | key in the project paper | key inside [4] | key inside [5] |
|---|---:|---:|---:|
| Amiri–Jafarian Amiri–Isaacs, *Sums of element orders in finite groups*, Comm. Algebra 37 (2009) | [1] | [1] | [1] |
| HLM, *An exact upper bound for sums of element orders in non-cyclic finite groups*, J. Pure Appl. Algebra 222 (2018) | [2] | [12] | [11] |
| HLM, *Sums of element orders in groups of order `2m` with `m` odd*, Comm. Algebra 47 (2019), 2035–2048, doi:10.1080/00927872.2018.1527924 | [3] | [14] | [13] |
| HLM, *The second maximal groups …* (this extraction's [4]) | [4] | — | [14] |
| HLM, *Sums of element orders in groups of odd order* (this extraction's [5]) | [5] | — | — |
| Shen–Chen–Wu, *On groups with the second largest value of the sum of element orders*, Comm. Algebra 43(6) (2015), 2618–2631, doi:10.1080/00927872.2014.900686 | not in the project paper | [16] | [17] |

Thus "Theorem 4 of [14]" inside [5] is the `f(q)` bound of the project
paper's [4], restated in [5] as [5]'s own Theorem 9; "Lemma 2.7 of [14]"
inside [4] is Lemma 2.7 of the `2m` paper (the project paper's [3]); and
"Theorem 4.4(1) and Lemma 4.2 of [16]" inside [4] refers to Shen–Chen–Wu.
When this document writes `[4]`, `[5]`, `[2m]` and `[SCW]` without numerals,
it means the four rows above in the project-paper sense, the `2m` paper and
the Shen–Chen–Wu paper respectively.

## Honesty frame and scope

This is a faithful extraction of published proofs and of their dependency
structure. Nothing here is evidence toward any open conjecture, and nothing in
the project paper is strengthened by this document. In particular, the payoff
under examination is explicitly **not** consumed by Corollary 2 or by any other
result of the project paper: it would only complete the formalised content of
[4] and [5]. Machine-checked-status claims made in later sections are checked
against the codebase at the time of writing and cite declaration names, not
recollections.

The extraction is scoped to:

1. Proposition 7 of [4], its construction direction, its uniqueness direction,
   its parity usage, and its relation to Theorem 5 of [4] and Theorem 9 of [5];
2. the two external inputs consumed by that proof — the Shen–Chen–Wu
   prime-power classification and the maximality lemma from the `2m` paper;
3. Proposition E at `q > 3`, the equality half of Theorem A part (2), and the
   equality cases of Corollary B at `q > 3` in [5];
4. a costed recommendation about possible future proof briefs.

Out of scope, per the brief: every `.lean` file, fingerprints, baselines and
`check.sh`; the paper; Corollary C of [5]; the solvability stratum of the
exact-upper-bound paper; Theorem 5 of [4] beyond what Proposition 7 requires;
and all formal proof.

## Document map

- §1 Proposition 7 of [4]: statement, construction direction, uniqueness
  direction, parity and scoping audit.
- §2 The two external inputs: accessibility, exact statements, consumption,
  elementary-attack checks and verdicts.
- §3 The consumption side in [5]: Proposition E at `q > 3`, Theorem A part
  (2)'s equality half and Corollary B's equality cases, re-checked line by
  line.
- §4 The machine-checked reuse inventory and the named gap list.
- §5 The consumption map, costed decomposition, evidence and recommendation.

Sections §1–§5 are filled in in the workstream commits of gt-brief-10.
