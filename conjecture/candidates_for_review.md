# Candidates for expert review — Math Atlas Brief 14

**Status of everything below: candidate, pending expert review. Nothing here is claimed new.**

## Read this first

The pipeline's calibration run fell short of its pre-registered bar: it rediscovered
Gustafson's 5/8 theorem in full form but failed to rediscover two of the other three
required known theorems (for generation-coverage reasons documented in `docs/findings-14.md`).
Per the project's own protocol, **this list is therefore formally unreliable** — it is
presented because the protocol requires it, not because the pipeline earned it.
Most of what the funnel passes is mechanically-classified junk (positivity rearrangements,
hypothesis-forced degenerates). The items below are the small residue that looked
mathematically substantive after manual composition analysis.

Everything was tested on: all 7,012 groups of order ≤ 255 (training), a seeded
order-stratified sample of 8,747 groups of orders 256–2000 excluding 512/768/1024/1280/1536,
and 34 named-family stress groups (S_n, A_n to n = 8, dihedral, dicyclic, generalized
quaternion, PSL(2,q), direct products). Counterexample searches are exhaustive within
those sets. Nothing was tested beyond them.

## Items worth thirty seconds of a mathematician's time

### 1. k ≥ |G/G′| — the number of conjugacy classes bounds the abelianization order

Surfaced as `commuting probability ≥ |G/G′|/n` with slope exactly 1, surviving all test
and stress groups, in the guided arm, no hypothesis.

*Our literature check*: this follows from character theory — the number of linear
characters of G equals |G/G′|, and k counts all irreducible characters, so k ≥ |G/G′|
is immediate for anyone who knows representation theory. We classify it as **almost
certainly known / folkloric**; it is included because the pipeline produced it end-to-end
from data alone, and because it is a clean example of what a healthy funnel *should*
surface. If an expert knows a citation, we would welcome it.

### 2. ψ(G) ≤ ψ(C_n) — rediscovery of a genuine research theorem

Multiple survivors of the form "the sum of element orders of G is at most that of the
cyclic group of the same order", with equality cases concentrated exactly on cyclic
groups (the touch-number distribution independently re-found the equality condition).

*Our literature check*: **known**. Amiri, Jafarian Amiri & Isaacs, *Sums of element
orders in finite groups*, Comm. Algebra 37 (2009) — ψ(G) < ψ(C_n) for non-cyclic G.
Sharpened to the best-possible ψ(G) ≤ (7/11)ψ(C_n) for non-cyclic G by Herzog,
Longobardi & Maj, JPAA (2017). Search terms used: "sum of element orders finite group
psi(G) cyclic". Tagged `known` in the ledger.

### 3. Gustafson's 5/8 — the calibration survivor

`commuting probability > 5/8 ⇒ abelian`, threshold fitted at *exactly* 5/8 from training
data, zero failures on all 8,747 test groups and the stress families — in both arms.
Known since 1973 (Gustafson); included as evidence the machinery works.

### 4. Small-order enumeration implications (blind arm)

Items like "groups of order < 6 are abelian" survive trivially — true, uninteresting,
included here only to document what the funnel passes. Nothing about them is a conjecture
in any meaningful sense.

## What we deliberately did not include

The top-20-by-touch list in `conjecture/candidate_sheet.md` is dominated by positivity
trivialities (`Sylow counts are at least 1`) and rearrangements (`x ≤ x·y` for y ≥ 1).
They are valid, machine-checked-true-on-the-test-set, and worthless. They are documented
in findings-14 §4 as the funnel's measured failure modes rather than presented for review.

## What would make this list trustworthy

Per findings-14 §10: freeze rules killing the three classified junk families, fix the
divisibility-hypothesis generation gap, re-run — then whatever survives *that* is worth
an expert's afternoon.
