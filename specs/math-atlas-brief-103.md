# Math Atlas: Brief 103

The 3/11 route, groundwork from open sources: the distribution theorems above level ½ and whether they reach 2p + 1, what the margin needs with grid densities at level 4/7, and a roadmap. Also the fidelity regeneration for paper v56.

**Builder: Claude Code.** You are the builder. A separate Claude instance is the independent reviewer: it rebuilds from a fresh clone and scores against private expectations. Do not write review files.

## Why this brief

At level ½ the work is done. `chenCount1396_lower` gives factors ≥ X^{13/96} with Theorem 41's K, and Brief 101 showed no weight of the Lean-supported shape passes 0.158. The literature's 3/11 for (2, 1, 1) is attributed to Friedlander–Iwaniec (\[3, Theorem 25.11\], via \[17\]). Brief 96's analysis suggests it needs:
- the linear sieve's remainders at a level near x^{4/7} for {2p + 1}, for both the lower and upper sieves;
- Iwaniec's well-factorable remainder (Acta Arith. 37 (1980));
- a Bombieri–Friedlander–Iwaniec type theorem for the residue class of p with d | 2p + 1, which is −2̄ mod d and varies with d.

**Opera de Cribro is not available.** The reviewer searched for an open copy and found none: the AMS sells it, and subscription services carry it. This brief therefore works from open sources only. It ends with the exact pages to obtain from the book, if Alby later gets access.

**Open sources the reviewer located** (verify each yourself):
- **BFI I:** Bombieri, Friedlander and Iwaniec, "Primes in arithmetic progressions to large moduli", Acta Math. 156 (1986), 203–251. A full-text PDF appears in the Tsinghua YMSC Acta Mathematica archive (`archive.ymsc.tsinghua.edu.cn`). Maynard quotes its Theorem 10, the well-factorable theorem at x^{4/7}, for a fixed integer residue a.
- **BFI II:** Math. Ann. 277 (1987), 361–393, via GDZ Göttingen (eudml.org/doc/164255 links it).
- **BFI III:** J. Amer. Math. Soc. 2 (1989), 215–224 (AMS; check open access).
- **Maynard:**
  - I, fixed residue classes, arXiv:2006.06572;
  - II, well-factorable estimates to x^{3/5} (triply well-factorable weights), on arXiv, with an open copy in Oxford's ORA repository;
  - **III, uniform residue classes, arXiv:2006.08250.** Its abstract says its estimates are completely uniform in the residue class, for moduli of size x^{1/2+δ} with conveniently sized divisors. **This may bear directly on the class −2̄ mod d. Read it first.**
- **Lichtman:** arXiv:2211.09641 (shifted primes and level beyond ½) and arXiv:2309.08522 (Goldbach beyond the square-root barrier).
- **Iwaniec 1980,** "A new form of the error term in the linear sieve", Acta Arith. 37, 307–320, if open (the ICM Acta Arithmetica archive).

**Hard requirements:**
- **Records only,** apart from WS0's fidelity regeneration. No new Lean theorems.
- **Opened sources only, with pages or theorem numbers.** Quotations under 15 words.
- **The builder's own reasoning is labelled "our analysis, not from a source".** Do not reconstruct Friedlander–Iwaniec's argument and attribute it to them.
- **Rigour labels as before.** No claim of 3/11 or any exponent above 13/96. Nothing is called new.

## Step 0. Disk, then push the preceding state

Check free space with `df -h .`. If less than 5 GB is free, stop before building and report; delete nothing. Leave `tmp/fresh-100` alone. Verify `git status`. **Push the `brief-102` tag** (at `8a55a11`), and verify `master` and the tags `brief-65` to `brief-102` with `git ls-remote`. Create `brief-103` locally at the end and do not push it. Push `master` at the end.

## T0. Reviewer files (one commit, unchanged)

Commit these unchanged:
- `specs/math-atlas-brief-103.md`;
- `review/independent_scoring/brief-102-scoring-results.md`;
- the paper at v56 (md and docx, already modified in the working tree).

**v56 changes Theorem 41's statement** to X<sup>13/96</sup>. The fidelity check fails after T0 until WS0.

## WS0. Fidelity at v56 (own commit)

- **`fidelity_map.tsv`:**
  - `chenCount1396_lower` and `chenCount1396_lower_omega` get the role *statement* under Theorem 41;
  - `chenCount8_lower`, `chenCount8_lower_omega` and `chenCount8b_lower` get the role *consequence* (v56's remark names them);
  - the chains stay *supporting*.
- Regenerate `FIDELITY_STATEMENTS.md`.
- Re-check the Theorem 41 verdict in `docs/fidelity_audit.md`: expected exact, with X<sup>13/96</sup>, the same K and X₀ not effective.
- Read v56's proof sketch and remark against the Lean, and report any wording that overstates. Do not edit the paper.

## WS1. The distribution theorems above level ½ (own commit)

Notes §58.1. For each source above, and any other you open, record with theorem numbers and pages:
1. **The exact statement:** the level x^θ; the weights (any, well-factorable, triply well-factorable, or moduli with convenient divisors); the residue class (a fixed integer a with (a, q) = 1, or uniform over all a coprime to q, or a = a(q) varying with q); the size and coprimality conditions; the error term.
2. **Whether it covers our sum.** The linear sieve for {2p + 1} needs bounds for
   Σ_{q ≤ x^θ} λ_q ( #{p ∈ (x, 2x] : q | 2p + 1} − li-type main term / φ(q) ),
   where q | 2p + 1 means p ≡ −2̄ (mod q), for odd q. Decide for each theorem whether this sum is an instance:
   - directly;
   - by a change of variables, for example the sequence {2p} in the fixed class −1, or a dilation argument;
   - with a modification of the proof the source itself indicates;
   - not at all.
   Give the reason in each case, from the statement.
3. **The ingredients of the proof:** Linnik's dispersion method, the Heath-Brown or Vaughan identity, the Weil bound for Kloosterman sums, the Deshouillers–Iwaniec bounds for sums of Kloosterman sums (spectral theory of automorphic forms), and anything else the source names. For each, give where it enters.

**Conclusion:** the best opened theorem for our sum, its level, its weight class, and whether it applies as stated.

## WS2. Our analysis of the class −2̄ mod d (own commit)

Notes §58.2, labelled "our analysis, not from a source".
- **The obstruction.** Where, in the dispersion argument of the best WS1 source, the fixed residue is used. Typically it is where the residue class enters the Kloosterman-type sums after completion. Describe what changes when a = −2̄ mod q.
- **Whether a uniform-class theorem** (Maynard III, or similar) gives the needed bound directly, and at what level and with which weights.
- **Whether the sequence {2p}** (fixed class −1) is within reach of the BFI framework. Its convolution structure comes from p, with the factor 2 fixed.
- **Conclusion:** one of "covered by [source, theorem] at level x^θ"; "covered after a modification of [source] that we describe"; or "not determinable from opened sources".

## WS3. The margin at level 4/7 with grid densities (own commit)

Brief 96's 3/11 numbers used **exact** densities. Briefs 99–102 showed the grid overshoot costs about 0.002–0.005. Extend `frontier.py` with the three levels of `margin_levels.py` (lower sieve, upper sieve, switched sums), then:
1. **At α = 3/11:** the exact margin and the grid margin (per-column rows, resolutions 1/400 to 1/1600), for the levels (4/7, 4/7, 1/2), (4/7, 4/7, 4/7) and (3/5, 3/5, 1/2), each with the best β. Rigorous by interval computation where you can bound every step.
2. **The largest α at each level choice** with the full 1/200 budget, and with any positive budget.
3. **Brief 96 found 3/11 barely positive** with the switched sums at level ½ (0.00096) using exact densities. Say whether 3/11 survives with grid densities at all. If not, find what level for the switched sums it needs, and whether that level is available for the switched sequence (Brief 76's convolution).

**Conclusion:** whether 3/11 is reachable with Chen's weights and grid densities at level 4/7 (or 3/5), and the best α if not.

## WS4. Roadmap and requests (own commit)

Notes §58.4.
- **A roadmap,** in units of past briefs:
  1. the well-factorable linear sieve (Iwaniec 1980);
  2. the distribution theorem for our class, at the level WS1–WS2 identify;
  3. the Kloosterman-sum input it rests on;
  4. the margin and grids at the new levels;
  5. assembly, reusing `chenCountGen_lower_of` if its hypotheses allow a level parameter.
  Say which pieces need a level parameter added to existing general theorems.
- **The hard gate.** If the distribution theorem needs the spectral theory of automorphic forms (Deshouillers–Iwaniec), say so plainly. That is far beyond mathlib's current coverage, and the decision to start would be Alby's.
- **What to obtain from Opera de Cribro.** If Alby can get the book later, which sections, theorems and pages (from the table of contents and from citations in opened sources) would settle WS2 and the mechanism for 3/11. Name them as precisely as the open sources allow.

## WS5. Records and freeze

- Notes §58, with a one-paragraph conclusion at the top answering three questions:
  - Is there an opened distribution theorem above level ½ for 2p + 1?
  - Does 3/11 survive grid densities?
  - What would the route cost?
- `STATUS`, `README` (one sentence at most); `docs/corrections.md` if anything corrects an earlier record.
- `CHECK_EXIT:0`, including the fidelity check after WS0. Baseline unchanged.
- Commit every records edit before the freeze. Check that the freeze commit's message describes the freeze.
- The local tag `brief-103`, not pushed. Push `master` and confirm with `ls-remote`.
- **Do not edit the paper.**

## Stop rules

- **No new Lean theorems.** No claim of 3/11 or any exponent above 13/96.
- **Never label an inequality "rigorous"** unless every step is bounded.
- **Do not attribute to a source** anything it does not say.

## Constraints

- Zero `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe`, `set_option` overrides or `debug.skipKernelTC`.
- Never rebase, amend, squash or force-push. Never move a pushed tag. Keep LF line endings. Write nothing outside the repository except scratch files under the gitignored `tmp/`. Never read `.env`.
- No posting, no emails to authors. Do not bump mathlib.

## Report

- WS0: the fidelity changes, the Theorem 41 verdict, and any v56 wording to fix.
- WS1: a table of theorems (source, theorem number, level, weights, residue condition, whether it covers our sum, ingredients), and every source tried, including those not opened.
- WS2: the analysis of −2̄ mod d and its conclusion.
- WS3: the margin table at the raised levels with grid densities, and whether 3/11 survives.
- WS4: the roadmap, the hard gate, and the list of Opera de Cribro pages to obtain.
- Freeze results, commit hashes, and the local tag.
