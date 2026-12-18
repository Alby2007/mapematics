# Math Atlas, Brief 15: A threshold atlas for finite groups (phase 2, part 2)

## Why this brief

Brief 14 (`review/independent_scoring/brief-14-scoring-results.md`, read it first) showed two things:

1. **The method finds real mathematics.** Fitting "if ratio > c then property" to small-group data landed **exactly** on four sharp published constants:
   - commuting probability > 5/8 ⇒ abelian (Gustafson)
   - commuting probability > 1/3 ⇒ supersolvable (Barry, MacHale and Ní Shé), sharp at A4
   - commuting probability > 1/2 ⇒ nilpotent, sharp at S3
   - ψ(G)/ψ(C_n) > 7/11 ⇒ cyclic (Herzog, Longobardi and Maj)
2. **The open-ended grammar drowns in junk,** and the map's edge on raw survival came from picking related invariants that satisfy easy relations.

So this brief drops the open-ended grammar and does the thing that worked, **systematically**: compute the sharp threshold for every combination of a normalised invariant, a target property and a hypothesis, and record the group that makes it sharp. The result is a **threshold atlas**: a table of statements of the form "under H, if ratio > c then P, and c is attained by a group that isn't P".

Most entries will be known. Recent papers in this area are still finding new sharp constants for particular hypotheses, so a systematic table, checked hard against the literature, is a plausible place for a genuine candidate.

## Ground rules

- Never modify earlier outputs. Brief 14's frozen data and runs stay as they are.
- Pre-registration as before: freezes as their own commits, hashes in `decisions.md`, tags, tests enforcing order.
- The junk-value policy from Brief 14 stays (NA, never 0, for conditional invariants).
- Claims ledger with the Brief 14 conjecture tags (`survives-on-sample`, `known`, `implied`, `candidate`). **Nothing is called new, novel or a discovery.** The strongest wording is "candidate, pending expert review".
- Time plan in `decisions.md` at the start, actuals at the end.
- Never rebase, squash, amend or force-push anything already on GitHub. Credential scan before every push. **No posting anywhere.**

## Part 0: sync and housekeeping

`git fetch`; confirm `master` matches `origin/master` at `58f45da` (or explain). Commit `review/independent_scoring/brief-14-scoring-results.md` as it is. Fix the findings-14 header date (it says 2026-04-26; it should be 2026-12-17) in a corrections note, not by editing findings-14. Resolve the two uncommitted modified files from Brief 14 (`.gitignore`, `data/alignment/v3/assembly_report.json`): commit them with an explanation or restore them.

## Part A: data, stronger where it matters (freeze 1)

**A1. Reuse** the Brief 14 training set (all 7,012 groups of order ≤ 255) and its invariant tables.

**A2. Extend, aimed at where counterexamples live.** Brief 14 took 12 groups per order, so orders with tens of thousands of groups were barely tested. Add, in this order, stopping when the time plan's compute budget runs out (record where):
1. **All groups of odd order up to 2000** (odd orders have few groups; report the count first).
2. **Rich even orders, sampled heavily:** for every order in 256 to 2000 with more than 12 groups (still excluding 512, 768, 1024, 1280, 1536), a seeded uniform sample of max(12, 2% of the count), capped at 500 per order.
3. **Stress families** from Brief 14, plus **extremal-candidate families**: direct products G × A of every training group G of order ≤ 64 with small abelian A. Commuting probability is invariant under isoclinism, so these test whether thresholds survive at larger orders.

Report counts before computing. Freeze the sampling rule and seed before any threshold is computed. Tag `brief-15-freeze-data`.

**A3. Normalised invariants** (values in [0, 1], defined for every group, NA rules as before):
- `cp` = k/n (commuting probability)
- `psi_ratio` = ψ(G)/ψ(C_n)
- `cyc_ratio` = (number of cyclic subgroups)/τ(n), where τ(n) is the number of divisors of n
- `subs_ratio` = (number of subgroups)/(number of subgroups of C_n)
- `orders_ratio` = (number of distinct element orders)/τ(n)
- `z_ratio` = |Z(G)|/n
- `ab_ratio` = |G/G′|/n
- `inv_ratio` = (number of involutions)/(n − 1), for n > 1
- `nsub_ratio` = (number of normal subgroups)/(number of subgroups)

## Part B: the threshold atlas (freeze 2, then compute)

**B1. Triples.** For every normalised invariant x, target property P and hypothesis H:
- **Properties P:**
  - abelian, cyclic, nilpotent, nilpotent of class ≤ 2, supersolvable, solvable, metabelian (derived length ≤ 2);
  - elementary abelian;
  - has a normal Sylow subgroup for the smallest prime;
  - d(G) ≤ 2.
- **Hypotheses H:**
  - none;
  - odd order, even order;
  - smallest prime divisor = 2, 3 or 5;
  - p-group;
  - nilpotent, solvable, supersolvable;
  - squarefree order, cubefree order.

Drop triples where H implies P (for example nilpotent under p-group) or where no group in the data satisfies H and fails P. Freeze the triple list, the definitions and the computation code. Tag `brief-15-freeze-atlas`.

**B2. Compute.** For each triple, over the training set only:
- **c(x, P, H)** = the maximum of x over groups satisfying H and **failing** P. The statement is "under H, x > c ⇒ P".
- **Extremal groups:** every group attaining c (SmallGroups IDs), plus its isoclinism class where GAP can tell.
- **Coverage:** how many groups satisfy H and P with x > c (if none, the statement is vacuous and is labelled so).

Then evaluate every statement on the extended data (A2). A group satisfying H with x > c and failing P falsifies it; record the smallest such group, and recompute c on training plus extended data as the **revised threshold**, labelled post-hoc.

**B3. Junk filters, pre-registered in freeze 2 (from Brief 14's findings):**
- **vacuous:** no group in the data satisfies H and P with x > c;
- **hypothesis-forced:** H implies P on all data;
- **tiny-witness:** the only extremal groups have order ≤ 8 and the threshold is the trivial maximum (flag, don't kill);
- **duplicate:** the same statement as another triple after simplifying, for example a ratio that's a fixed function of another ratio under H.

## Part C: calibration (before any candidate is reported)

The atlas must reproduce these published thresholds **exactly**, with the right extremal group:

| statement | sharp at |
|---|---|
| cp > 5/8 ⇒ abelian (Gustafson) | Q8, D8 and isoclinic groups |
| cp > 1/2 ⇒ nilpotent | S3 |
| cp > 1/3 ⇒ supersolvable (Barry, MacHale, Ní Shé) | A4 |
| cp > 1/12 ⇒ solvable | A5 |
| odd order: cp > 11/75 ⇒ supersolvable (Barry, MacHale, Ní Shé) | (C5 × C5) ⋊ C3 |
| psi_ratio > 7/11 ⇒ cyclic (Herzog, Longobardi, Maj) | check the paper for the extremal group |
| inv_ratio > 3/4 ⇒ elementary abelian 2-group (classical, Miller) | D8 (5 involutions of 7 nonidentity elements) — check |

Report each as exact / different value / not found, with the reason. **If fewer than 5 of 7 are exact, report that before any candidates and treat the candidate list as unreliable.**

## Part D: the known-results check (the part that decides everything)

For every statement that survives B2 and B3, in order of how "interesting" it is (low threshold relative to the hypothesis, rich extremal family):
1. **Reference list check** against at least these, cited properly:
   - Gustafson (1973);
   - Rusin (1979);
   - Lescot (classification of Pr(G) ≥ 1/2);
   - Barry, MacHale and Ní Shé (2006), including the odd-order 11/75;
   - Lescot, Nguyen and Yang (2014);
   - Martínez (2023): sharp nilpotency and supersolvability thresholds in terms of the smallest prime divisor p. **Treat anything about the smallest prime as probably known until checked against this**;
   - Herzog, Longobardi and Maj on ψ(G);
   - Amiri, Jafarian Amiri and Isaacs (2009);
   - Garonzi and Lima on the number of cyclic subgroups;
   - Wall and Miller on involutions.
2. A literature search for each remaining statement (arXiv, MathOverflow, Google Scholar terms recorded), with the closest hits cited.
3. Outcome: `known` (with source), `implied` (follows from a known result with a one-line argument; give the argument), or `candidate`.

## Part E: the map, as a secondary question

The atlas is exhaustive, so there are no arms. Instead, pre-register in freeze 2: for each triple, whether its invariant and property are linked in the atlas (using the corrected Brief 14 evidence graph with the hub rule). Then compare linked vs unlinked triples on the rate of `candidate` outcomes and on the rate of exact calibration hits. Report it whatever it shows, with the small-number caveat.

## Part F: report

`findings-15.md`:
- time plan vs actual;
- data counts and where compute stopped;
- the calibration table;
- the threshold atlas, summarised (full table in `data/threshold_atlas/`);
- the funnel: triples → non-vacuous → non-junk → survives extended data → known / implied / candidate;
- every candidate with its statement, threshold, extremal groups, the data it was tested on, near-misses, and the literature searches;
- the map comparison;
- the claims ledger.

Update `conjecture/candidates_for_review.md` for a mathematician, plain language, calibration result first, no novelty claims.

## Part G: push

Credential and large-file checks; tag `brief-15` and both freezes; push with no force-push; verify; record the final hash. Upload the extended invariant tables and the threshold atlas to the HF dataset and update `data/MANIFEST.md`.

## Testing

- Freeze order: data, then atlas definitions, then any threshold computation.
- Thresholds are exact rationals computed from integer invariants, never floats compared loosely.
- Every threshold's extremal group, recomputed from scratch, attains it and fails P.
- Every falsification on extended data reproduces from its group ID.
- Calibration rows are checked by a test against the published values.
- The claims ledger never calls a statement new or novel.

## Definition of done

0. Synced; housekeeping done.
1. Extended data frozen and computed (as far as budget allows, with the stopping point recorded).
2. Atlas definitions frozen; thresholds computed; junk filters applied.
3. Calibration reported first.
4. Known-results check on every survivor.
5. Map comparison.
6. Findings, candidate sheet, push, dataset.

## Out of scope

- Proving candidates (a later brief, if any survive)
- The open-ended Brief 14 grammar
- Posting anything anywhere

## Notes

- Commuting probability is invariant under isoclinism, so many thresholds are attained by whole families (G × A). Report the family, not just one group.
- Expect almost everything to be `known` or `implied`. One or two candidates that survive extended data and a careful literature check would be a good result. Zero is also a real result.
