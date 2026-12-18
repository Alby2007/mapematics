# Brief 16e: independent scoring results

Reviewer audit of commit `2af115d` (tag `brief-16e`, verified on origin), 2026-12-18.
No holdout list for this brief: it was a verification task, scored by audit.

## Verdict: pass, no corrections needed

| Item | Devin's claim | Reviewer check | Result |
|---|---|---|---|
| Library coverage | 25,533 groups | Odd-order counts match GAP NrSmallGroups for all 1,000 odd orders ≤ 2000 (3,159 groups, e.g. 729: 504, 1701: 309). T3 is exhaustive over odd orders ≤ 2000. | confirmed |
| T1 formula | 18,254 groups, 0 mismatches | Formula re-derived by hand (coprime nontrivial action on cyclic P is fixed-point-free) | consistent |
| T2 maxima | u = 7/43, z = 7/61, ψ′ = 679/2623 | Equality set restricted to groups whose largest prime is 7 (trivial action on C11, C13… excluded by design), so 3 groups in T2 vs 10 in T3 is expected | consistent |
| T3 equality set | 10 groups, (C7 ⋊ C9) × C_m | Orders 63·m for odd m ≤ 31 coprime to 63: m = 1, 5, 11, 13, 17, 19, 23, 25, 29, 31. Matches exactly. | confirmed |
| T3 q = 5 max | 7831/57831 at (275,1) | Hand: C11 ⋊ C25, ψ = 111·21 + 11·500 = 7831; ψ(C275) = 111·521 | confirmed |
| T3 q = 7 max | 31547/569371 at (1421,1) | Hand: C29 ⋊ C49, ψ = 813·43 + 29·2058 = 94641; /1708113 reduces by 3 | confirmed |
| f(5), f(7) | 121/521, 337/2101 | Recomputed from HLM Theorem B formula | confirmed |
| T4 | 14 high groups, all cyclic normal Sylow r | Plausible (same C7 ⋊ C_{3^k} families); worst non-cyclic-normal case (441,5) at 0.145, far below 0.259 and below f(7) | consistent |
| v5 sheet | entry 2 only changed | `diff` v4 → v5: only header, entry 2 and Appendix A line changed; status line verbatim; no novelty wording | confirmed |
| Rules | no tag moves, v4 untouched | Tag on pushed commit; v4 unchanged in diff base | confirmed |

## Caveat for the email

T4 is thin evidence for the reduction: only 14 groups exceed 121/521, and they are
essentially one family. It shows the reduction's conclusion holds wherever the data
can test it, not that the reduction is correct. The noncyclic-Sylow-r case sitting
far below (max 0.145) fits the sketch's claim that it is bounded by f(r).
