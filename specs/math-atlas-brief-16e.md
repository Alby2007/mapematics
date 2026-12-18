# Math Atlas: Brief 16e (short task)

**Check an outside proof sketch for entry 2 and update the expert sheet**

## Context

An external AI model with no project context was asked question 1 of the
expert email. It returned a sketch claiming the sharp bound below. The reviewer
has checked the core computation by hand. The reduction step is unverified. The
sketch is already filed at `conjecture/sketch_q2_case_16e.md` (read it first;
do not edit the part below the line).

**Sharpened candidate (entry 2):** G of odd order, q its smallest prime,
q² ∣ |G|, G non-nilpotent ⇒ ψ′(G) ≤ 679/2623, with equality at C7 ⋊ C9 and its
coprime cyclic multiples. (This implies the old 85/301 statement.)

**The sketch in four lines:**
- q ≥ 5 is handled by HLM Theorem B: ψ′ ≤ f(q) ≤ f(5) = 121/521.
- For q = 3, a minimal counterexample is reduced (unproved) to G = P ⋊ F with P
  a cyclic normal Sylow r-subgroup, r the largest prime.
- There, with Z = C_F(P): ψ(G) = ψ(P)ψ(Z) + |P|·ψ(F∖Z), so ψ′ = (1−u)z + uc,
  where u = |P|/ψ(P), z = ψ(Z)/ψ(C_|F|), c = ψ(F)/ψ(C_|F|).
- Nontrivial action gives r ≥ 7, so u ≤ 7/43. Since 9 ∣ |F|, z ≤ 7/61. With
  c ≤ 1 the bound is 679/2623.

## Tasks

Use the same extended small-groups library and invariant code as Briefs 14–16.
All arithmetic exact (rationals), no floats in comparisons.

### T1. Formula check
For every group in the library (all orders) whose Sylow subgroup for the
largest prime r is cyclic and normal: take a complement F (Hall r′-subgroup),
Z = C_F(P), and check ψ(G) = ψ(P)ψ(Z) + |P|·ψ(F∖Z) exactly, where ψ(F∖Z) is
the sum of element orders over F minus Z.
Report: number of groups checked, number of mismatches (expected 0), and the
first 10 mismatches in full if any.

### T2. Component bounds
Same groups as T1, restricted to odd order, smallest prime 3, 9 ∣ |G|, and F
acting nontrivially on P. Record r, u, z, c per group and check
u ≤ 7/43, z ≤ 7/61, c ≤ 1, and ψ′ = (1−u)z + uc.
Report: counts, any violation in full, and the maxima of u, z, ψ′ with their
groups.

### T3. Bound and equality set
Over every odd-order, non-nilpotent group with smallest prime q and q² ∣ |G|:
- check ψ′ ≤ 679/2623; report any violation (expected none);
- list every group attaining 679/2623 exactly, and check each is
  (C7 ⋊ C9) × C_m with gcd(m, 63) = 1;
- for each q ≥ 5 present, report max ψ′ and compare with f(q).

### T4. Probe the unverified reduction (the important one)
The sketch's key unproved step says a high-ψ′ counterexample must have a cyclic
normal Sylow r-subgroup. Test the conclusion empirically:
over every odd-order, non-nilpotent group with q = 3, 9 ∣ |G| and
ψ′ > 121/521, record:
- whether the Sylow r-subgroup (r largest prime) is cyclic, normal, both;
- the minimum index of a cyclic subgroup, and whether it is below 2r;
- whether r divides that index.

Report the counts in each cell, and list in full every group where the Sylow
r-subgroup is **not** cyclic and normal, with its ψ′. If there are none, say so
and report the largest ψ′ among groups *below* the cutoff that fail it. These
groups are exactly where the reduction would have to do real work.

### T5. Update the sheet
Write `conjecture/candidates_for_review_v5.md` as a copy of v4 with only entry
2 and the appendices changed:
- entry 2 statement sharpened to the 679/2623 form above (keep the 85/301
  form as a corollary line);
- a short "proof sketch" subsection: one paragraph summarising the argument,
  then exactly this status line: *AI-generated sketch from an external model;
  core computation checked by the reviewer and by T1–T3; reduction step
  unverified (see T4). Candidate, pending expert review.*;
- add T1–T4 results in two or three lines;
- add HLM Theorem B (JPAA 2017, arXiv:1610.03669) to the literature line.

Leave v4 untouched. Add a v5 row to `outcomes` only if an outcome changes
(it shouldn't).

## Deliverables
- `data/verify_16e/` with one CSV per task (T1–T4) and a summary JSON.
- `conjecture/candidates_for_review_v5.md`.
- A short completion report: T1–T4 counts, any violations, T4 table, commit
  hash.
- Commit, push, then tag `brief-16e` on the pushed commit.

## Rules (unchanged)
- Never rebase, squash, amend or force-push anything already pushed. Never move
  a pushed tag. If something is wrong, fix it in a new commit.
- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`, `apk_`).
- Do not call the sketch a proof, and do not call anything new, novel or a
  discovery. "Candidate, pending expert review" only.
- No posting anywhere (mathlib, Zulip, email, forums). Alby decides and posts.
- If any check in T1–T3 fails, stop, report it in full, and do not write v5.
