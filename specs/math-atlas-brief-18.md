# Math Atlas: Brief 18

**Assemble `main_conditional`: the residual q² theorem, machine-checked up to four published inputs**

## Goal

Brief 17 proved every computational piece of the draft proof in
`conjecture/proof_q2_case_draft.md` (read it again in full; one line changed:
the 7/61 bound now says "s is odd, so ℓ ≠ 2"). What is left is assembly. This
brief aims to prove

```
theorem main_conditional
    (H_AAI : AAIStatement) (H_Thm9 : Thm9Statement)
    (H_Thm31 : Thm31Statement) (H_Lemma24 : Lemma24Statement)
    (G : Type u) [Group G] [Fintype G] : ResidualQ2Statement G
```

with **no `sorry`**, in a normal (non-blueprint) file.

## T0. Housekeeping (first, as its own commit)

1. Commit the reviewer's uncommitted working-tree files unchanged:
   `conjecture/proof_q2_case_draft.md`,
   `review/independent_scoring/brief-17-scoring-results.md`,
   `specs/math-atlas-brief-18.md`.
2. GAP side check (for the draft's Step 3 example): confirm
   `IdGroup(DirectProduct(CyclicGroup(7), G63))` where G63 is C7 ⋊ C9 with
   action kernel of order 3, and report whether it is `[441,5]`. Report the
   result only; do not edit the draft.

## T1. Tighten `Lemma24Statement`

The source (HLM arXiv:1905.12291, Lemma 2.4) requires an **odd prime**. The
current Lean statement assumes only `r ≠ 2`, which is stronger than the source.
Change it to assume `r.Prime` and `r ≠ 2`, and update its docstring to quote the
source exactly:

> Let G = (⟨a⟩ × ⟨b⟩) ⋊ ⟨y⟩, where p is an odd prime number and o(a) = p^(α−1)
> for some integer α > 1, o(b) = p, (o(y), p) = 1, a^y = a and b^y = b^r for
> some integer r not congruent to 1 modulo p. Then
> ψ(G) < ψ(⟨a⟩ × ⟨b⟩) ψ(⟨y⟩).

Do not change the other three hypotheses.

## T2. Assemble `main_conditional`

Strong induction on `Fintype.card G`, quantifying over all groups in universe
`u` of each size. Suppose G is odd, `minFac = 3`, `9 ∣ |G|`, not nilpotent, and
`679/2623 < psiRatio G`; derive `False`. Suggested lemma breakdown (each one a
named, separately stated lemma, so a failure is localised):

- **A1 `r_ge_five`.** r := `maxPrimeFac |G|` is prime and r ≥ 5. (If r = 3,
  G is a 3-group, hence nilpotent: use mathlib's `IsPGroup.isNilpotent` or
  equivalent.)
- **A2 Step 1.** Already proved: `exists_zpowers_index_lt_two_of_large_ratio`.
- **A3 Step 2.** Already proved: `exists_normal_cyclic_sylow_of_small_index`.
- **A4 Step 3 index.** Already proved: `zpowers_index_eq_of_dvd_of_lt_two_mul`.
- **A5 Step 3, case (iii).** From `PrimeIndexCase3 r P F`:
  (a) P is not cyclic (it has two distinct subgroups of order r: ⟨b⟩ and the
  order-r subgroup of ⟨a⟩, which meet trivially);
  (b) `minFac |P| = r`;
  (c) F = ⟨y⟩ is cyclic, so `psi F = psiC |F|`;
  (d) `psiC |G| = psiC |P| * psiC |F|` (coprime);
  (e) chain `H_Lemma24`, `H_Thm9`, `hlmF_le_121_521` to get
  `psiRatio G < 121/521`, contradicting `679/2623 < psiRatio G`.
- **A6 Step 3, case (ii).** Nilpotent contradicts the hypothesis.
- **A7 Step 4 setup.** From a normal cyclic Sylow r-subgroup P with
  |P| = r^a, a > 0: obtain a complement F via
  `Subgroup.exists_right_complement'_of_coprime`; record
  `|F| = |G| / |P|`, coprimality, |F| odd, `9 ∣ |F|` (since r ≠ 3),
  `minFac |F| = 3`.
- **A8 Step 4a (all of F centralises P).** `psiRatio G = psiRatio F` (proved
  in Brief 17); F is not nilpotent (else G ≅ P × F would be); |F| < |G|; apply
  the induction hypothesis to F.
- **A9 `r_ge_seven`.** If some f ∈ F does not centralise P, then r ≥ 7. (The
  induced automorphism has order > 1 dividing both |F| (odd, coprime to r) and
  |Aut P| = r^(a−1)(r−1); so an odd ℓ ≥ 3 divides r − 1, which is even, so
  r − 1 ≥ 6.)
- **A10 Step 4b ratio form.** From `psi_eq_of_prime_power_complement` and
  `psi_of_cyclic` for P: `psiRatio G = (1 − u) z + u c` with
  u = |P| / psiC |P|, z = psi Z / psiC |F|, c = psi F / psiC |F|, Z the
  centraliser of P in F.
- **A11 Step 4b bounds.** c ≤ 1 from `H_AAI`; z ≤ 7/61 from `H_AAI` and
  `z_bound` (|Z| is a proper divisor of the odd |F|, with 9 ∣ |F|);
  u ≤ 7/43 from `u_bound` and A9; then `final_arith`.

If every A-lemma closes, `main_conditional` moves into a normal file
(`PsiQ2/Main.lean` or a new `PsiQ2/Assembly.lean`) and `Blueprint.lean` is
deleted or left with no theorem in it. If some do not, `Blueprint.lean` keeps
`sorry` **only inside the specific named A-lemmas that failed**, never in
`main_conditional` itself, so the report shows exactly which steps remain.

## T3 (stretch, only after T2 closes). Prove `Lemma24Statement`

The source proof is short. It uses the formula
ψ(G) = (p−1)²ψ(Z) + p·ψ(⟨a⟩)·ψ(⟨y⟩) with Z = C_⟨y⟩(⟨b⟩) (HLM, citing Theorem
3.2 of their Comm. Algebra paper), plus
ψ(⟨a⟩ × ⟨b⟩) = (p−1)² + p·ψ(⟨a⟩) and ψ(Z) < ψ(⟨y⟩). If you can prove the
statement from first principles in Lean, `main_conditional` drops to three
hypotheses. Call it proved only if `#print axioms` is clean. Do not start this
if T2 is incomplete.

## Integrity rules (unchanged from Brief 17)

- `check.sh` must pass: no `sorry`, `admit`, `axiom`, `native_decide`,
  `implemented_by`, `unsafe` or `debug.skipKernelTC` outside `Blueprint.lean`;
  Blueprint not imported; full `lake build` at the pin; axiom audit clean.
- Add `main_conditional` (if proved) and every new A-lemma to
  `AxiomAudit.lean`. Paste the full audit output in the report.
- `main_conditional` is "proved conditionally on H_AAI, H_Thm9, H_Thm31,
  H_Lemma24", never "proved". Never call the theorem new, novel or a discovery.
- Do not weaken `ResidualQ2Statement` or strengthen any hypothesis to make the
  proof go through. If a statement turns out to need changing, stop and report
  it with a counterexample or explanation, as Brief 17 did for `z_bound`.
- Update `DEPENDENCIES.md` row by row.

## Report

- Status of T0 (including the IdGroup result), T1, each A-lemma, T3.
- Full axiom audit output.
- Any statement that had to change, and why.
- Commit hashes; tag `brief-18` on the final pushed commit.

## Rules (unchanged)

- Never rebase, squash, amend or force-push anything already pushed. Never move
  a pushed tag.
- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`,
  `apk_`).
- No mathlib PRs, Zulip posts or other posting. Alby decides and posts.
