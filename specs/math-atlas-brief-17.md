# Math Atlas: Brief 17

**Lean blueprint for the residual q² theorem (stages 1 to 3, plus the dependency map)**

## Goal

Start a Lean 4 / mathlib formalisation of the draft proof in
`conjecture/proof_q2_case_draft.md` (read it in full first). This brief does
**not** aim for the full theorem. It aims for:

1. faithful definitions (stage 1);
2. the cyclic-group estimates, fully proved (stage 2);
3. the semidirect-product identity, fully proved or as far as it honestly goes
   (stage 3);
4. the two elementary structural steps that need no outside theorem (part of
   stage 4);
5. a precise statement of the final **conditional theorem** and a dependency
   map showing what is proved, what is assumed, and what is missing.

The theorem being targeted (draft, candidate, pending expert review):

> G finite of odd order, smallest prime divisor 3, 9 ∣ |G|, G not nilpotent
> ⇒ ψ(G)/ψ(C_|G|) ≤ 679/2623.

## Where to work

Use the repo's existing Lean project and its pinned mathlib. Put everything
under a new folder `lean/PsiQ2/` (or the equivalent location in the existing
project; say which in the report). Do not bump the mathlib pin. If something
needed is missing at the pin but present on mathlib master, record it in the
dependency map instead.

Reviewer has confirmed these exist on current mathlib master (check they exist
at the pin too): `Subgroup.exists_right_complement'_of_coprime`
(Schur–Zassenhaus), `card_sylow_modEq_one`, `IsCyclic.card_orderOf_eq_totient`,
`sum_card_orderOf_eq_card_pow_eq_one`, `SemidirectProduct`, `Group.IsNilpotent`,
`ZMod.AddAutEquivUnits`, `Commute.orderOf_mul_eq_mul_orderOf_of_coprime`,
`Prod.orderOf`. ψ itself is not in mathlib.

## Stage 1: definitions (`PsiQ2/Defs.lean`)

- `psi (G) [Group G] [Fintype G] : ℕ := ∑ g, orderOf g`.
- `psiC (n : ℕ) : ℕ`: ψ of a cyclic group of order n. Define it semantically
  (as ψ of `Multiplicative (ZMod n)` for n ≠ 0, or by an explicit
  `∑ d ∈ n.divisors, d * φ d` **with a proved lemma that the two agree**).
  Handle n = 0 explicitly; it must never be silently used.
- `psiRatio (G) : ℚ := (psi G : ℚ) / psiC (Fintype.card G)`. All ratios in ℚ.
  No natural-number division anywhere in a statement.
- Sanity lemmas, proved: `psi` of the trivial group is 1; `psiC 9 = 61`,
  `psiC 7 = 43`, `psiC 3 = 7`, `psiC 63 = 2623`; `psi` is invariant under
  group isomorphism; for a cyclic group `psi G = psiC (card G)`.

## Stage 2: cyclic estimates (`PsiQ2/Cyclic.lean`), all fully proved

- **C1** `psiC_prime_pow`: for prime p, `(p + 1) * psiC (p^a) = p^(2a+1) + 1`.
- **C2** `psiC_mul_coprime`: coprime m, n ⇒ `psiC (m*n) = psiC m * psiC n`.
- **C3** `psiC_lower` (HLM Lemma 2.3(4)): n > 1 with smallest prime q and
  largest prime p ⇒ `(q : ℚ) * n^2 / (p + 1) ≤ psiC n`. (Proof idea: each prime
  power factor gives ψ(C_{p^a}) > p^{2a}·p/(p+1); the product of p_i/(p_i+1)
  over increasing primes telescopes to ≥ p₁/(p_t+1).)
- **C4a, C5a** (monotonicity, prove these as separate named lemmas, as in the
  draft): u(r,a+1) < u(r,a); u(r,1) decreasing in r; R(ℓ,a) > R(ℓ,a+1) via
  (ℓ²−1)² > 0.
- **C4** `u_bound`: prime r ≥ 7, a ≥ 1 ⇒ `(r^a : ℚ) / psiC (r^a) ≤ 7/43`.
- **C5** `z_bound`: 9 ∣ s, d ∣ s, d ≠ s ⇒ `(psiC d : ℚ) / psiC s ≤ 7/61`.
- **C6** `final_arith`: 0 ≤ u ≤ 7/43, 0 ≤ z ≤ 7/61, c ≤ 1 ⇒
  `(1 - u) * z + u * c ≤ 679/2623`.
- **C7** `small_index` (draft Step 1): if `679/2623 < psiRatio G`, |G| has
  smallest prime 3 and largest prime r, then some x has
  `(Fintype.card G : ℚ) / orderOf x < 2 * r`.

## Stage 3: the semidirect identity (`PsiQ2/Semidirect.lean`)

State it **internally** (subgroups of one group G), because stage 4 needs it
that way: P ⊴ G cyclic, F ≤ G a complement with coprime orders, Z = centraliser
of P in F. Then
`psi G = psi P * psi Z + card P * (∑ f ∈ F \ Z, orderOf f)`.

Suggested sub-lemmas (HLM Lemma 2.3(6),(7)):
- **S1** each f ∈ F acts on P trivially or fixed-point-freely (HLM Lemma
  2.3(7); the draft's main argument does not cite it, but the identity's proof
  needs it);
- **S2** if f acts fixed-point-freely, every element of the coset P·f is
  conjugate to f (so has the same order);
- **S3** if f centralises P, `orderOf (x * f) = orderOf x * orderOf f`;
- **S4** assemble the sum.
If S2 or S4 does not close, stop at what is proved and record exactly what is
missing. Do not substitute a weaker statement under the same name.

## Stage 4 (partial): elementary structural steps (`PsiQ2/Structure.lean`)

- **T-Step2** (draft Step 2): G of odd order, r the largest prime of |G|,
  x ∈ G with [G:⟨x⟩] < 2r and r ∤ [G:⟨x⟩] ⇒ G has a normal cyclic Sylow
  r-subgroup.
- **T-Step4a** (draft 4a, the descent): if P is a normal cyclic Sylow
  r-subgroup centralised by its complement F, then `psiRatio G = psiRatio F`.

## Stage 5: the conditional theorem (`PsiQ2/Main.lean`)

Write the main statement with every outside result as an **explicit hypothesis
argument**, never as `axiom`:

- `H_AAI`: for every finite group H, `psi H ≤ psiC (card H)` (Amiri,
  Jafarian Amiri, Isaacs 2009);
- `H_Thm9`: for every non-cyclic finite group H with smallest prime q,
  `psiRatio H ≤ (q^4+q^3-q^2+1)/(q^5+1)` (HLM, arXiv:1901.09662);
- `H_Thm31`: the prime-index trichotomy (HLM, Comm. Algebra 47 (2019),
  Theorem 3.1), in the form quoted in the draft's "Results used" list: for
  every finite group G with r the largest prime divisor of |G| and a cyclic
  subgroup X of index r, the Sylow r-subgroup P is normal, it has a complement
  K ≤ X, and G is nilpotent, or P is cyclic, or G has the (⟨a⟩×⟨b⟩) ⋊ ⟨y⟩ form.
  The original paper has not been read by us; the docstring must say the
  statement comes from a secondary quotation. Keep every hypothesis of the
  quote (finite G, r largest prime, index exactly r) and add none of your own;
- `H_Lemma24`: HLM Lemma 2.4 as quoted in the draft.

Each hypothesis gets a docstring quoting the source statement it encodes and
listing any difference between the Lean statement and the source. Do not make
any hypothesis stronger than its source; a too-strong hypothesis can make the
whole theorem vacuous. Then:

- if stages 2 to 4 suffice, **prove** `main_conditional` from the hypotheses;
- otherwise state it in `PsiQ2/Blueprint.lean` (the only file allowed to
  contain `sorry`) and list exactly which steps remain.

## Out of scope for this brief

The equality case (ψ′ = 679/2623 ⇒ G ≅ (C7 ⋊ C9) × C_m) is not part of Brief
17. The draft only sketches it. Do not start it.

## Dependency map (`lean/PsiQ2/DEPENDENCIES.md`)

One row per step of the draft proof, with columns: draft step, Lean name,
status (`proved` / `hypothesis` / `blueprint-sorry` / `not started`), source,
notes. Plus a short list of which hypotheses could realistically be proved
later and roughly how big each is.

## Integrity rules (enforced by a script, `lean/PsiQ2/check.sh`)

- Every file except `Blueprint.lean` contains no `sorry`, `admit`, `axiom`,
  `native_decide`, `implemented_by`, `unsafe`, or `debug.skipKernelTC`.
- For every theorem the report calls **proved**, `#print axioms` lists only
  `propext`, `Classical.choice`, `Quot.sound`. Paste the output into the
  report.
- `Blueprint.lean` is not imported by any other file, and nothing in it may
  be called proved.
- A theorem that depends on an `H_*` hypothesis is "proved conditionally on
  H_…", never just "proved".
- The whole folder builds with `lake build` at the pin.

## Report

- Stage-by-stage status table (the dependency map summary).
- `#print axioms` output for each proved theorem.
- Exactly what blocked anything not finished.
- Any place where a Lean statement differs from the draft's mathematics.
- Commit hash; tag `brief-17` on the pushed commit.

## Rules (unchanged)

- Never rebase, squash, amend or force-push anything already pushed. Never move
  a pushed tag.
- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`,
  `apk_`).
- Nothing is called new, novel or a discovery. The theorem is a candidate,
  pending expert review.
- No mathlib PRs, Zulip posts or other posting. Alby decides and posts.
- Also commit the uncommitted working-tree changes left by the reviewer:
  `conjecture/proof_q2_case_draft.md`, the citation fix in
  `conjecture/candidates_for_review_v5.md` and
  `conjecture/sketch_q2_case_16e.md`, `docs/corrections.md`, and
  `review/independent_scoring/brief-16e-scoring-results.md`. Commit these
  first, as their own commit, unchanged.
