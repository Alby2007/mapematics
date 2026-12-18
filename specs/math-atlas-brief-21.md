# Math Atlas: Brief 21

**The equality case: characterise every group attaining 679/2623**

## Objective

`PsiQ2.main` (Brief 20) proves the bound. This brief proves which groups attain
it. Target (paper, Conjecture 3): for G of odd order with smallest prime divisor
3, 9 ∣ |G| and G not nilpotent,

  ψ′(G) = 679/2623  ⇔  G ≅ (C₇ ⋊ C₉) × C_m for some m ≥ 1 with gcd(m, 63) = 1,

where C₉ acts on C₇ with kernel of order 3. The direct factor C_m cannot be
dropped: (C₇ ⋊ C₉) × C₅ (order 315) attains the bound. GAP found exactly ten
equality groups of odd order ≤ 2000 (Brief 16e T3), all of this form.

## Conditions (unchanged from Brief 20)

1. `ResidualQ2Statement`, `main` and every existing proved declaration stay
   exactly as they are. New results get new names.
2. No new axioms, no `sorry` outside `Blueprint.lean`, no `native_decide`, no
   `set_option` overrides; `check.sh` must pass.
3. Statements are not weakened to make proofs easier. If one turns out to be
   false as stated, stop and report with a counterexample.

## T0. Housekeeping (first, own commit)

Commit unchanged: `review/independent_scoring/brief-20-scoring-results.md`,
`conjecture/proof_q2_case_draft.md`, `paper/` (the two files the reviewer
added), `specs/math-atlas-brief-21.md`.

## T1. The extremal group, explicitly (`PsiQ2/Extremal.lean`)

- **E1** Define `G63` as an explicit `SemidirectProduct` of
  `Multiplicative (ZMod 7)` by `Multiplicative (ZMod 9)`, where the generator
  of C₉ acts by x ↦ x². Docstring states the construction.
- **E2** Sanity, all proved: |G63| = 63; G63 is not nilpotent; the kernel of
  the action has order 3; `psiRatio G63 = 679/2623`.
- **E3** `semidirect_63_unique`: any group that is a semidirect product of a
  normal C₇ by a C₉ acting with kernel of order 3 is isomorphic to `G63`. (The
  two order-3 automorphisms of C₇ give isomorphic groups; prove this rather
  than assume it.)
- **E4** `psiRatio_G63_prod`: for m > 0 with gcd(m, 63) = 1,
  `psiRatio (G63 × Multiplicative (ZMod m)) = 679/2623`. For odd such m, the
  product also satisfies every hypothesis of `ResidualQ2Statement`.

## T2. The characterisation (`PsiQ2/Equality.lean`)

Define

```
def IsExtremal63 (G : Type u) [Group G] : Prop :=
  ∃ m : ℕ, 0 < m ∧ Nat.Coprime m 63 ∧
    Nonempty (G ≃* (G63 × Multiplicative (ZMod m)))
```

(adjust universes as needed, and document any adjustment), and prove

```
theorem equality_iff (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (h3 : (Fintype.card G).minFac = 3)
    (h9 : 9 ∣ Fintype.card G) (hnn : ¬ Group.IsNilpotent G) :
    psiRatio G = 679 / 2623 ↔ IsExtremal63 G
```

and the packaged statement `main_sharp`: the bound (from `main`) together with
`equality_iff`.

**Proof route** (reviewer's outline; follow it or improve it, and document
which):

The ⇐ direction is E4 transported along the isomorphism (`psi_mulEquiv`).

For ⇒, strong induction on |G|, re-running the proof of `main` with ≥ in place
of >:

1. **Step 1 still applies.** From ψ′(G) ≥ 679/2623 the averaging gives
   [G:⟨x⟩] ≤ (2623/2037)(r+1) < 2r, so Steps 2 and 3 go through.
2. **Case (iii) of Thm 3.1 is impossible**: it gives ψ′ < 121/521.
3. **Step 4a (F centralises P).** Then ψ′(F) = 679/2623 and F is in scope
   with |F| < |G|, so by induction F ≅ G63 × C_{m'}. Since P is the Sylow
   r-subgroup and F contains an element of order 7, r ≠ 7; also r ≠ 3. So
   G ≅ G63 × C_{m'} × C_{r^a} ≅ G63 × C_{m' r^a} with gcd(m' r^a, 63) = 1.
4. **Step 4b (F acts nontrivially).** ψ′ = (1−u)z + uc with u ≤ 7/43,
   z ≤ 7/61, c ≤ 1. The expression is strictly increasing in z (coefficient
   1 − u > 0), in c (coefficient u > 0) and in u (derivative c − z > 0 at the
   maximum), so equality forces u = 7/43, z = 7/61 and c = 1. Then:
   - u = 7/43 forces r = 7 and |P| = 7 (strict monotonicity in r and a);
   - c = 1 forces F cyclic (`aai_strict`);
   - z = 7/61 forces |Z| = |F|/3 with the 3-part of |F| exactly 9 (every
     other strict factor in `z_bound` is < 7/61, and all factors are ≤ 1);
   - so F ≅ C₉ × C_m with gcd(m, 3) = 1, 7 ∤ m (P is Sylow), C_m ≤ Z, and
     C₉ acts on P = C₇ with kernel of order 3. By E3,
     G ≅ G63 × C_m with gcd(m, 63) = 1.

Suggested named lemmas: `final_arith_eq` (equality case of `final_arith`),
`u_bound_eq`, `z_bound_eq`, `aai_eq_iff_cyclic`, `step4a_eq`, `step4b_eq`,
`isExtremal63_mul_cyclic` (absorbing a coprime cyclic factor).

## T3. Paper update

If T2 closes, update `paper/Sharp bound sums of element orders odd order.md`
in place:

- Conjecture 3 becomes **Theorem 3** with a short proof (the outline above,
  written as prose, no em dashes);
- Section 5 adds `equality_iff` and `main_sharp` to the list of formalised
  results;
- nothing else changes. Do not edit the .docx; the reviewer regenerates it.

If T2 does not close, do not touch the paper.

## T4 (computation only, after T2). Other smallest primes

The reviewer noticed that the formula behind 679/2623 matches the data for
q = 5 and 7 as well. With p the smallest prime with p ≡ 1 (mod q), the group
C_p ⋊ C_{q²} (action kernel of order q) gives

  B(q) = (1 − u)z + u,  u = p/(p² − p + 1),  z = ψ(C_q)/ψ(C_{q²}),

which equals 679/2623 (q = 3, p = 7), 7831/57831 (q = 5, p = 11) and
31547/569371 (q = 7, p = 29); the last two are exactly the maxima found in
Brief 16e T3. Using GAP and exact arithmetic:

1. For every odd-order, non-nilpotent group of order ≤ 2000 with smallest
   prime q and q² ∣ |G|, check ψ′(G) ≤ B(q). Report all groups attaining B(q).
2. Report the five largest ψ′ values per q and their structure descriptions,
   so near-misses from other configurations (for example an action coming from
   a prime larger than q) are visible.
3. The reviewer's restricted calculation (only groups of the form
   (C_p ⋊ C_ℓ) × cyclic, ℓ ≥ q prime, p the smallest prime ≡ 1 mod ℓ) says B(q)
   is **not** the general answer: for q = 17, 19, 31, 37, 43, … a configuration
   with ℓ > q (for example (C₄₇ ⋊ C₂₃) × C_{q²}) beats B(q). Those groups are
   far outside the SmallGroups range, so do not search for them; just note in
   the report whether anything in range contradicts B(q) for q = 3, 5, 7.
4. Do not formalise anything for T4.

## Report

T0 commit; E1 to E4 and T2 status with named lemmas; `#check` and
`#print axioms` for `equality_iff` and `main_sharp`; T3 done or not; T4 table;
commit hashes; tag `brief-21` on the final pushed commit.

## Rules (unchanged)

- Never rebase, squash, amend or force-push anything already pushed. Never move
  a pushed tag.
- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`,
  `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts,
  emails to authors, or other posting. Alby decides and posts.
