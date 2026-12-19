# Math Atlas: Brief 22

**Refactor PsiQ2 into a reusable library, with q = 3 as an instance of a parametric framework**

## Objective

So far the Lean development is organised around one theorem. Before the
general-q programme, restructure it so that:

1. theorem-independent results live in reusable `General/` modules;
2. the proof of the bound is a **parametric framework theorem** whose
   numerical inputs are explicit hypotheses;
3. the q = 3 theorem (`main`, `main_sharp`) is obtained as an **instance** of
   that framework, not as a standalone proof;
4. no structural lemma is proved twice with different constants.

This is a behaviour-preserving refactor plus one new theorem (the framework).
No new mathematics about specific q is required.

## Hard constraints

1. **Statement freeze.** Every declaration that exists at tag `brief-21` keeps
   its exact name and exact type. Proofs may change; statements may not.
   Enforced by T1's fingerprint check.
2. No new axioms; no `sorry` outside `Blueprint.lean`; no `native_decide`; no
   `set_option` overrides; `check.sh` passes at every commit.
3. Do not move or delete pushed tags; do not rewrite history.
4. Work in small commits, each building green, so a broken step is easy to
   find.

## T0. Housekeeping (first, own commit)

Commit unchanged: `review/independent_scoring/brief-21-scoring-results.md`,
`paper/Sharp bound sums of element orders odd order.md`,
`paper/Sharp bound sums of element orders odd order.docx`,
`specs/math-atlas-brief-22.md`.

## T1. Statement fingerprint (before touching anything)

Write `lean/PsiQ2/fingerprint.sh` (or a Lean script) that prints, for every
declaration in the `PsiQ2` namespace, its full name and its type
(`#check @name`, pretty-printed with a fixed width and options). Run it at
`brief-21`, commit the output as `lean/PsiQ2/FINGERPRINT_brief21.txt`, and add
a step to `check.sh` that fails if any declaration listed there is missing or
has a different type. New declarations are allowed; changed ones are not.

## T2. Target layout

```
lean/PsiQ2/
├── General/
│   ├── ElementOrderSums.lean     -- psi, psiC, psiRatio, psi_mulEquiv, product formulas
│   ├── CyclicArithmetic.lean     -- psiC_prime_pow, psiC_mul_coprime, psiC_lower, R(ℓ,b), u(r,a)
│   ├── CyclicMaximality.lean     -- AAI (strict and ≤), equality ⇒ cyclic
│   ├── SemidirectIdentities.lean -- HLM Lemma 2.3(6) identity, Lemma 2.4 formula and inequality
│   ├── CoprimeActions.lean       -- fixed-point-free dichotomy, coset conjugacy, Aut of cyclic p-groups
│   ├── SylowSmallIndex.lean      -- small-index element ⇒ normal cyclic Sylow, Schur-Zassenhaus setup
│   ├── PrimeIndex.lean           -- HLM Thm 3.1 and the odd p-group classification
│   └── EqualityTools.lean        -- equality cases of the arithmetic, absorbing coprime cyclic factors
├── Parametric/
│   ├── Hypotheses.lean           -- the numerical hypothesis bundle (T3)
│   ├── Bounds.lean               -- parametric_bound (T3)
│   ├── ExtremalConstruction.lean -- C_p ⋊ C_{q²} with kernel C_q, its psiRatio as a formula in p, q
│   └── Classification.lean       -- stretch (T5)
├── Q3/
│   ├── Main.lean                 -- q = 3 instance: hypotheses discharged, main
│   └── Equality.lean             -- G63, equality_iff, main_sharp
└── GeneralQ/
    ├── Main.lean                 -- definitions only (T6)
    └── Equality.lean             -- definitions only (T6)
```

Adjust names if a better split appears, and document it in
`lean/PsiQ2/ARCHITECTURE.md` (one paragraph per module: what it contains, what
it depends on). The old files (`Defs.lean`, `Cyclic.lean`, `Thm31.lean`,
`Equality.lean`, …) become thin compatibility modules that only import the new
ones, so existing imports keep working. The dependency graph must be acyclic
with `General` depending on nothing in `Parametric`, `Q3` or `GeneralQ`.

## T3. The parametric framework theorem

Generalise the proof of `main` with the prime q and the target constant c as
parameters. Steps 1–4 of the paper's proof become general lemmas, and every
place where a specific number was used becomes a hypothesis. Suggested shape:

```
structure Q2Hypotheses (q : ℕ) (c : ℚ) : Prop where
  q_prime   : q.Prime
  q_odd     : q ≠ 2
  c_pos     : 0 < c
  step1     : ∀ r, r.Prime → q < r → ((r : ℚ) + 1) < 2 * q * r * c
  case3     : ∀ r, r.Prime → q < r → (∃ ℓ, ℓ.Prime ∧ q ≤ ℓ ∧ ℓ ∣ r - 1) → hlmF r ≤ c
  step4b    : ∀ (r a s d ℓ : ℕ), r.Prime → q < r → 0 < a → Odd s →
                s.minFac = q → q ^ 2 ∣ s → d ∣ s → d ≠ s →
                ℓ.Prime → q ≤ ℓ → ℓ ∣ s / d → ℓ ∣ r - 1 →
                (1 - u r a) * (psiC d / psiC s) + u r a ≤ c

theorem parametric_bound {q : ℕ} {c : ℚ} (H : Q2Hypotheses q c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G → psiRatio G ≤ c
```

where `u r a = r^a / psiC (r^a)`. The exact fields are yours to choose, but:

- each field must be a **purely numerical** statement (primes, divisors,
  rationals), so that discharging it for a given q is arithmetic, never group
  theory;
- each field must be **necessary for the proof as written**, not a restatement
  of the conclusion. In particular `step4b` must range over every
  configuration the Step 4b argument can actually produce (r prime above q,
  ℓ ≥ q prime dividing both r − 1 and [F : Z], and so on), and nothing about
  groups may appear in it;
- document in `Hypotheses.lean` which proof step consumes each field.

Then in `Q3/Main.lean`:

- prove `q3_hypotheses : Q2Hypotheses 3 (679/2623)` from the existing
  arithmetic (`u_bound`, `z_bound`, `hlmF_le_121_521`, …);
- reprove `main` as `fun G => parametric_bound q3_hypotheses G …` (or
  equivalent). Its statement must not change.

Also prove, in `Parametric/ExtremalConstruction.lean`, the general formula: for
primes q, p with q odd and q ∣ p − 1, the group C_p ⋊ C_{q²} whose action has
kernel of order q satisfies
`psiRatio = (1 − u p 1) * (psiC q / psiC (q^2)) + u p 1`, and is odd,
non-nilpotent, with minFac q and q² ∣ order. `psiRatio_G63` should then follow
as the instance q = 3, p = 7.

## T4. Equality tools, generalised where cheap

Move into `General/EqualityTools.lean`, in parametric form where the proof is
the same: the equality case of the final arithmetic (u, z, c all forced to
their maxima), the equality case of AAI, the absorption of a coprime cyclic
direct factor, and uniqueness of C_p ⋊ C_{q²} with kernel C_q up to
isomorphism (any two such actions differ by a power automorphism of C_{q²}).
`equality_iff` and `main_sharp` keep their statements; their proofs should use
these tools.

## T5 (stretch, only after T1–T4). Parametric equality

If time allows: a parametric equality theorem in `Parametric/Classification.lean`
saying that, under `Q2Hypotheses q c` plus explicit numerical **equality**
hypotheses (for example, that c is attained only by the configuration
r = p, a = 1, [F : Z] = q, v_q(s) = 2), every group attaining c is
(C_p ⋊ C_{q²}) × C_m with gcd(m, pq) = 1. Then derive `equality_iff` from it.
Skip this if T1–T4 are not fully green.

## T6. GeneralQ placeholders (definitions only)

In `GeneralQ/Main.lean`, define (no theorems, no sorry):

- `sgConfigValue (ℓ p : ℕ) : ℚ`, the ψ′ value of (C_p ⋊ C_ℓ) × cyclic with
  faithful action, and `qConfigValue (q p : ℕ) : ℚ` for C_p ⋊ C_{q²};
- `GeneralQConjecture (q : ℕ) : Prop`, stating that for every group in scope
  for q, ψ′ ≤ the maximum of these configuration values over primes ℓ ≥ q
  and p ≡ 1 (mod ℓ). Document in its docstring that this is a conjecture from
  the reviewer's restricted calculation, not a theorem.

## Report

- New module tree and `ARCHITECTURE.md`.
- Fingerprint check output (no changed statements).
- `#check @PsiQ2.parametric_bound`, `#check @PsiQ2.q3_hypotheses`,
  `#print axioms` for both and for `main`, `main_sharp`.
- Line counts per module before and after, and a list of lemmas that were
  duplicated before and are now single generic results.
- What T5 achieved, if attempted.
- Commit hashes; tag `brief-22` on the final pushed commit.

## Rules (unchanged)

- Never rebase, squash, amend or force-push anything already pushed. Never move
  a pushed tag.
- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`,
  `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts,
  emails to authors, or other posting. Alby decides and posts.
