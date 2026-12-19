# Math Atlas: Brief 26

**Which family wins: the extremal-family transition**

## Objective

Brief 25 proved that the sharp bound for smallest prime q is c(q). This is the
largest ψ′ over two families:

- **Family A**: C_p ⋊ C_{q²}, with value `qConfigValue q p`;
- **Family B**: (C_{p′} ⋊ C_ℓ) × C_{q²} with ℓ > q, with value `sgConfigValue ℓ p′`.

This brief asks which family attains c(q), and why. The aim is to replace
"enumerate configurations" with a short, exact rule that ties the answer to
Sophie Germain prime gaps, and to formalise the rule where it is clean.

Questions to answer, each with a theorem where possible and data where not:

1. Can c(q) be computed from a bounded, explicit list of candidates?
2. Where does each family win, and is there an exact criterion?
3. Can the two families (or two configurations) tie?
4. What is the first transition, and how close does the data come to a second one?

## The mathematics (reviewer's; re-derive, do not cite)

Write u(p) = p/(p² − p + 1), R = R(q, 2) = (q³ + 1)/(q⁵ + 1), and
p_A(q) = 2kq + 1 for the smallest prime ≡ 1 (mod 2q). Call **k = k(q)** the
*index* of q. So k = 1 exactly when q is a Sophie Germain prime.

### 1. Finite candidate theorem

- A(q, p) = u(p) + (1 − u(p))R is strictly decreasing in p, so the best
  family-A value is A(q, p_A).
- S(ℓ, p′) = u(p′) + (1 − u(p′))/(ℓ² − ℓ + 1) is strictly decreasing in p′
  and in ℓ.
- For ℓ > q we have ℓ² − ℓ + 1 > 1/R, so the z-part of S is below the
  z-part of A. Since (1 − u)z + u is increasing in u and in z,
  **S(ℓ, p′) < A(q, p_A) whenever p′ ≥ p_A**. So only p′ < p_A can compete.
- Write p′ = 2jℓ + 1 (p′ ≡ 1 mod ℓ and odd). Then p′ < p_A with ℓ > q forces
  j < k. For fixed j, S is largest at the smallest prime ℓ > q with 2jℓ + 1
  prime.

**Theorem (finite candidates).** Let ℓ_j be the smallest prime ℓ > q with
2jℓ + 1 prime and 2jℓ + 1 < p_A, when one exists. Then

c(q) = max( A(q, p_A), max_{1 ≤ j < k} S(ℓ_j, 2jℓ_j + 1) ).

So c(q) is the largest of at most k explicit numbers. For k = 1 (q Sophie
Germain) family A wins, strictly. The reviewer checked this rule against brute
force for every prime q < 2000: no mismatches.

### 2. Exact transition rule for index 2 (4q + 1 prime, 2q + 1 composite)

Only j = 1 competes, so the question is whether S(ℓ₁, 2ℓ₁ + 1) > A(q, 4q + 1),
where ℓ₁ is the smallest Sophie Germain prime above q. Treat ℓ = 2q − c as a
real variable, clear denominators, and look at the sign for large q:

- c = 5: S < A for every q ≥ 28 (largest real root ≈ 27.86);
- c = 6: S > A for every q ≥ 3 (largest root ≈ 2.60); c = 7 has root ≈ 3.07.

Since S is decreasing in ℓ and ℓ is odd:

**Theorem (index 2).** For q ≥ 29 of index 2, family B wins iff there is a
Sophie Germain prime ℓ with q < ℓ ≤ 2q − 7; otherwise family A wins. Ties are
impossible (both inequalities are strict). The two index-2 primes below 29 are
7 and 13, and both fall on the A side, consistent with the rule.

### 3. General index

The same expansion gives the j-th threshold ℓ ≈ (k/j)q − 2(k² − j²)/j. For
j = 1, the reviewer's sympy check: S(kq − c) − A(q, 2kq + 1) is positive for
large q exactly when c ≥ 2(k² − 1), for k = 2, 3, 4. The largest real roots at
c = 2(k² − 1) are about 2.6, 5.0 and 7.2. So:

**Conjecture/target (j = 1 sufficiency).** If q has index k ≥ 2 and there is a
Sophie Germain prime ℓ with q < ℓ ≤ kq − 2(k² − 1), then family B wins. Prove it
for all k, or for k ≤ some K with explicit q₀(k). It is vacuous unless
kq − 2(k² − 1) > q.

## Constraints (unchanged)

1. Fingerprint baselines brief-21 to brief-24 stay identical; add
   `FINGERPRINT_brief25.txt` at tag `brief-25`.
2. No new axioms; no `sorry` outside `Blueprint.lean`; no `native_decide`; no
   `set_option` overrides; `check.sh` passes at every commit.
3. Never rebase, squash, amend or force-push anything already pushed. Never move a
   pushed tag. Small commits, each building green.
4. New declarations alongside old ones.

## T0. Housekeeping (own commit)

Commit unchanged:

- `review/independent_scoring/brief-25-scoring-results.md`;
- `paper/Sharp bound sums of element orders odd order.md`;
- `paper/Sharp bound sums of element orders odd order.docx`;
- `specs/math-atlas-brief-26.md`.

## T1. Finite candidate theorem (`GeneralQ/Candidates.lean`)

- `primeIndex q` (the k above), with `primeIndex_spec`: 2·k·q + 1 is prime and is
  the smallest such. Existence comes from mathlib's Dirichlet theorem
  (`Nat.forall_exists_prime_gt_and_zmodEq` or the `ZMod` form in
  `Mathlib/NumberTheory/LSeries/PrimesInAP.lean`), or from the primes-≡-1 result
  used in Brief 25.
- `sgConfigValue_lt_qConfigValue_of_le`: ℓ > q and p′ ≥ p ⟹ S(ℓ, p′) < A(q, p).
- `configMax_eq_candidates`: the theorem in §1, stated with `IsConfigMax`.
- `configMax_eq_familyA_of_sophieGermain`: k = 1 ⟹ c(q) = A(q, 2q + 1), and no
  family-B value equals it.

## T2. Index-2 transition (`GeneralQ/Transition.lean`)

- `familyB_wins_iff_of_index_two : q.Prime → 29 ≤ q → primeIndex q = 2 → (c(q) = S(ℓ, 2ℓ+1) for some ℓ ↔ ∃ ℓ, ℓ.Prime ∧ (2ℓ+1).Prime ∧ q < ℓ ∧ ℓ ≤ 2q − 7)`.
  State it cleanly; use the two shifted-polynomial certificates (c = 5 for q ≥ 29;
  c = 7 for q ≥ 5), plus monotonicity in ℓ.
- `no_tie_of_index_two`: for q ≥ 29 of index 2, no family-A value equals a
  family-B value at the maximum.
- Check q = 7 and q = 13 against the rule (both A).

## T3. Stretch: general index, j = 1

`familyB_wins_of_sg_prime_le`: index k ≥ 2, a Sophie Germain prime ℓ with
q < ℓ ≤ kq − 2(k² − 1), and q ≥ q₀(k) ⟹ family B wins. Prove it for all k if a
uniform q₀(k) (expected about 2.3k) works; otherwise for k ≤ 6, and report the
roots. Write the general threshold δ_{j,k} = 2(k² − j²)/j in the docs as
derived, not proved, unless proved.

## T4. Data (Python or C, exact comparisons for the top two candidates)

For every prime 5 ≤ q ≤ 10⁷ (or as far as runs in under an hour), using the T1
candidate list, record:

- k(q), the winner, and the maximising configuration;
- every q where family A wins with k ≥ 2;
- whether the family-B winner is ever not of the form (ℓ₁, 2ℓ₁ + 1) with ℓ₁ the
  next Sophie Germain prime (that is, j ≥ 2 winning);
- any exact ties between the top two candidates;
- the smallest relative margin between first and second;
- the closest approach to a second transition: max over k ≥ 2 of
  ℓ₁ / (kq − 2(k² − 1)), and where it occurs;
- the distribution of k.

Cross-check the candidate rule against brute force for q < 5000. Output
`data/brief26_transition.csv` (summary rows plus every exception) and
`docs/brief26_transition.md` with the rules, the data, and a plain statement of
what is proved and what is observed.

## T5. Ties (investigation)

Try to prove that a family-A value never equals a family-B value, and that two
family-B values with different (ℓ, p′) never coincide. Their denominators are
built from p² − p + 1, ℓ² − ℓ + 1 and q⁴ − q³ + q² − q + 1 (= Φ₁₀(q)), so
valuations or factorisation may decide it. Lean only if you get a proof. Report
partial progress honestly.

## T6. The difficulty of SGCondition (small, Lean)

`infinite_sophieGermain_of_forall_sgCondition : (∀ q, q.Prime → 5 ≤ q → SGCondition q) → {ℓ | ℓ.Prime ∧ (2ℓ+1).Prime}.Infinite`.

Proof: by Dirichlet there are infinitely many primes q ≡ 1 (mod 15). For these,
3 ∣ 2q + 1 and 5 ∣ 4q + 1, so SGCondition q supplies a Sophie Germain prime in
(q, 2q). Letting q grow gives infinitely many. This records in Lean that the
universal condition is at least as hard as the infinitude of Sophie Germain
primes, which is open. Do not attempt the condition itself.

## T7. Audit

- `#check` and `#print axioms` for every new endpoint.
- `#print primeIndex`.
- Fingerprints for all baselines.

## Out of scope

- Proving SGCondition or any Sophie Germain gap statement.
- The paper (the reviewer updates it).
- Any mathlib PR.

## Report

T0 to T7 status, audit output, the data bound reached in T4 with its headline
numbers, commit hashes, tag `brief-26` on the final pushed commit.

## Rules (unchanged)

- No secrets in commits (scan for `ANTHROPIC_API_KEY=`, `cog_`, `ghp_`, `apk_`).
- Nothing is called new, novel or a discovery. No mathlib PRs, Zulip posts,
  emails to authors, or other posting. Alby decides and posts.
