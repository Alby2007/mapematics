# GT Track: Brief 15

The sharp theorem for every power of the smallest prime: qᵏ ∣ n, k ≥ 1

This is a **proof brief**. It adds Lean files and does not touch the paper: under `AGENTS.md`, the reviewer updates the paper after the brief passes review. It has three checkpoints; stop at each one and report before continuing.

Read `AGENTS.md` first, especially *No proof artifacts, ever*, *Frozen means frozen*, *Honesty framing* and *Git discipline*.

## Kickoff prompt

Paste this into Claude Code, started in the repository root:

> Read `AGENTS.md`, then `specs/gt-brief-15.md` in full. Run Step 0 and Workstream 0, then stop and report Checkpoint A. Do not write any Lean before I reply. Do not push, tag, or touch `master`.

## Aim

`generalQ_sharp` (gt-brief-14) assumes q² ∣ n. Replace 2 by any k ≥ 1. The two extremal families become

- C_p ⋊ C_{qᵏ}, with p ≡ 1 (mod q) and the action of order q;
- (C_p ⋊ C_ℓ) × C_{qᵏ}, with ℓ > q, p ≡ 1 (mod ℓ) and faithful action.

```lean
theorem generalQ_sharp_pow (q k : ℕ) (hq : q.Prime) (h3 : 3 ≤ q) (hk : 1 ≤ k)
    (c : ℚ) (hc : IsPowConfigMax q k c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ k ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsPowExtremal q k c G)

theorem exists_powConfigMax {q k : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) (hk : 1 ≤ k) :
    ∃ c : ℚ, IsPowConfigMax q k c
```

Two consequences are also targets: the case k = 2 agrees with `generalQ_sharp`, and the case k = 1 gives a second proof of `HlmCorollary2Statement` (the 85/301 criterion) that uses no `HLM*` module.

**Status of the mathematics.** The argument was written by Claude in a chat review. The changed identity in P2 was checked by computer algebra. The statement held for all 1,011 non-nilpotent groups of odd order below 2000, taking k to be the exact exponent of q. It has not been refereed and is not in Lean. Treat it as a claim to be tested.

**Notation.** k is the exponent of q. The letter a stays reserved for |P| = rᵃ, as in the existing files.

## Step 0. Foundation

1. Work in the local clone. Expect branch `gt-brief-14-work` at `17fe928`. The brief 14 work is not on GitHub, so a fresh clone will not do. If `HEAD` differs or `git status` is not clean apart from this file, stop and report. Do not stash or discard anything.
2. Create `gt-brief-15-work` from that commit. All work goes there.
3. `cd lean && lake exe cache get && lake build && bash PsiQ2/check.sh`. Never build mathlib from source. On Windows use Git Bash. If the baseline fails, stop.
4. Commit this file unchanged, by copying it rather than retyping it, as `specs/gt-brief-15.md`.

## The mathematics

Write u(p) for `u p 1`, and for a prime ℓ and b ≥ 1 put

R(ℓ, b) = ψ(ℓᵇ⁻¹)/ψ(ℓᵇ) = (ℓ²ᵇ⁻¹ + 1)/(ℓ²ᵇ⁺¹ + 1), V(ℓ, b, p) = (1 − u(p))·R(ℓ, b) + u(p).

The first family has value V(q, k, p), the second V(ℓ, 1, p). So V(q, 2, p) is `qConfigValue q p` and V(ℓ, 1, p) is `sgConfigValue ℓ p`. Let c be the largest value over both families.

### P1. The cyclic drop

Let s ≠ 0, d ∣ s, ℓ prime, ℓ ∣ s/d, b ≥ 1 and ℓᵇ ∣ s. Then ψ(d)/ψ(s) ≤ R(ℓ, b), with equality if and only if the exponent of ℓ in s is b and dℓ = s.

*Proof.* d divides s/ℓ, so ψ(d) ≤ ψ(s/ℓ), with equality only if d = s/ℓ. If B ≥ b is the exponent of ℓ in s, multiplicativity gives ψ(s/ℓ)/ψ(s) = R(ℓ, B). Finally R(ℓ, ·) is strictly decreasing: R(ℓ, b) > R(ℓ, b + 1) reduces to (ℓ² − 1)² > 0. ∎

This one lemma replaces `sg_z_bound` and `sg_z_bound_eq` (ℓ = q, b = k) and covers the second family (b = 1).

### P2. The numerical input

For every odd prime q and k ≥ 1: c > R(q, k) > 1/q² > `tauCube q`.

*Proof.* Some prime p ≡ 1 (mod q) exists and V(q, k, p) = R + u(1 − R) > R. Next, q²(q²ᵏ⁻¹ + 1) − (q²ᵏ⁺¹ + 1) = q² − 1 > 0. Finally

1/q² − tauCube q = (q + 1)(4q² − 7q − 6) / (2q⁴(q² + 3q + 3)),

and at q = v + 3 the factor 4q² − 7q − 6 is 4v² + 17v + 9. ∎

**Do not use z₀ < c.** R(q, k) < z₀ for k ≥ 3, so `Q2HypothesesV5` and `exists_zpowers_index_lt_q_mul_of_z0` cannot be reused as they stand. The right input is 1/q² < c.

### P3. Step 1

If 1/q² < c ≤ ψ′(G), then some x ∈ G has [G : ⟨x⟩] < qr. The proof is that of `exists_zpowers_index_lt_q_mul_of_z0`, which uses z₀ only through 1 < z₀q². The index is at most Π/c < q²·(r/q), where Π = ∏(p + 1)/p ≤ r/q.

### P4. The exceptional case

If r > q is prime and some prime ℓ ≥ q divides r − 1, then `hlmF r` < u(r) < V ≤ c, where V is V(q, k, r) if ℓ = q and V(ℓ, 1, r) if ℓ > q.

### P5. Assembly

Prove a single statement by strong induction on |G|:

> If G is in scope and c ≤ ψ′(G), then G is extremal.

The bound follows, because extremal groups have ψ′ = c. This avoids the separate bound and equality inductions of the V5 files.

1. *Largest prime.* r > q, since otherwise G is a q-group. This needs only q ∣ n, which follows from `minFac = q`.
2. *Step 1.* P3, then `step1_index_lt_q_mul_r`.
3. *Index r.* `thm31Statement_proved`. The nilpotent case is excluded, and the exceptional case contradicts P4.
4. *P cyclic, not normal.* `psiRatio_le_tauCube` with P2 gives ψ′(G) < c.
5. *P cyclic and normal, G = P ⋊ F.* As r ≠ q, qᵏ ∣ |F|. Let Z = C_F(P).
   - If Z = F, use the induction hypothesis on F, with the same k and c.
   - If Z ≠ F, some prime ℓ ≥ q divides both [F : Z] and r − 1. Apply P1 with s = |F|, d = |Z|, and b = k if ℓ = q, b = 1 if ℓ > q. This gives c ≤ ψ′(G) ≤ (1 − u(r))·R(ℓ, b) + u(r) = V(ℓ, b, r) ≤ c. Equality forces |P| = r, F cyclic, [F : Z] = ℓ and exponent of ℓ in |F| equal to b.

### P6. The case k = 1

At q = 3 the maximum is V(3, 1, 7) = 85/301. For ℓ ≥ 5 and p ≥ 11, V(ℓ, 1, p) ≤ 1/21 + 11/111 < 85/301. Every configuration with ℓ ≥ 5 has p ≥ 2ℓ + 1 ≥ 11, so this one estimate covers the second family at q = 3 and both families at q ≥ 5. With `generalQ_sharp_pow` at k = 1 and q = minFac n, every non-nilpotent group of odd order has ψ′ ≤ 85/301, and equality forces the (3, 7) configuration.

## Workstream 0. Try to break it (no Lean)

1. Write `scripts/gt_pow_extension_check.py`, in exact arithmetic:
   - the identity and shifted form in P2, and 1/q² < R(q, k), over a stated range;
   - P1, including its equality case, over all odd s in a stated range and all (d, ℓ, b);
   - V(q, 2, p) and V(ℓ, 1, p) against the formulas for `qConfigValue` and `sgConfigValue`;
   - the numbers in P6.
2. Read P1–P6 as a hostile referee. Look especially for a hidden use of k ≥ 2, for places where k is confused with the exact exponent of q in n, and for uses of z₀.
3. Confirm by reading that `step1_index_lt_q_mul_r`, `thm31Statement_proved`, `psiRatio_le_tauCube`, `false_of_primeIndexCase3_of_ge_with_dvd`, `step4b_extremal_primePrime` and `step4a_eq_primePrime` do not assume q² ∣ n.

**Checkpoint A.** Report every defect found, or say plainly that none was found and what was not checked. Stop.

## Workstream 1. Arithmetic and the extremal groups

All files are additive. Do not edit any frozen declaration. File names may change if imports require it; say so.

| New file under `lean/PsiQ2/` | Content | Start from |
| --- | --- | --- |
| `General/CyclicDropPow.lean` | `dropRatio` (R), its monotonicity, P1 | `psiC_prime_pow`, `psiC_prime_pow_strictMono_sg`, `psiC_div_eq_inv_quad_of_prime_dvd_div` |
| `General/SylowIndexInvSq.lean` | P3 | `General/SylowIndexSharp.lean`; reuse `prod_succ_div_le_div` and `sq_le_prod_succ_div_mul_psiC` |
| `GeneralQ/PowConfig.lean` | `powConfigValue`, `IsPowConfigMax`, `exists_powConfigMax`, P2, P4 | `GeneralQ/ConfigMax.lean`, `GeneralQ/MaximalHypotheses.lean`, `tauCube_lt_z0` |
| `Parametric/PowExtremal.lean` | the group C_p ⋊ C_{qᵏ}: order, kernel, non-nilpotence, ψ′ formula, uniqueness; `IsPowExtremalAt` | `Parametric/ExtremalConstruction.lean`, with `cyclicAutAction` and `card_cyclicAutAction_ker` from `PrimePrimeExtremal.lean`, which already allow any n |
| `Parametric/PowClassification.lean` | Steps 4a and 4b structure for qᵏ | `step4b_extremal_param`, `step4a_eq_param` in `Parametric/Classification.lean` |

Definitions. Adjust binders freely, but not content:

```lean
def dropRatio (ℓ b : ℕ) : ℚ := (psiC (ℓ ^ (b - 1)) : ℚ) / psiC (ℓ ^ b)

def powConfigValue (ℓ b p : ℕ) : ℚ := (1 - u p 1) * dropRatio ℓ b + u p 1

def IsPowConfigurationValue (q k : ℕ) (v : ℚ) : Prop :=
  (∃ p : ℕ, p.Prime ∧ q ∣ p - 1 ∧ v = powConfigValue q k p) ∨
    IsSGConfigurationValue q v

def IsPowConfigMax (q k : ℕ) (c : ℚ) : Prop :=
  IsPowConfigurationValue q k c ∧ ∀ v, IsPowConfigurationValue q k v → v ≤ c

def IsPowExtremal (q k : ℕ) (c : ℚ) (G : Type u) [Group G] : Prop :=
  (∃ p : ℕ, p.Prime ∧ q ∣ p - 1 ∧ c = powConfigValue q k p ∧ IsPowExtremalAt q k p G) ∨
    (∃ ℓ p : ℕ, ℓ.Prime ∧ q < ℓ ∧ p.Prime ∧ ℓ ∣ p - 1 ∧
      c = sgConfigValue ℓ p ∧ IsPrimePrimeExtremalAt ℓ p G)
```

`IsPowExtremalAt q k p G` says G ≃* (C_p ⋊ C_{qᵏ}) × C_m with m > 0 coprime to pq and action of exact order q. The structure `CyclicPrimePowerConfig p q` stores only the automorphism and its order, so it can be reused with a new group definition. Prove the link lemmas `powConfigValue q 2 p = qConfigValue q p` and `powConfigValue ℓ 1 p = sgConfigValue ℓ p`.

Prove P1 and the uniqueness of C_p ⋊ C_{qᵏ} first; they carry the most risk.

**Checkpoint B.** Report the exact statements of the definitions, P1–P4, the ψ′ formula and the two structure theorems, with `#print axioms` for the theorems. Stop.

## Workstream 2. The endpoint and its consequences

| New file | Content |
| --- | --- |
| `GeneralQ/PowAssembly.lean` | qᵏ versions of `largest_prime_factor_prime_and_gt_minFac` and `step4_setup_param`; the P5 induction |
| `GeneralQ/PowFrontier.lean` | `generalQ_sharp_pow` |
| `GeneralQ/PowConsistency.lean` | `IsPowConfigMax q 2 c ↔ IsConfigMax q c`, by arithmetic; hence the bound of `generalQ_sharp` from `generalQ_sharp_pow` |
| `GeneralQ/PowNilpotency.lean` | P6: `IsPowConfigMax 3 1 (85 / 301)`; `IsPowExtremalAt q 1 p G ↔ IsPrimePrimeExtremalAt q p G`; `oddNilpotencyCriterion_of_pow : HlmCorollary2Statement` |

Notes:

- For the Step 4b computation, start from `step4b_eq_generalQ_param` in `GeneralQ/Equality.lean`. Its hypothesis ψ′(G) = c becomes c ≤ ψ′(G), and the squeeze in P5 supplies the equality. With P1 both branches have the same shape, so prove it once for (ℓ, b).
- `PowNilpotency.lean` must not import any `General/HLM*` module, directly or indirectly. Report the check. `HlmCorollary2Statement` itself is in `General/Statements.lean`; if that import breaks the rule, restate the proposition locally and say so.
- `hlmCorollary2Statement_proved` stays as it is. The new theorem is a second proof, not a replacement.
- No declaration may take a numerical hypothesis on c beyond `IsPowConfigMax`, except lemmas whose stated input is 1/q² < c.

### Freeze steps

Follow the pattern of `gt-brief-14`:

1. Import the new modules in `PsiQ2.lean` and add the endpoints to `AxiomAudit.lean`.
2. Add `Audit/ObligationAuditGt15.lean` with `#obligation_audit_gt15`, extending the gt-14 list, and point `scripts/obligation_audit.lean` at it. Headlines: `generalQ_sharp_pow`, `exists_powConfigMax`, `oddNilpotencyCriterion_of_pow`.
3. Regenerate `OBLIGATIONS_baseline.txt` deliberately, and say why in the commit message. No new entry may show a named hypothesis.
4. Add the new modules to `ARCHITECTURE.md`.
5. Add `FINGERPRINT_gtbrief15.txt`, generated with `fingerprint.sh`, and its `--extended` line in `check.sh` after the `gtbrief14` line.
6. Run the full `check.sh`.

**Checkpoint C.** Report, verbatim where possible:

- the statements of the three headline theorems and their `#print axioms` output;
- the new obligation-baseline entries;
- the import check for `PowNilpotency.lean`;
- the `check.sh` exit code and log tail;
- `git diff --stat 17fe928 HEAD`, and every deviation from this brief.

Stop.

## Out of scope

- **Which family wins, and ties, for k ≠ 2.** Theorem 10 of the current draft uses divisibility by 3 in the denominators. For other k, R(q, k) can itself have a denominator divisible by 3, for example k = 1 with q ≡ 2 (mod 3). Do not state or suggest that uniqueness carries over.
- The paper, the sieve track, and any refactoring of the V2–V5 files.
- The prime q = 2.

## Rules

- **No** `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `debug.skipKernelTC`, even temporarily in a commit.
- Do not push, tag, merge to `master`, rewrite history or delete branches without the owner's explicit go-ahead.
- Do not edit frozen documents, frozen statements or anything in `paper/`.
- No `set_option` overrides. A certificate that resists is a stop-and-report.
- The only existing files you may change are `PsiQ2.lean`, `AxiomAudit.lean`, `scripts/obligation_audit.lean`, `OBLIGATIONS_baseline.txt`, `check.sh` and `ARCHITECTURE.md`. Keep the changes additive, apart from the regenerated baseline and the import and command in `scripts/obligation_audit.lean`.
- Do not weaken a statement to make a proof close. If a step fails, report the exact Lean goal and the mathematical reason.
- Do not call anything new, novel or a discovery. Until Checkpoint C passes, describe the result as ordinary mathematics that is not machine-checked.
- One commit per lemma group, with messages in the repository's style. Build only the changed modules while working; run the full `check.sh` at Step 0 and at the end.

**Stop and report** if the baseline build fails, any of P1–P6 is wrong as stated, a frozen fingerprint changes, or a step needs a published result that is not in the repository or mathlib.

## Done means

- `generalQ_sharp_pow` and `exists_powConfigMax` are proved for all odd primes q and all k ≥ 1, using only `propext`, `Classical.choice` and `Quot.sound`.
- `HlmCorollary2Statement` has a proof that imports no `HLM*` module.
- `check.sh` passes in full, with every frozen fingerprint unchanged.

## For the reviewer, not the agent

After the brief passes review:

1. State Theorem 1 for qᵏ ∣ n, with q² as the case k = 2, and replace z₀ by R(q, k) in Lemmas 8 and 9 and in Section 5.
2. Prove Corollary 3 from the case k = 1, and say that Theorem A of [5] at q = 3 is recovered for non-nilpotent groups.
3. Keep Section 6 at k = 2 unless its arguments are redone for other k.
4. Extend the small-group check to the exact exponent of q, and record the script.
5. Update the abstract, the declaration table and the tag, which becomes `gt-brief-15`.
