# GT Track: Brief 14

Theorem 8 for every odd prime q: the cube obstruction, a sharper Step 1, and the removal of the arithmetic input

This is a **proof brief**. It adds Lean files, and then updates the paper. It has four checkpoints; stop at each one and report before continuing.

Read `AGENTS.md` first, especially *No proof artifacts, ever*, *Frozen means frozen*, *Honesty framing* and *Git discipline*.

## Kickoff prompt

Paste this into Claude Code, started in the repository root:

> Read `AGENTS.md`, then `specs/gt-brief-14.md` in full. Run Step 0 and Workstream 0, then stop and report Checkpoint A. Do not write any Lean before I reply. Do not push, tag, or touch `master`.

## Aim

Let q be an odd prime and G a non-nilpotent group of odd order n, with smallest prime divisor q and q² ∣ n. The target is ψ′(G) ≤ c(q), with the existing equality classification, and **no hypothesis on c(q)**:

```lean
theorem generalQ_sharp (q : ℕ) (hq : q.Prime) (h3 : 3 ≤ q)
    (c : ℚ) (hc : IsConfigMax q c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ 2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsGeneralQExtremal q c G)
```

This is `generalQ_sharp_of_tau` with `htau` deleted and `5 ≤ q` weakened to `3 ≤ q`.

**Status of the mathematics.** The argument below was written by Claude in a chat review of the paper. Its polynomial identities were checked by computer algebra. It has not been refereed and none of it is in Lean. Treat it as a claim to be tested, not as an established result.

## Step 0. Foundation

1. **Find the right starting point.** On 2026-12-28 the public `master` was at `d9a2b68`. Albert's local clone has at least three later, unpushed commits: `1c557a9` (section 15), `dab8321` (section 15.7) and `322d860` (Lemma 6″ in the paper).
   - Working in that clone: branch from its `HEAD`.
   - Working in a fresh clone of `https://github.com/Alby2007/mapematics-gt`: those commits are missing. **Stop and ask** whether to wait for them. Do not recreate them.
2. Require a clean `git status`. If it is not clean, stop and report; do not stash or discard anything.
3. Create the branch `gt-brief-14-work`. All work goes there.
4. `cd lean && lake exe cache get && lake build && bash PsiQ2/check.sh`. Never build mathlib from source. On Windows use Git Bash. Report the result. If the baseline fails, stop.
5. Commit this file unchanged as `specs/gt-brief-14.md`.

## The mathematics

**Notation.** r is the largest prime divisor of n, and r ≥ q + 2. P is a Sylow r-subgroup of order rᵃ, and n_r is the number of Sylow r-subgroups. In the non-normal case P is cyclic and N_G(P) = C_G(P). Then G = M ⋊ P with M the normal r-complement, s = |M|, and t(y) = [M : C_M(y)] for an r-element y. Put

- z₀ = ψ(q)/ψ(q²) = (q² − q + 1)/(q⁴ − q³ + q² − q + 1)
- τ_c(q) = (1 + (q + 1)/(2q³))/(q² + 3q + 3) + (q + 1)/q⁴

The name τ₁ is already used in `docs/gt_lemma6_sharpness.md` for a different quantity. Use `tauCube` in Lean.

### M1. Compatible invariant Sylow subgroup

Let Z be a finite r-group acting on M, with r ∤ |M|, and let ℓ be a prime. Then M has a Z-invariant Sylow ℓ-subgroup S with C_S(Z) Sylow in C_M(Z).

*Proof.* Let T be Sylow in C_M(Z). Let S be maximal among the Z-invariant ℓ-subgroups containing T. Suppose S is not Sylow in M, and put N = N_M(S), which is Z-invariant. The number of Sylow ℓ-subgroups of N divides |M|, so it is prime to r, and Z fixes one of them, Q. Since S is normal in N, S ≤ Q. Since S is not Sylow in M, it is not Sylow in N, so S < Q. This contradicts maximality. So S is Sylow, and C_S(Z) is an ℓ-subgroup of C_M(Z) containing T, hence equal to T. ∎

No solvability is used. The fixed-point step should follow from mathlib's fixed-point lemma for p-groups acting on a set of cardinality prime to p (look for `IsPGroup.nonempty_fixed_point_of_prime_not_dvd_card`; confirm the name).

### M2. Cubes

Let y be a noncentral r-element, and let ℓʲ with j ≥ 1 be the exact power of ℓ in t(y). Then **ℓʲ ≡ 1 (mod r)**, and so j ≥ 3.

*Proof.* By M1 with Z = ⟨y⟩, ℓʲ = |S : C_S(y)|. Counting fixed points of ⟨y⟩ on S gives |S| ≡ |C_S(y)| (mod r). Cancel |C_S(y)|. Now ℓ < r. If j = 1, then r ∣ ℓ − 1, impossible. If j = 2, then r divides ℓ − 1 or ℓ + 1; the second is even and r is odd, so r ≤ (ℓ + 1)/2 < ℓ, impossible. ∎

The exact divisibility statement is what matters. "t ≥ ℓ^ord" is not strong enough for M3.

### M3. Weighted drop

Let t > 1 divide s, with every prime of t dividing it at least three times and every prime of s at least q. Then t·ψ(s/t)/ψ(s) ≤ (q + 1)/q⁴.

*Proof.* The left side is a product over primes ℓ ∣ t. Each factor is at most (ℓ + 1)/ℓʲ⁺¹ ≤ (q + 1)/q⁴ < 1. ∎

### M4. The non-normal case

If also 1 < n_r < qr, then ψ′(G) ≤ τ_c(q).

*Proof.* Repeat the proof of `psiRatio_le_tau`, with (q + 1)²/q⁴ replaced by (q + 1)/q⁴ throughout. M2 applies to t(y) for each noncentral y, and to n_r = t(y) for a generator y of P. ∎

### M5. The numerical comparison

c(q) > z₀ > τ_c(q) for every odd prime q.

*Proof.* Some prime p ≡ 1 (mod q) exists, and C_p ⋊ C_{q²} has value z₀ + u(1 − z₀) > z₀. Next, z₀ − τ_c(q) has numerator 4q⁷ − 7q⁶ − 4q⁵ + 4q⁴ − 2q² − 7q − 6 over the positive denominator 2q⁴(q² + 3q + 3)(q⁴ − q³ + q² − q + 1). At q = v + 3 the numerator is 4v⁷ + 77v⁶ + 626v⁵ + 2779v⁴ + 7248v³ + 11041v² + 8999v + 2952. ∎

### M6. Step 1 without (T1)

If ψ′(G) ≥ c > z₀, then some x ∈ G has [G : ⟨x⟩] < qr.

*Proof.* Averaging gives [G : ⟨x⟩] ≤ n²/(cψ(n)) < (1/z₀)·∏(ℓ + 1)/ℓ over primes ℓ ∣ n, using ψ(ℓᵇ) ≥ ℓ²ᵇ·ℓ/(ℓ + 1). Also 1/z₀ < q².

- *r = q + 2.* Only q and q + 2 can divide n, so the index is below q(q + 1)(q + 3)/(q + 2) < q(q + 2).
- *r ≥ q + 4.* Extend the product to all odd k in [q, r]. Since (k/(k + 1))² > (k − 1)/(k + 1), telescoping gives ∏ (k/(k + 1))² > (q − 1)/(r + 1). So index² < q⁴(r + 1)/(q − 1), which is at most q²r² because r²(q − 1) − q²(r + 1) = (q − 1)w² + (q² + 6q − 8)w + (2q² + 8q − 16) > 0 with r = q + 4 + w. ∎

**This step is essential.** The existing Step 1 needs c > (q + 3)/(q²(q + 2)), which is larger than z₀. Without M6 a condition on c(q) survives, however good the bound in M4.

### M7. Assembly

Run the v4 induction with M6 in place of `step1Weak_of_tau`, and M4 with M5 in place of `psiRatio_le_tau` with `htau`. The normal cases, `case3`, `step4b` and the equality analysis are unchanged.

## Workstream 0. Try to break it (no Lean)

1. Write `scripts/gt_cube_obstruction_check.py`, in exact arithmetic:
   - the identities in M5 and M6;
   - for primes q ≤ ℓ < r in a stated range, no ℓ¹ or ℓ² is ≡ 1 (mod r);
   - M3 over a grid of (ℓ, b, j);
   - the bound of M6 over a grid of (q, r), including every pair with r = q + 2;
   - ψ′ computed exactly for C₃³ ⋊ C₁₃ and C₅³ ⋊ C₃₁, compared with τ_c.
2. Read M1–M7 as a hostile referee. Look for hidden uses of solvability, of q ≥ 5, or of a > 1.
3. Compare M1–M2 with section 15 of `docs/gt_lemma6_sharpness.md`, if you have it. Say whether section 15 proves the exact divisibility statement or only the size bound.

**Checkpoint A.** Report every defect found, or say plainly that none was found and what was not checked. Stop.

## Workstream 1. The cube obstruction in Lean

All files are additive. Do not edit any frozen declaration.

| New file under `lean/PsiQ2/` | Content | Start from |
| --- | --- | --- |
| `General/CompatibleSylow.lean` | M1 | mathlib Sylow and p-group action API |
| `General/CubeObstruction.lean` | M2 | `centralizerIn_zpowers_index_modEq_one`, `centralizerIn_zpowers_ne_top_of_not_mem_center` in `General/NonNormalSylow.lean` |
| `General/CubeDrop.lean` | M3 | `weighted_psiC_ratio_eq_prod_primeFactors`, `psiC_prime_pow_weighted_drop_le`, `finset_prod_le_const_of_nonempty` (same file) |

Prove M1 and M2 first. Everything else depends on them.

**Checkpoint B.** Report the exact statements proved and `#print axioms` for M1–M3. Stop.

## Workstream 2. The endpoint in Lean

| New file | Content | Start from |
| --- | --- | --- |
| `General/NonNormalSylowCube.lean` | `tauCube`, M4 | `General/NonNormalSylowGeneral.lean`, from `psi_centralizerIn_zpowers_le_base_sq_scaled_of_noncentral` to `psiRatio_le_tau` |
| `General/SylowIndexSharp.lean` | M6 | `psiC_prime_pow_lower_ratio`, `psiC_lower`, `small_index_param_scaled`; reuse `step1_index_lt_q_mul_r` as it stands |
| `Parametric/HypothesesV5.lean`, `BoundsV5.lean`, `ClassificationV5.lean` | v5 framework: field `z0 < c` replaces `tau q < c`; `3 ≤ q` replaces `5 ≤ q` | the V4 files |
| `GeneralQ/MaximalHypothesesV5.lean`, `EqualityV5.lean`, `FrontierV5.lean` | M5, equality, `generalQ_sharp` | the V4 files |

Notes:

- `configMax_step4b`, `configMax_case3` and `exists_configMax` do not need 5 ≤ q. `add_two_le_of_odd_primes_lt` is used with `5 ≤ q`; add a version for `3 ≤ q`.
- In M6 work with squares in ℚ. No square roots are needed.
- Where a V4 lemma has (q + 1)²/q⁴ hard-coded, prefer one generic version with a parameter E over a second hard-coded copy.
- Then prove that `main_sharp` agrees with `generalQ_sharp` at q = 3, as a consistency check.

Register the endpoint in `AxiomAudit.lean`, a new `Audit/ObligationAuditGt14.lean`, `ARCHITECTURE.md` and `OBLIGATIONS_baseline.txt`, following what `gt-brief-12` did. Run the full `check.sh`.

**Checkpoint C.** Report the statement of `generalQ_sharp`, its axioms, the obligation-audit line, and the `check.sh` result. Stop.

## Workstream 3. The paper

Start only after Checkpoint C is approved. Edit `paper/Sharp bound sums of element orders odd order.md`; the docx is generated, never hand-edited.

1. State Theorem 8 for every odd prime q, without c(q) > τ(q). Replace Lemmas 6, 6′ and 6″ with M1–M4, and add M6.
2. Make Theorem 9, Propositions 9′ and 10′ and Corollary 10 a short remark on the earlier route, or remove them. Rewrite §5.6, the status table and Question 12. Theorem 11 stays: which family attains c(q) is still arithmetic.
3. Fix these errors wherever the text survives:
   - The abstract says the least prime ≡ 1 (mod q) is at most (q − 1)² for every q ≤ 10⁸. It fails at q = 3, where 7 > 4.
   - "τ(q)q² decreases to 2" is false. It falls below 2 at q = 13, then rises back towards 2.
   - [N_G(P) : ⟨x⟩] < q is asserted before the normal case is excluded. It needs n_r > 1. The Lean proof already splits correctly.
4. Replace the undefined code names `qConfigValue` and `sgConfigValue` with notation, and fix the literal `&gt;`.
5. Shorten the abstract to about 200 words, and move the detail of §6 to an appendix.
6. Update §8 to say how the final argument was found and checked.

**Checkpoint D.** Show the `.md` diff before regenerating the docx.

## Workstream 4. The working document (optional)

Add a dated section to `docs/gt_lemma6_sharpness.md`:

- r > q² holds when n_r < qr, not unconditionally: C₇³ ⋊ C₁₉ is non-normal with 19 < 49.
- With r > q², the non-normal bound improves to (q + 1)/q⁴ + 1/(q⁴ + 3q² + 3). This is O(q⁻³). Do not write Θ(q⁻³): the examples need q² + q + 1 prime, and it is not known that this happens infinitely often.
- The a > 1 regime is empty when n_r < qr. Suppose y acts on M with order rᶠ, f ≥ 2. For some ℓ it acts with that order on an invariant Sylow ℓ-subgroup S, and on V = S/Φ(S). Let y₀ be the power of y acting with order r, and W = [V, y₀]. The induced cyclic group acts freely on W∖{0}, so |W| ≡ 1 (mod r²), and n_r ≥ |W| > r² > qr. Contradiction.

None of this is needed for the endpoint.

## Rules

- **No** `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `debug.skipKernelTC`, even temporarily in a commit.
- Do not push, tag, merge to `master`, rewrite history or delete branches without Albert's explicit go-ahead. This overrides the push convention of earlier briefs.
- Do not edit the sieve track, frozen documents or frozen statements.
- Do not weaken a statement to make a proof close. If a step fails, report the exact Lean goal and the mathematical reason.
- Do not call anything new, novel or a discovery. Until Checkpoint C passes, describe the result as ordinary mathematics that is not machine-checked.
- One commit per lemma group, with messages in the repository's style.

**Stop and report** if the baseline build fails, any of M1–M7 is wrong as stated, a frozen fingerprint changes, or a step needs a published result that is not in mathlib.

## Done means

- `generalQ_sharp` is proved with the signature above, using only `propext`, `Classical.choice` and `Quot.sound`.
- The obligation audit lists no named hypothesis for it.
- `check.sh` passes in full, with every frozen fingerprint unchanged.
- The paper matches what is machine-checked, and says which computations are not.

## Addendum, 2026-12-28: review addendum

Appended verbatim from the review addendum, with its headings demoted one
level. Where it differs from the brief above, the addendum wins.

### GT Track: Brief 14, review addendum

2026-12-28. Append this to `specs/gt-brief-14.md` as a dated section, in its own commit. Where it differs from the brief, this addendum wins.

**Verdict.** The statement of `generalQ_sharp` is approved. Final approval waits until the reviewer has read the diff. The committed spec appears to be an earlier copy of the brief, so the changes that matter are repeated here.

#### 1. The paper is out of scope

Do not start the paper update, and do not edit anything in `paper/`. Under `AGENTS.md` the reviewer does this after the brief passes.

#### 2. State the result without the maximum as a hypothesis

`generalQ_sharp` takes `c` with `IsConfigMax q c`. That is correct, and `exists_configMax` shows such a `c` exists. `GeneralQ/Main.lean` already defines `GeneralQConjecture q`, which packages both parts for the bound. Prove it, in a new file `GeneralQ/ConjectureV5.lean`:

```lean
theorem generalQConjecture_holds (q : ℕ) (hq : q.Prime) (h3 : 3 ≤ q) :
    GeneralQConjecture.{u} q
```

- It should be a short assembly of `exists_configMax` and `generalQ_sharp`. If `IsConfigMax` and `IsGeneralQConfigurationMaximum` differ in content, stop and report.
- Do not edit `Main.lean`. Its docstring calls the statement a conjecture that is not proved. That file is unchanged history; say in the new file's docstring that the statement is now proved there.
- Add it to `AxiomAudit.lean`, the gt-14 obligation audit and the baseline.

#### 3. Freeze steps

1. Add `FINGERPRINT_gtbrief14.txt`, generated with `fingerprint.sh`, after section 2 is done.
2. Add its `--extended` line to `check.sh`, after the `gtbrief12` line.
3. Check that `ARCHITECTURE.md` lists every new module.
4. Run the full `check.sh`.

The duplicated V5 code is accepted. It is the right cost for leaving frozen declarations alone.

#### 4. Correction to the brief: the a > 1 regime

The brief said this regime is empty when n_r < qr. **That is false**, and the agent's counterexample is right: in C₅³ ⋊ C₉₆₁, with the subgroup of order 31 acting trivially, a = 2 and n_r = 125 < 155 = qr.

The argument given proves this instead:

> Suppose P is cyclic and not normal, N_G(P) = C_G(P), and n_r < qr. Then every r-element acts on M with order 1 or r. Hence |Z(G) ∩ P| = rᵃ⁻¹, and there are no noncentral r-elements of order at most rᵃ⁻¹.

The value a > 1 can occur; what cannot occur is an action of order r² or more. Use this wording if you add the section to `docs/gt_lemma6_sharpness.md`. That section is optional, and nothing in `generalQ_sharp` depends on it.

#### 5. Final report, then stop

Report:

- the statement and axioms of `generalQConjecture_holds`;
- its obligation-audit line;
- the `check.sh` exit code and log tail;
- the starting commit, and `git diff --stat <starting commit> HEAD`;
- the full signature of the M6 theorem and of the structure in `HypothesesV5.lean`;
- the Checkpoint A report, in full.

Do not tag. Do not push unless Albert says so; if he does, push only the branch `gt-brief-14-work`, never `master`.
