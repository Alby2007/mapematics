# GT Track: Brief 16

Groups of odd order with ψ′(G) ≥ 1/q²: their structure, and supersolvability

This is a **proof brief**. It adds Lean files and does not touch the paper. It has three checkpoints. Stop at each one, report, and wait for a reply.

Read `AGENTS.md` first, especially *No proof artifacts, ever*, *Frozen means frozen*, *Honesty framing* and *Git discipline*.

## Kickoff prompt

> Read `AGENTS.md`, then `specs/gt-brief-16.md` in full. Run Step 0 and Workstream 0, then stop and report Checkpoint A. Do not write any Lean beyond the throwaway statement check before I reply. Do not push, tag, or touch `master`.

## Aim

Let G have odd order n > 1 with smallest prime divisor q, and suppose ψ′(G) ≥ 1/q². The inequality is not strict.

- **Theorem B (main).** G = N ⋊ H, where |N| and |H| are coprime, every Sylow subgroup of N is cyclic, every prime dividing |N| is larger than every prime dividing |H|, and H has one of three terminal shapes (below).
- **Theorem A.** G is supersolvable.

**Status of the mathematics.** The proof was written by Claude. The project coordinator, also a Claude, read Theorem A through and found no gap. All 2,209 groups of odd order below 2000 whose order is not a prime power were checked in GAP, and both statements held for the 1,445 with ψ′(G) ≥ 1/q². No specialist has read the proof and none of it is in Lean. Treat it as a claim to be tested.

## Target statements

Adjust binders and universe annotations freely, but not content. Put everything in `namespace PsiQ2`.

```lean
/-- A normal series of `G` from `⊥` to `⊤` with cyclic factors. -/
def IsSupersolvable (G : Type u) [Group G] : Prop :=
  ∃ (n : ℕ) (H : ℕ → Subgroup G), H 0 = ⊥ ∧ H n = ⊤ ∧
    ∀ i < n, (H i).Normal ∧ ∃ x : G, H (i + 1) = H i ⊔ Subgroup.zpowers x

/-- The three possible groups `H` in Theorem B. -/
def IsTerminalShape (q : ℕ) (H : Type u) [Group H] : Prop :=
  (IsPGroup q H ∧ ∃ x : H, (Subgroup.zpowers x).index ≤ q ^ 2) ∨
  ∃ r : ℕ, r.Prime ∧ q < r ∧ (Nat.card H).maxPrimeFac = r ∧
    ∃ (P : Sylow r H) (K : Subgroup H),
      (P : Subgroup H).Normal ∧ Subgroup.IsComplement' (P : Subgroup H) K ∧ IsCyclic K ∧
      ((K.Normal ∧ ¬ IsCyclic P ∧ ∃ x : P, (Subgroup.zpowers x).index = r) ∨
        PrimeIndexCase3 r (P : Subgroup H) K)

theorem structure_of_inv_sq_le_psiRatio {q : ℕ} (hq : q.Prime)
    (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hmin : (Fintype.card G).minFac = q)
    (hge : 1 / (q : ℚ) ^ 2 ≤ psiRatio G) :
    ∃ N H : Subgroup G, N.Normal ∧ Subgroup.IsComplement' N H ∧
      (Nat.card N).Coprime (Nat.card H) ∧
      (∀ p : ℕ, p.Prime → ∀ S : Sylow p N, IsCyclic S) ∧
      (∀ p ℓ : ℕ, p.Prime → ℓ.Prime → p ∣ Nat.card N → ℓ ∣ Nat.card H → ℓ < p) ∧
      IsTerminalShape q H

theorem isSupersolvable_of_inv_sq_le_psiRatio {q : ℕ} (hq : q.Prime)
    (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hmin : (Fintype.card G).minFac = q)
    (hge : 1 / (q : ℚ) ^ 2 ≤ psiRatio G) : IsSupersolvable G
```

Since H i is normal, H (i + 1) = H i ⊔ ⟨x⟩ says exactly that H (i + 1)/H i is cyclic. The definition does not mention quotients, which should make transport easier. H n = ⊤ is normal automatically. The case n = 1 (|G| = 1) is excluded because `minFac 1 = 1` is not prime. The hypotheses `hodd` and `hmin` give 3 ≤ q.

## What the proof cites, and where it is

| Input | In Lean? | Name |
| --- | --- | --- |
| (T3), a cyclic subgroup of index r | yes | `thm31Statement_proved`, `General/PrimeIndex.lean` |
| [1, Corollary B], ψ(G) ≤ ψ(P)ψ(F) for P cyclic, normal, Sylow | yes | `psi_le_mul_complement_and_eq_iff_centralizer`, `General/CyclicMaximality.lean` |
| Index below qr gives index r, or P cyclic and normal, or P cyclic with N(P) ≤ C(P) | yes | `step1_index_lt_q_mul_r`, `General/SylowIndexQ.lean` |
| Lemmas 5 to 7, the non-normal case | yes | `psiRatio_le_tauCube`, `General/NonNormalSylowCube.lean` (`tauCube q` is θ(q)) |
| θ(q) < 1/q² | yes | `tauCube_lt_inv_sq`, `GeneralQ/PowConfig.lean` |
| Π ≤ r/q | yes | `prod_succ_div_le_div`, `General/SylowIndexSharp.lean` |
| Lemma 9 with ψ′(G) ≥ c **> 1/q²** | yes, but **too weak here** | `exists_zpowers_index_lt_q_mul_of_inv_sq`, `General/SylowIndexInvSq.lean` |
| n² < Π·ψ(n), strict | **no**; only ≤ | `sq_le_prod_succ_div_mul_psiC`, `General/SylowIndexSharp.lean` |
| Lemma 9 with ψ′(G) ≥ 1/q² | **no** | new, S2 below |
| Cyclic subgroup of index ≤ q² in the q-group case | **no** | new, S3 below |
| Supersolvable groups | **no** | new, S1 below |

A text search of `GroupTheory`, `Algebra`, `RingTheory`, `FieldTheory`, `Order`, `LinearAlgebra`, `RepresentationTheory` and `Tactic` in the pinned mathlib found no occurrence of "supersol". Confirm this in Step 0 over the whole of `Mathlib/`.

## Step 0. Foundation

1. Expect branch `gt-brief-15-work` at `7e32d67`, the same commit as `master`, with a clean tree. The tag `gt-brief-15` is on its ancestor `f5143a9`. If anything differs, stop and report. Do not stash or discard anything.
2. Create `gt-brief-16-work` from `7e32d67`. All work goes there. Never move the tag `gt-brief-15`.
3. Confirm that `git diff --name-only 8f1b419 HEAD` lists no file under `lean/`. If so, the clean rebuild of `8f1b419` stands as the baseline and `check.sh` need not be run again. If not, run it.
4. Copy this file unchanged to `specs/gt-brief-16.md` and commit it.
5. Search all of `Mathlib/` for supersolvable or supersoluble groups under any name, and for polycyclic groups or normal series with cyclic factors. Report what is there. If a definition exists, stop at Checkpoint A with a proposal to use it.

## The mathematics

### S1. Supersolvable groups

1. The property passes along `G ≃* G'`.
2. **Extension.** If N is a normal cyclic subgroup of G and G ⧸ N is supersolvable, then G is. Take ⊥, then the preimages of the series of G ⧸ N. The first of these is N = ⊥ ⊔ ⟨x⟩. If the series of the quotient steps by x̄, its preimage steps by any lift of x̄.
3. A cyclic group is supersolvable.
4. A finite nilpotent group is supersolvable: use strong induction on the order. A nontrivial one has a central element z ≠ 1, and ⟨z⟩ is normal and cyclic. Apply item 2.
5. **Tests of the definition.** Prove that supersolvable implies `IsSolvable`, and that `alternatingGroup (Fin 4)` is not supersolvable. The second test matters, because A₄ is solvable: it shows that the definition is not just solvability. A route: a nontrivial supersolvable group has a nontrivial normal cyclic subgroup, and A₄ has none. If this takes more than a modest effort, say so at Checkpoint B and do not force it.

### S2. Lemma 9 with a non-strict hypothesis

If ψ′(G) ≥ 1/q² and r > q is the largest prime divisor of n, then some x has [G : ⟨x⟩] < qr.

*Proof.* For a prime ℓ and b ≥ 1, ψ(ℓᵇ) = (ℓ^{2b+1} + 1)/(ℓ + 1) > ℓ^{2b}·ℓ/(ℓ + 1). Multiplying over the primes dividing n > 1, n² < Π·ψ(n). Then [G : ⟨x⟩] ≤ n²/ψ(G) ≤ q²n²/ψ(n) < q²Π ≤ q²·(r/q) = qr for x of maximal order. ∎

### S3. The q-group case

If G is a q-group with n > 1 and ψ′(G) ≥ 1/q², some x has [G : ⟨x⟩] ≤ q².

*Proof.* As in S2 with Π = (q + 1)/q, the index is less than q² + q. It is a power of q, and q³ ≥ q² + q. ∎

### S4. One step

Let G satisfy the hypotheses and not be a q-group, with largest prime divisor r. Then r > q, and there is a normal Sylow r-subgroup P such that one of these holds:

- (i) P is cyclic;
- (ii) P is not cyclic, and G has the second terminal shape with this P.

*Proof.* Take x from S2 and apply `step1_index_lt_q_mul_r`.

- *Index r.* `thm31Statement_proved` gives P normal with a cyclic complement K. If P is cyclic we are in (i). Suppose not. If G is nilpotent, K is normal: each Sylow subgroup of K is a Sylow subgroup of G because |P| and |K| are coprime, so it is normal in G, and together they generate K. Also ⟨x⟩ ∩ P has index r in P, by comparing orders. The remaining case is `PrimeIndexCase3`.
- *P normal and cyclic.* This is (i).
- *P cyclic and not normal.* `psiRatio_le_tauCube` and `tauCube_lt_inv_sq` give ψ′(G) < 1/q², a contradiction. ∎

In (ii), `PrimeIndexCase3` already implies that P is not cyclic. There is no need to prove that unless you use it.

### S5. The descent

In case (i), let F be a complement of P. Then |F| < |G|, |F| is odd, `minFac |F| = q`, and ψ′(F) ≥ ψ′(G) ≥ 1/q².

*Proof.* The first three facts are proved inside `step4_setup_pow` (use k = 1). The last follows from ψ(G) ≤ ψ(P)ψ(F) and ψ(n) = ψ(|P|)ψ(|F|), since ψ(P) = ψ(|P|) for P cyclic. ∎

### S6. Theorem A

Use strong induction on |G|. A q-group is nilpotent, so S1.4 applies. In case (i), G ⧸ P ≅ F is supersolvable by induction, so G is by S1.2. In case (ii):

- if K is normal, G is nilpotent, or directly: P and K are nilpotent and commute;
- for `PrimeIndexCase3`, ⟨b⟩ is normal because a and b commute and y b y⁻¹ = bᵏ, and G/⟨b⟩ is generated by the commuting images of a and y, whose orders are coprime, so it is cyclic. Use S1.2 and S1.3.

### S7. Theorem B

Use strong induction on |G|. A q-group has N = ⊥ and H = ⊤, by S3. In case (ii) also take N = ⊥ and H = ⊤. In case (i), induction gives F = N₁ ⋊ H₁. Put N = P·N₁ and H = H₁, as subgroups of G. Then:

- N is normal, because it is the preimage of N₁ under G → G/P ≅ F;
- N ∩ H = 1 and NH = G, with coprime orders;
- a Sylow r-subgroup of N has order |P|, so it is P; for p ≠ r a Sylow p-subgroup of N is isomorphic to one of N₁;
- r is larger than every prime dividing |F|, which gives the comparison of primes.

`IsTerminalShape` must be shown to pass along a group isomorphism, because H is a subgroup of F first and of G second.

## Workstream 0. Try to break it (no Lean proofs)

1. Read S1 to S7 as a hostile referee. Look especially for circular use of Theorem 1, for any place that needs ψ′(G) > 1/q², and for terminal shapes that the statement misses.
2. Read the Lean statements in the table above, and confirm that none of them needs a hypothesis we do not have, such as non-nilpotence or q² ∣ n.
3. Check that the target statements typecheck, in a throwaway file outside the repository. Do not commit it.
4. Write `scripts/gt_supersolvable_check.py` in exact arithmetic. Over stated ranges, check n² < Π·ψ(n), S3's numerical step and θ(q) < 1/q².
5. If GAP is installed on this machine, add the two GAP scripts supplied with this brief (`check_bound.g`, `check_structure.g`) under `scripts/` with a `gt_supersolvable_` prefix, and rerun them. If GAP is not installed, say so and do not add them.

**Checkpoint A.** Report every defect found, or say plainly that none was found and what was not checked. Include the mathlib search and the exact statements you propose to prove. Stop.

## Workstream 1. Supersolvable groups, and the inputs

File names may change if imports require it. Say so if they do.

| New file under `lean/PsiQ2/` | Content |
| --- | --- |
| `General/Supersolvable.lean` | S1. **Do this first.** Import only mathlib. |
| `General/SylowIndexInvSqLe.lean` | the strict form of `sq_le_prod_succ_div_mul_psiC`, S2, S3 |
| `GeneralQ/InvSqStep.lean` | `IsTerminalShape`, S4, S5 |

**Checkpoint B.** Report the exact statements of the definitions, the extension lemma, the two tests of the definition, S2 to S5, and `#print axioms` for each theorem. Stop.

## Workstream 2. The two theorems

| New file | Content |
| --- | --- |
| `GeneralQ/SupersolvableInvSq.lean` | S6, `isSupersolvable_of_inv_sq_le_psiRatio` |
| `GeneralQ/StructureInvSq.lean` | transport of `IsTerminalShape`, S7, `structure_of_inv_sq_le_psiRatio` |

Prove Theorem A first, directly from S4 and S5. It does not need Theorem B, and it is much shorter. If Theorem B stalls, Theorem A is still complete. Report the stall rather than weakening Theorem B.

### Freeze steps

Follow the pattern of `gt-brief-15`:

1. Import the new modules in `PsiQ2.lean` and add the endpoints to `AxiomAudit.lean`.
2. Add `Audit/ObligationAuditGt16.lean` with `#obligation_audit_gt16`, extending the gt-15 list by the two theorems, and point `scripts/obligation_audit.lean` at it.
3. Regenerate `OBLIGATIONS_baseline.txt` deliberately, and say why in the commit message. No new entry may show a named hypothesis.
4. Add the new modules to `ARCHITECTURE.md`.
5. Add `FINGERPRINT_gtbrief16.txt`, generated with `fingerprint.sh`, and its `--extended` line in `check.sh` after the `gtbrief15` line.
6. Run the full `check.sh` once, at the end.

**Checkpoint C.** Report, verbatim where possible:

- the two theorems and the two definitions, with `#print axioms` output for the theorems;
- the new obligation-baseline entries;
- the `check.sh` exit code and log tail;
- `git diff --stat 7e32d67 HEAD`, and every deviation from this brief.

Stop.

## Out of scope

- The exact threshold for supersolvability, the equality case at 271/3647, and q = 2.
- Any claim that 1/q² is best possible.
- The paper, the README, the sieve track, and any refactoring of existing files.

## Rules

- **No** `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `unsafe` or `debug.skipKernelTC`, even temporarily in a commit.
- **Do not push, tag, merge, rewrite history or delete branches without the owner's explicit go-ahead.**
- Do not edit frozen documents, frozen statements or anything in `paper/`.
- No `set_option` overrides. A step that resists is a stop-and-report.
- The only existing files you may change are `PsiQ2.lean`, `AxiomAudit.lean`, `scripts/obligation_audit.lean`, `OBLIGATIONS_baseline.txt`, `check.sh` and `ARCHITECTURE.md`. Keep the changes additive, apart from the regenerated baseline and the import and command in `scripts/obligation_audit.lean`.
- Do not weaken a statement to make a proof close. If a step fails, report the exact Lean goal and the mathematical reason.
- Do not call anything new, novel or a discovery. Until Checkpoint C passes, describe the result as mathematics that is not machine-checked.
- Make one commit per lemma group, in the repository's style. Build only the changed modules while working. Do not rerun a check that has passed if no file has changed since.

**Stop and report** if any of S1 to S7 is wrong as stated, a frozen fingerprint changes, or a step needs a published result that is in neither the repository nor mathlib.

## Done means

- Both theorems are proved for every odd prime q, using only `propext`, `Classical.choice` and `Quot.sound`.
- `check.sh` passes in full, with every frozen fingerprint unchanged.
- Nothing has been pushed or tagged.
