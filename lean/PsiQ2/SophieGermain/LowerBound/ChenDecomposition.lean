import PsiQ2.SophieGermain.LowerBound.ConditionalChen

/-!
# The decomposition algebra of the Chen weighted sum (Brief 48, WS4 item 1)

The weighted sum `chenWeightedSum` connected to explicitly named sieve-type
quantities by machine-checked identities — the exact finite algebra underlying
the literature's `S = S1 − ½S2 − ½T1 − T2` decomposition ([MS2017] Appendix A,
read in `docs/sg_chen_bridge.md` §1.1). Everything here is **unconditional
finite combinatorics**: no analytic input enters, and none of the correction
quantities is bounded or estimated here — the algebra is the deliverable, the
estimates belong to the missing L3 span.

## The named quantities and their literature anchors

- `chenMainSiftedCount` — the main sifted sum **S1**: the count of values
  `2p+1` coprime to `P(z)`. In the literature this is what the linear sieve
  lower bound `X·V(z)·(f(s) − o(1))` estimates — the L2 hypothesis
  `mainSiftedLowerBound_hypothesis` of the re-anchored chain names exactly
  that estimate.
- `chenSmallPrimeCorrection` — **S2 in switched form**: the count over primes
  `q ∈ [z, y)` of the sifted values divisible by `q`. The machine-checked
  fiberwise identity `sum_smallCount_eq_smallPrimeCorrection` proves this is
  exactly the per-element correction sum of the weight — the *switching* at
  the level of counting algebra: the same pairs `(m, q)` counted by `q`
  instead of by `m`.
- `chenTriplesSmallCorrection`, `chenTriplesLargeCorrection` — **T1, T2 in
  switched form**: factorization triples whose product is a sifted value,
  counted as triples rather than per-element. The fiberwise identities
  `sum_triplesSmall_eq_...`/`sum_triplesLarge_eq_...` are the corresponding
  switches.
- `chenExceptions` — the squarefull exceptions (already named in
  `ConditionalChen.lean`); their count is the subject of the unconditional
  exception bound machine-checked in this same workstream.

The assembly `two_mul_chenWeightedSum_eq` is the integerised exact identity

```
2·(weighted sum) = 2·S1 − S2 − T1 − 2·T2
```

which is the literature's `S = S1 − ½S2 − ½T1 − T2` with both sides doubled —
no approximation, no analytic content, valid for every `x, z, y`.
-/

namespace PsiQ2

open Finset

/-- The sifted support of the Chen argument at level `z`: values `2p+1`
(`p` prime, `p ≤ x`) coprime to the sieve product. Named because every
quantity of the decomposition is a sum or count over this finset. -/
def chenSiftedSupport (x z : ℕ) : Finset ℕ :=
  (sgChenValues x).filter fun m => m.Coprime (sieveProduct z)

/-- **S1 — the main sifted sum**: the cardinality of the sifted support. In
the literature this is the quantity the linear sieve lower bound estimates;
here it is simply the exact finite count. -/
def chenMainSiftedCount (x z : ℕ) : ℕ :=
  (chenSiftedSupport x z).card

/-- **S2 in switched form**: for each prime `q ∈ [z, y)`, the sifted values
divisible by `q`, summed over `q`. The fiberwise theorem
`sum_smallCount_eq_smallPrimeCorrection` identifies this with the per-element
correction sum of Chen's weight — the two count the same pairs `(m, q)`. -/
def chenSmallPrimeCorrection (x z y : ℕ) : ℕ :=
  ∑ q ∈ (Finset.Ico z y).filter Nat.Prime,
    ((chenSiftedSupport x z).filter fun m => q ∣ m).card

/-- **T1 in switched form**: the small-type factorization triples
(`chenTriplesSmall` constraints) whose product is a sifted value, counted as
triples — the union over the support of the per-element triple sets, disjoint
because a triple's product is fixed. The membership characterization
`mem_chenTriplesSmallCorrection` is the triple-enumeration reading. -/
def chenTriplesSmallCorrection (x z y : ℕ) : ℕ :=
  ((chenSiftedSupport x z).biUnion fun m => chenTriplesSmall z y (2 * x + 1) m).card

/-- **T2 in switched form**: as `chenTriplesSmallCorrection` with the
large-type constraints (`chenTriplesLarge`). -/
def chenTriplesLargeCorrection (x z y : ℕ) : ℕ :=
  ((chenSiftedSupport x z).biUnion fun m => chenTriplesLarge z y (2 * x + 1) m).card

/-- Every sifted value is positive — the coprimality side condition never
matters for the zero value because `2p+1 ≥ 3` anyway. -/
theorem chenSiftedSupport_pos {x z : ℕ} {m : ℕ}
    (hm : m ∈ chenSiftedSupport x z) : 0 < m := by
  unfold chenSiftedSupport at hm
  rw [Finset.mem_filter] at hm
  have hval := hm.1
  unfold sgChenValues at hval
  rw [Finset.mem_image] at hval
  obtain ⟨p, hp, hpeq⟩ := hval
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  omega

/-- Every sifted value is at most `2x+1`. -/
theorem chenSiftedSupport_le {x z : ℕ} {m : ℕ}
    (hm : m ∈ chenSiftedSupport x z) : m ≤ 2 * x + 1 := by
  unfold chenSiftedSupport at hm
  rw [Finset.mem_filter] at hm
  have hval := hm.1
  unfold sgChenValues at hval
  rw [Finset.mem_image] at hval
  obtain ⟨p, hp, hpeq⟩ := hval
  rw [Finset.mem_filter, Finset.mem_Icc] at hp
  omega

/-- **The weight-sum expansion** (D1): the sum of the integerised Chen weight
over the sifted support splits into twice the main count minus the per-element
correction sums. Pure linear algebra of finite sums — the content is that the
correction terms of the weight *are* sums over the support of per-element
counts, no estimation involved. -/
theorem sum_chenWeight2_eq (x z y : ℕ) :
    ∑ m ∈ chenSiftedSupport x z, chenWeight2 z y (2 * x + 1) m =
      2 * (chenMainSiftedCount x z : ℤ) -
        (∑ m ∈ chenSiftedSupport x z, (chenSmallCount z y m : ℤ)) -
        (∑ m ∈ chenSiftedSupport x z, ((chenTriplesSmall z y (2 * x + 1) m).card : ℤ)) -
        2 * (∑ m ∈ chenSiftedSupport x z, ((chenTriplesLarge z y (2 * x + 1) m).card : ℤ)) := by
  unfold chenWeight2 chenMainSiftedCount
  simp only [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, nsmul_eq_mul]
  ring

/-- **The small-correction switch** (D2): the per-element correction sum of
the weight equals the prime-indexed correction count. This is the exact
counting-algebra content of the literature's treatment of `S2`: the pairs
`(m, q)` with `q` a prime factor of `m` in `[z, y)` are the same whether
summed over the sifted values `m` or over the primes `q` — the latter being
the form in which the correction is actually sieved. Unconditional finite
combinatorics. -/
theorem sum_smallCount_eq_smallPrimeCorrection (x z y : ℕ) :
    ∑ m ∈ chenSiftedSupport x z, chenSmallCount z y m =
      chenSmallPrimeCorrection x z y := by
  set U : Finset ℕ := (Finset.Ico z y).filter Nat.Prime with hU
  -- step 1: per-element, the counted prime-factor set is the `U`-divisor set
  have hstep1 : ∀ m ∈ chenSiftedSupport x z,
      chenSmallCount z y m = (U.filter fun p => p ∣ m).card := by
    intro m hm
    have hm0 : m ≠ 0 := (chenSiftedSupport_pos hm).ne'
    unfold chenSmallCount
    congr 1
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, hU, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hpprime, hpdvd, -⟩, hpz, hpy⟩
      exact ⟨⟨⟨hpz, hpy⟩, hpprime⟩, hpdvd⟩
    · rintro ⟨⟨⟨hpz, hpy⟩, hpprime⟩, hpdvd⟩
      exact ⟨⟨hpprime, hpdvd, hm0⟩, hpz, hpy⟩
  -- step 2: expand both sides into the double sum of indicators and swap
  rw [Finset.sum_congr rfl hstep1]
  unfold chenSmallPrimeCorrection
  rw [← hU]
  have hcard1 : ∀ m ∈ chenSiftedSupport x z,
      (U.filter fun p => p ∣ m).card = ∑ p ∈ U, (if p ∣ m then 1 else 0) := by
    intro m _
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_congr rfl hcard1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  symm
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]

/-- The per-element small-triple sets are pairwise disjoint across the
support: a triple's product is fixed, so it can belong to at most one `m`'s
set. The bookkeeping input for the biUnion counting of the switch. -/
theorem chenTriplesSmall_pairwiseDisjoint (x z y : ℕ) :
    ((chenSiftedSupport x z : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun m => chenTriplesSmall z y (2 * x + 1) m) := by
  intro a _ b _ hab
  rw [Function.onFun]
  apply Finset.disjoint_left.mpr
  intro t hta htb
  rw [mem_chenTriplesSmall] at hta htb
  exact hab (hta.2.2.2.1.symm.trans htb.2.2.2.1)

/-- The per-element large-triple sets are pairwise disjoint, identically. -/
theorem chenTriplesLarge_pairwiseDisjoint (x z y : ℕ) :
    ((chenSiftedSupport x z : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun m => chenTriplesLarge z y (2 * x + 1) m) := by
  intro a _ b _ hab
  rw [Function.onFun]
  apply Finset.disjoint_left.mpr
  intro t hta htb
  rw [mem_chenTriplesLarge] at hta htb
  exact hab (hta.2.2.2.1.symm.trans htb.2.2.2.1)

/-- **The small-triple switch** (D3): the per-element triple correction of the
weight equals the triple-enumerated correction count. Together with
`sum_smallCount_eq_smallPrimeCorrection` this is the exact counting-algebra
content of the literature's switching device for the correction sums: the same
objects — factorization triples whose product is a sifted value — counted by
the value or counted as triples. The literature then *sieves* the
triple-enumerated form with the roles of the linear forms reversed; that
analytic step is no part of this identity. Unconditional finite
combinatorics. -/
theorem sum_triplesSmall_eq_correction (x z y : ℕ) :
    ∑ m ∈ chenSiftedSupport x z, (chenTriplesSmall z y (2 * x + 1) m).card =
      chenTriplesSmallCorrection x z y :=
  (Finset.card_biUnion (chenTriplesSmall_pairwiseDisjoint x z y)).symm

/-- **The large-triple switch** (D4), identically. -/
theorem sum_triplesLarge_eq_correction (x z y : ℕ) :
    ∑ m ∈ chenSiftedSupport x z, (chenTriplesLarge z y (2 * x + 1) m).card =
      chenTriplesLargeCorrection x z y :=
  (Finset.card_biUnion (chenTriplesLarge_pairwiseDisjoint x z y)).symm

/-- The membership characterization of the small-triple correction set — the
triple-enumeration reading of the switch: a triple is counted exactly when it
satisfies the small-type constraints and its product is a sifted value. -/
theorem mem_chenTriplesSmallCorrection {x z y : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ (chenSiftedSupport x z).biUnion (fun m => chenTriplesSmall z y (2 * x + 1) m) ↔
      t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
        z ≤ t.1 ∧ t.1 < y ∧ y ≤ t.2.1 ∧ t.1 * t.2.1 ^ 2 ≤ 2 * x + 1 ∧ z ≤ t.2.2 ∧
        t.1 * t.2.1 * t.2.2 ∈ chenSiftedSupport x z := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨m, hmsupport, hmt⟩
    rw [mem_chenTriplesSmall] at hmt
    obtain ⟨hp1, hp2, hp3, hprod, hz1, hy1, hy2, hN, hz3, -⟩ := hmt
    exact ⟨hp1, hp2, hp3, hz1, hy1, hy2, hN, hz3, hprod ▸ hmsupport⟩
  · rintro ⟨hp1, hp2, hp3, hz1, hy1, hy2, hN, hz3, hprodin⟩
    refine ⟨t.1 * t.2.1 * t.2.2, hprodin, ?_⟩
    rw [mem_chenTriplesSmall]
    have hb1' : t.1 ≤ t.1 * t.2.1 * t.2.2 := by
      calc t.1 ≤ t.1 * (t.2.1 * t.2.2) :=
            Nat.le_mul_of_pos_right t.1 (Nat.mul_pos hp2.pos hp3.pos)
        _ = t.1 * t.2.1 * t.2.2 := by rw [mul_assoc]
    have hb2' : t.2.1 ≤ t.1 * t.2.1 * t.2.2 := by
      calc t.2.1 ≤ t.1 * t.2.1 := Nat.le_mul_of_pos_left t.2.1 hp1.pos
        _ ≤ t.1 * t.2.1 * t.2.2 := Nat.le_mul_of_pos_right _ hp3.pos
    have hb3' : t.2.2 ≤ t.1 * t.2.1 * t.2.2 :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos hp1.pos hp2.pos)
    exact ⟨hp1, hp2, hp3, rfl, hz1, hy1, hy2, hN, hz3, hb1', hb2', hb3'⟩

/-- The membership characterization of the large-triple correction set,
identically. -/
theorem mem_chenTriplesLargeCorrection {x z y : ℕ} {t : ℕ × ℕ × ℕ} :
    t ∈ (chenSiftedSupport x z).biUnion (fun m => chenTriplesLarge z y (2 * x + 1) m) ↔
      t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
        y ≤ t.1 ∧ t.1 ≤ t.2.1 ∧ t.1 * t.2.1 ^ 2 ≤ 2 * x + 1 ∧ z ≤ t.2.2 ∧
        t.1 * t.2.1 * t.2.2 ∈ chenSiftedSupport x z := by
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨m, hmsupport, hmt⟩
    rw [mem_chenTriplesLarge] at hmt
    obtain ⟨hp1, hp2, hp3, hprod, hy1, hy2, hN, hz3, -⟩ := hmt
    exact ⟨hp1, hp2, hp3, hy1, hy2, hN, hz3, hprod ▸ hmsupport⟩
  · rintro ⟨hp1, hp2, hp3, hy1, hy2, hN, hz3, hprodin⟩
    refine ⟨t.1 * t.2.1 * t.2.2, hprodin, ?_⟩
    rw [mem_chenTriplesLarge]
    have hb1' : t.1 ≤ t.1 * t.2.1 * t.2.2 := by
      calc t.1 ≤ t.1 * (t.2.1 * t.2.2) :=
            Nat.le_mul_of_pos_right t.1 (Nat.mul_pos hp2.pos hp3.pos)
        _ = t.1 * t.2.1 * t.2.2 := by rw [mul_assoc]
    have hb2' : t.2.1 ≤ t.1 * t.2.1 * t.2.2 := by
      calc t.2.1 ≤ t.1 * t.2.1 := Nat.le_mul_of_pos_left t.2.1 hp1.pos
        _ ≤ t.1 * t.2.1 * t.2.2 := Nat.le_mul_of_pos_right _ hp3.pos
    have hb3' : t.2.2 ≤ t.1 * t.2.1 * t.2.2 :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos hp1.pos hp2.pos)
    exact ⟨hp1, hp2, hp3, rfl, hy1, hy2, hN, hz3, hb1', hb2', hb3'⟩

/-- The real-valued per-element expansion of the integerised weight — the
cast bridge for the assembly. -/
theorem chenWeight2_cast (z y N m : ℕ) :
    (chenWeight2 z y N m : ℝ) =
      2 - (chenSmallCount z y m : ℝ) - ((chenTriplesSmall z y N m).card : ℝ) -
        2 * ((chenTriplesLarge z y N m).card : ℝ) := by
  unfold chenWeight2
  push_cast
  ring

/-- **The decomposition identity** — the machine-checked form of the
literature's `S = S1 − ½S2 − ½T1 − T2`, integerised to
`2S = 2·S1 − S2 − T1 − 2·T2` ([MS2017] Appendix A; the per-element weight
correspondence is documented in `docs/sg_chen_bridge.md` §1.1). Exact finite
algebra for every `x, z, y` — no analytic content, no approximation. The
correction quantities appear in their **switched** (prime/triple-enumerated)
forms through the machine-checked switches `sum_smallCount_eq_...`,
`sum_triplesSmall_eq_correction`, `sum_triplesLarge_eq_correction`. -/
theorem two_mul_chenWeightedSum_eq (x z y : ℕ) :
    2 * chenWeightedSum x z y =
      2 * (chenMainSiftedCount x z : ℝ) - (chenSmallPrimeCorrection x z y : ℝ) -
        (chenTriplesSmallCorrection x z y : ℝ) -
        2 * (chenTriplesLargeCorrection x z y : ℝ) := by
  unfold chenWeightedSum
  change 2 * (∑ m ∈ chenSiftedSupport x z, (chenWeight2 z y (2 * x + 1) m : ℝ) / 2) =
    2 * ((chenSiftedSupport x z).card : ℝ) - (chenSmallPrimeCorrection x z y : ℝ) -
      (chenTriplesSmallCorrection x z y : ℝ) -
      2 * (chenTriplesLargeCorrection x z y : ℝ)
  rw [Finset.mul_sum]
  have key : ∀ m ∈ chenSiftedSupport x z,
      2 * ((chenWeight2 z y (2 * x + 1) m : ℝ) / 2) =
        (chenWeight2 z y (2 * x + 1) m : ℝ) := by
    intro m _
    ring
  rw [Finset.sum_congr rfl key]
  -- expand the weight per element and distribute
  have hexp : ∀ m ∈ chenSiftedSupport x z,
      (chenWeight2 z y (2 * x + 1) m : ℝ) =
        2 - (chenSmallCount z y m : ℝ) -
          ((chenTriplesSmall z y (2 * x + 1) m).card : ℝ) -
          2 * ((chenTriplesLarge z y (2 * x + 1) m).card : ℝ) := by
    intro m _
    exact chenWeight2_cast z y (2 * x + 1) m
  rw [Finset.sum_congr rfl hexp]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, ← Finset.mul_sum, nsmul_eq_mul]
  -- convert the per-element correction sums to the switched quantities
  have hsc : ∑ m ∈ chenSiftedSupport x z, (chenSmallCount z y m : ℝ) =
      (chenSmallPrimeCorrection x z y : ℝ) := by
    rw [← Nat.cast_sum, sum_smallCount_eq_smallPrimeCorrection x z y]
  have hts : ∑ m ∈ chenSiftedSupport x z,
      ((chenTriplesSmall z y (2 * x + 1) m).card : ℝ) =
      (chenTriplesSmallCorrection x z y : ℝ) := by
    rw [← Nat.cast_sum, sum_triplesSmall_eq_correction x z y]
  have htl : ∑ m ∈ chenSiftedSupport x z,
      ((chenTriplesLarge z y (2 * x + 1) m).card : ℝ) =
      (chenTriplesLargeCorrection x z y : ℝ) := by
    rw [← Nat.cast_sum, sum_triplesLarge_eq_correction x z y]
  rw [hsc, hts, htl]
  ring

end PsiQ2
