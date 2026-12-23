import PsiQ2.SophieGermain.LowerBound.RosserWeights
import PsiQ2.SophieGermain.LowerBound.LinearSieveFF

/-!
# The linear sieve, part 5: the main terms (Brief 81)

**Unconditional file.** This is Stage D of the proof of `linearSieve_obligation`
(blueprint §34.2 of `docs/sg_character_large_sieve.md`, nodes D1–D5; paper proofs in
§38.1). Nothing here changes the status of any obligation. The theorems are sieve
inequalities for any finite set of primes `P` and any density `δ` with `0 ⩽ δ < 1` that
satisfies an explicit `(1 + ε)` dimension condition. Those hypotheses appear in the
statements, as in any textbook lemma; no registered obligation is a premise.

* **D1** (`rosserG_upper_eq`, `rosserG_lower_eq`): `G⁺ = V(z) + Σ_{n odd} T_n` and
  `G⁻ = V(z) − Σ_{n even} T_n`, as finite sums, with `T_n` the sum over the sets whose
  first failing position is `n` ([L] (4.3)–(4.4), [BJS] (28)).
* **D2** (`Tn_succ`, `Tn_one_eq`, `Tn_one_eq_zero`): the recursion, removing the largest
  prime, and `T₁ = V(D^{1/3}) − V(z)` for `1 ⩽ s ⩽ 3`, `0` for `s > 3`.
* **D3** (`partial_summation`): Nathanson's Lemma 9.8 ([B20] Lemma 7), with the
  Stieltjes integral written as `∫_w^z Φ(u)·log z/(u (log u)²) du`.
* **D4** (`Tn_le`): `T_n(D, z) ⩽ V(z)(f_n(s) + ε·τ_n·e²·h(s))`, both parities, with the
  project's single ratio `ρ = 0.9913` (`tauSeq`, `sum_tauSeq_le`).
* **D5** (`rosserG_upper_le`, `rosserG_lower_ge`): `G⁺ ⩽ V(z)(𝔽(s) + 29600ε)` for
  `s ⩾ 1` and `G⁻ ⩾ V(z)(𝕗(s) − 29600ε)` for `s ⩾ 2`.

Conventions: `V(u) = ∏_{p∈P, p<u}(1 − δ(p))` with the strict inequality (`Vb`); positions
are counted from the largest element, as in `RosserWeights`.
-/

namespace PsiQ2

open Finset Real

namespace LinearSieveMain

attribute [local instance] Classical.propDecidable

open RosserWeights LinearSieveFn LinearSieveFF

/-! ### Definitions -/

/-- `V(u) = ∏_{p∈P, p<u}(1 − δ(p))`, with the strict inequality. -/
noncomputable def Vb (P : Finset ℕ) (δ : ℕ → ℝ) (u : ℝ) : ℝ :=
  ∏ p ∈ P.filter (fun p : ℕ => (p : ℝ) < u), (1 - δ p)

/-- The general weighted sum of §38.1 item 1: over `q ∈ Q` and the sets `B` of elements of
`Q` above `q` that are admissible at offset `k` and level `D` and with `(∏B)q³ ⩾ D`, the
weight `w(|B|)·δ(q)δ(B)V_R(q)`. -/
noncomputable def Psi (δ : ℕ → ℝ) (R Q : Finset ℕ) (D : ℝ) (k : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ q ∈ Q, ∑ B ∈ (Q.filter (fun p => q < p)).powerset.filter
      (fun B => rosserAdm D k 1 B ∧ D ≤ (((∏ r ∈ B, r) * q ^ 3 : ℕ) : ℝ)),
    w B.card * (δ q * (∏ r ∈ B, δ r) * Vb R δ q)

/-- **`T_n(D, z)`** ([BJS] (28)): the sum over the sets `A = B ∪ {q}` of `n` primes of `P`
below `z`, with `q = min A`, whose first failing position is `n`: `B` is admissible at
offset `n mod 2` (every tested position `m < n`, `m ≡ n`, passes) and `(∏B)·q³ ⩾ D` (the
position `n` fails). The weight is `δ(q)δ(B)V(q)`. -/
noncomputable def Tn (δ : ℕ → ℝ) (P : Finset ℕ) (n : ℕ) (D z : ℝ) : ℝ :=
  ∑ q ∈ P.filter (fun p : ℕ => (p : ℝ) < z),
    ∑ B ∈ ((P.filter (fun p : ℕ => (p : ℝ) < z)).filter (fun p => q < p)).powerset.filter
        (fun B => B.card + 1 = n ∧ rosserAdm D (n % 2) 1 B ∧
          D ≤ (((∏ r ∈ B, r) * q ^ 3 : ℕ) : ℝ)),
      δ q * (∏ r ∈ B, δ r) * Vb P δ q

variable {δ : ℕ → ℝ}

theorem Tn_eq_Psi (P : Finset ℕ) (n : ℕ) (D z : ℝ) :
    Tn δ P n D z = Psi δ P (P.filter (fun p : ℕ => (p : ℝ) < z)) D (n % 2)
      (fun c => if c + 1 = n then 1 else 0) := by
  unfold Tn Psi
  refine sum_congr rfl fun q _ => ?_
  rw [sum_filter, sum_filter]
  refine sum_congr rfl fun B _ => ?_
  by_cases h1 : B.card + 1 = n <;> by_cases h2 : rosserAdm D (n % 2) 1 B <;>
    by_cases h3 : D ≤ (((∏ r ∈ B, r) * q ^ 3 : ℕ) : ℝ) <;> simp [h1, h2]

/-! ### Admissibility: scaling and parity -/

theorem rosserAdm_scale {D : ℝ} {k m : ℕ} {S : Finset ℕ} (hm : 0 < m) :
    rosserAdm D k m S ↔ rosserAdm (D / m) k 1 S := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  unfold rosserAdm
  refine forall_congr' fun q => forall_congr' fun _ => forall_congr' fun _ => ?_
  push_cast
  rw [lt_div_iff₀ hm']
  constructor <;> intro h <;> linarith

theorem rosserAdm_mod_two {D : ℝ} {k m : ℕ} {S : Finset ℕ} :
    rosserAdm D k m S ↔ rosserAdm D (k % 2) m S := by
  unfold rosserAdm
  refine forall_congr' fun q => forall_congr' fun _ => ?_
  constructor <;> intro h hk <;> exact h (by omega)

/-- The insertion rule at scale `1`, with the level divided out: for `a > 0` above every
element of `S`, `S ∪ {a}` is admissible at `(D, k)` iff `a` is allowed and `S` is
admissible at `(D/a, k + 1)`. -/
theorem rosserAdm_insert_div {D : ℝ} {k : ℕ} {S : Finset ℕ} {a : ℕ} (hS : ∀ r ∈ S, r < a)
    (ha : 0 < a) :
    rosserAdm D k 1 (insert a S) ↔
      ((k + 1) % 2 = 0 → ((a ^ 3 : ℕ) : ℝ) < D) ∧ rosserAdm (D / a) (k + 1) 1 S := by
  rw [rosserAdm_insert hS, one_mul, one_mul, rosserAdm_scale ha]

/-! ### `V` -/

theorem Vb_nonneg {P : Finset ℕ} (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) (u : ℝ) :
    0 ≤ Vb P δ u :=
  prod_nonneg fun p hp => by linarith [(hδ p (mem_filter.mp hp).1).2]

theorem Vb_pos {P : Finset ℕ} (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) (u : ℝ) :
    0 < Vb P δ u :=
  prod_pos fun p hp => by linarith [(hδ p (mem_filter.mp hp).1).2]

/-- `V(u) = V(a)·∏_{p∈P, a⩽p<u}(1 − δ(p))` for `a ⩽ u`. -/
theorem Vb_split (P : Finset ℕ) (δ : ℕ → ℝ) {a u : ℝ} (hau : a ≤ u) :
    Vb P δ u = Vb P δ a * ∏ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < u), (1 - δ p) := by
  unfold Vb
  rw [← prod_union]
  · congr 1
    ext p
    simp only [mem_filter, mem_union]
    constructor
    · rintro ⟨hp, h⟩
      by_cases hpa : (p : ℝ) < a
      · exact Or.inl ⟨hp, hpa⟩
      · exact Or.inr ⟨hp, not_lt.mp hpa, h⟩
    · rintro (⟨hp, h⟩ | ⟨hp, _, h⟩)
      · exact ⟨hp, lt_of_lt_of_le h hau⟩
      · exact ⟨hp, h⟩
  · refine disjoint_filter.mpr fun p _ h1 h2 => ?_
    linarith [h2.1]

theorem Vb_antitone {P : Finset ℕ} (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) {a u : ℝ}
    (hau : a ≤ u) : Vb P δ u ≤ Vb P δ a := by
  rw [Vb_split P δ hau]
  have h1 : ∏ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < u), (1 - δ p) ≤ 1 :=
    prod_le_one₀ (fun p hp => by linarith [(hδ p (mem_filter.mp hp).1).2])
      (fun p hp => by linarith [(hδ p (mem_filter.mp hp).1).1])
  have h0 := Vb_nonneg hδ a
  nlinarith

/-- **The telescoping** (§38.1 item 2): `Σ_{p∈P, a⩽p<b} δ(p)V(p) = V(a) − V(b)` for
`a ⩽ b`. -/
theorem sum_delta_Vb (P : Finset ℕ) (δ : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), δ p * Vb P δ p =
      Vb P δ a - Vb P δ b := by
  set S := P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b) with hS
  have hord := prod_one_sub_ordered S δ
  have hV : ∀ i ∈ S, Vb P δ i = Vb P δ a * ∏ j ∈ S with j < i, (1 - δ j) := by
    intro i hi
    have hi' := (mem_filter.mp hi).2
    rw [Vb_split P δ hi'.1]
    congr 1
    refine prod_congr ?_ fun _ _ => rfl
    ext j
    simp only [hS, mem_filter]
    constructor
    · rintro ⟨hj, h1, h2⟩
      exact ⟨⟨hj, h1, lt_trans h2 hi'.2⟩, by exact_mod_cast h2⟩
    · rintro ⟨⟨hj, h1, _⟩, h2⟩
      exact ⟨hj, h1, by exact_mod_cast h2⟩
  rw [Vb_split P δ hab, ← hS, hord, sum_congr rfl fun i hi => by rw [hV i hi], mul_sub,
    mul_one, mul_sum]
  have : ∀ i ∈ S, δ i * (Vb P δ a * ∏ j ∈ S with j < i, (1 - δ j)) =
      Vb P δ a * (δ i * ∏ j ∈ S with j < i, (1 - δ j)) := fun i _ => by ring
  rw [sum_congr rfl this]
  ring

/-! ### The insertion lemmas -/

theorem Vb_insert_of_lt (R : Finset ℕ) {a q : ℕ} (hq : q < a) :
    Vb (insert a R) δ q = Vb R δ q := by
  unfold Vb
  rw [filter_insert, ite_eq_right (by exact_mod_cast hq.not_gt)]

theorem Vb_insert_self {Q : Finset ℕ} {a : ℕ} (hQ : ∀ x ∈ Q, x < a) :
    Vb (insert a Q) δ a = ∏ p ∈ Q, (1 - δ p) := by
  unfold Vb
  rw [filter_insert, ite_eq_right (lt_irrefl _)]
  congr 1
  exact filter_true_of_mem fun x hx => by exact_mod_cast hQ x hx

/-- **(G)**: `G_k^D(Q ∪ {a}) = G_k^D(Q) − 1[allowed]·δ(a)·G_{k+1}^{D/a}(Q)`. -/
theorem rosserG_insert {Q : Finset ℕ} {a : ℕ} (hQ : ∀ x ∈ Q, x < a) (ha : 0 < a) (D : ℝ)
    (k : ℕ) :
    rosserG D k δ (insert a Q) = rosserG D k δ Q -
      (if ((k + 1) % 2 = 0 → ((a ^ 3 : ℕ) : ℝ) < D) then
        δ a * rosserG (D / a) (k + 1) δ Q else 0) := by
  have haQ : a ∉ Q := fun h => lt_irrefl a (hQ a h)
  unfold rosserG
  rw [sum_powerset_insert haQ, sub_eq_add_neg]
  congr 1
  have key : ∀ S ∈ Q.powerset, rosserLam D k (insert a S) * ∏ p ∈ insert a S, δ p =
      -(if ((k + 1) % 2 = 0 → ((a ^ 3 : ℕ) : ℝ) < D) then
        δ a * (rosserLam (D / a) (k + 1) S * ∏ p ∈ S, δ p) else 0) := by
    intro S hS
    have hSa : ∀ r ∈ S, r < a := fun r hr => hQ r (mem_powerset.mp hS hr)
    have haS : a ∉ S := fun h => lt_irrefl a (hSa a h)
    unfold rosserLam
    rw [prod_insert haS, card_insert_of_notMem haS]
    by_cases hal : (k + 1) % 2 = 0 → ((a ^ 3 : ℕ) : ℝ) < D
    · rw [ite_eq_left hal]
      by_cases hA : rosserAdm (D / a) (k + 1) 1 S
      · rw [ite_eq_left ((rosserAdm_insert_div hSa ha).mpr ⟨hal, hA⟩), ite_eq_left hA]; ring
      · rw [ite_eq_right fun h => hA ((rosserAdm_insert_div hSa ha).mp h).2, ite_eq_right hA]; ring
    · rw [ite_eq_right hal, ite_eq_right fun h => hal ((rosserAdm_insert_div hSa ha).mp h).1]; ring
  rw [sum_congr rfl key, sum_neg_distrib]
  congr 1
  by_cases hal : (k + 1) % 2 = 0 → ((a ^ 3 : ℕ) : ℝ) < D
  · simp only [ite_eq_left hal, mul_sum]
  · simp only [ite_eq_right hal, sum_const_zero]

/-- **(Ψ)**, the insertion lemma for the weighted sum (§38.1 item 1). -/
theorem Psi_insert (R : Finset ℕ) {Q : Finset ℕ} {a : ℕ} (hQ : ∀ x ∈ Q, x < a) (ha : 0 < a)
    (D : ℝ) (k : ℕ) (w : ℕ → ℝ) :
    Psi δ R (insert a Q) D k w = Psi δ R Q D k w +
      (if D ≤ ((a ^ 3 : ℕ) : ℝ) then w 0 * (δ a * Vb R δ a) else 0) +
      (if ((k + 1) % 2 = 0 → ((a ^ 3 : ℕ) : ℝ) < D) then
        δ a * Psi δ R Q (D / a) (k + 1) (fun c => w (c + 1)) else 0) := by
  have haQ : a ∉ Q := fun h => lt_irrefl a (hQ a h)
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  unfold Psi
  rw [sum_insert haQ]
  -- the outer index `q = a`: only `B = ∅`
  have h1 : (insert a Q).filter (fun p => a < p) = ∅ :=
    filter_eq_empty_iff.mpr fun x hx => by
      rcases mem_insert.mp hx with rfl | hx
      · exact lt_irrefl _
      · exact not_lt.mpr (hQ x hx).le
  have hterm : ∑ B ∈ ((insert a Q).filter (fun p => a < p)).powerset.filter
      (fun B => rosserAdm D k 1 B ∧ D ≤ (((∏ r ∈ B, r) * a ^ 3 : ℕ) : ℝ)),
      w B.card * (δ a * (∏ r ∈ B, δ r) * Vb R δ a) =
      if D ≤ ((a ^ 3 : ℕ) : ℝ) then w 0 * (δ a * Vb R δ a) else 0 := by
    rw [h1, powerset_empty, sum_filter, sum_singleton]
    simp [rosserAdm_empty]
  rw [hterm]
  -- the outer indices `q ∈ Q`
  have hq : ∀ q ∈ Q,
      ∑ B ∈ ((insert a Q).filter (fun p => q < p)).powerset.filter
        (fun B => rosserAdm D k 1 B ∧ D ≤ (((∏ r ∈ B, r) * q ^ 3 : ℕ) : ℝ)),
        w B.card * (δ q * (∏ r ∈ B, δ r) * Vb R δ q) =
      ∑ B ∈ (Q.filter (fun p => q < p)).powerset.filter
        (fun B => rosserAdm D k 1 B ∧ D ≤ (((∏ r ∈ B, r) * q ^ 3 : ℕ) : ℝ)),
        w B.card * (δ q * (∏ r ∈ B, δ r) * Vb R δ q) +
      (if ((k + 1) % 2 = 0 → ((a ^ 3 : ℕ) : ℝ) < D) then
        δ a * ∑ B ∈ (Q.filter (fun p => q < p)).powerset.filter
          (fun B => rosserAdm (D / a) (k + 1) 1 B ∧
            D / a ≤ (((∏ r ∈ B, r) * q ^ 3 : ℕ) : ℝ)),
          w (B.card + 1) * (δ q * (∏ r ∈ B, δ r) * Vb R δ q) else 0) := by
    intro q hqQ
    have hfi : (insert a Q).filter (fun p => q < p) = insert a (Q.filter (fun p => q < p)) := by
      rw [filter_insert, ite_eq_left (hQ q hqQ)]
    have haF : a ∉ Q.filter (fun p => q < p) := fun h => haQ (mem_filter.mp h).1
    rw [hfi, sum_filter, sum_powerset_insert haF, ← sum_filter]
    congr 1
    have key : ∀ B ∈ (Q.filter (fun p => q < p)).powerset,
        (if rosserAdm D k 1 (insert a B) ∧
            D ≤ (((∏ r ∈ insert a B, r) * q ^ 3 : ℕ) : ℝ) then
          w (insert a B).card * (δ q * (∏ r ∈ insert a B, δ r) * Vb R δ q) else 0) =
        if ((k + 1) % 2 = 0 → ((a ^ 3 : ℕ) : ℝ) < D) then
          δ a * (if rosserAdm (D / a) (k + 1) 1 B ∧
              D / a ≤ (((∏ r ∈ B, r) * q ^ 3 : ℕ) : ℝ) then
            w (B.card + 1) * (δ q * (∏ r ∈ B, δ r) * Vb R δ q) else 0) else 0 := by
      intro B hB
      have hBa : ∀ r ∈ B, r < a := fun r hr => hQ r (mem_filter.mp (mem_powerset.mp hB hr)).1
      have haB : a ∉ B := fun h => lt_irrefl a (hBa a h)
      have hfail : D ≤ (((∏ r ∈ insert a B, r) * q ^ 3 : ℕ) : ℝ) ↔
          D / a ≤ (((∏ r ∈ B, r) * q ^ 3 : ℕ) : ℝ) := by
        rw [prod_insert haB, div_le_iff₀ ha']
        push_cast
        constructor <;> intro h <;> linarith
      rw [card_insert_of_notMem haB, prod_insert (f := δ) haB]
      by_cases hal : (k + 1) % 2 = 0 → ((a ^ 3 : ℕ) : ℝ) < D
      · rw [ite_eq_left hal]
        by_cases hc : rosserAdm (D / a) (k + 1) 1 B ∧ D / a ≤ (((∏ r ∈ B, r) * q ^ 3 : ℕ) : ℝ)
        · rw [ite_eq_left ⟨(rosserAdm_insert_div hBa ha).mpr ⟨hal, hc.1⟩, hfail.mpr hc.2⟩,
            ite_eq_left hc]
          ring
        · rw [ite_eq_right hc, ite_eq_right fun h =>
            hc ⟨((rosserAdm_insert_div hBa ha).mp h.1).2, hfail.mp h.2⟩]
          ring
      · rw [ite_eq_right hal, ite_eq_right fun h => hal ((rosserAdm_insert_div hBa ha).mp h.1).1]
    rw [sum_congr rfl key]
    by_cases hal : (k + 1) % 2 = 0 → ((a ^ 3 : ℕ) : ℝ) < D
    · simp only [ite_eq_left hal, mul_sum, sum_filter]
    · simp only [ite_eq_right hal, sum_const_zero]
  rw [sum_congr rfl hq, sum_add_distrib]
  by_cases hal : (k + 1) % 2 = 0 → ((a ^ 3 : ℕ) : ℝ) < D
  · simp only [ite_eq_left hal, mul_sum]
    ring
  · simp only [ite_eq_right hal, sum_const_zero]
    ring

/-! ### Linearity and congruence of `Psi` -/

theorem Psi_congr_R {R R' Q : Finset ℕ} (h : ∀ q ∈ Q, Vb R δ q = Vb R' δ q) (D : ℝ) (k : ℕ)
    (w : ℕ → ℝ) : Psi δ R Q D k w = Psi δ R' Q D k w := by
  unfold Psi
  refine sum_congr rfl fun q hq => sum_congr rfl fun B _ => ?_
  rw [h q hq]

theorem card_lt_of_mem_powerset_filter {Q B : Finset ℕ} {q : ℕ} (hq : q ∈ Q)
    (hB : B ∈ (Q.filter (fun p => q < p)).powerset) : B.card < Q.card :=
  lt_of_le_of_lt (card_le_card (mem_powerset.mp hB))
    (card_lt_card (filter_ssubset.mpr ⟨q, hq, lt_irrefl q⟩))

theorem Psi_congr_w {R Q : Finset ℕ} {w w' : ℕ → ℝ} (h : ∀ c < Q.card, w c = w' c) (D : ℝ)
    (k : ℕ) : Psi δ R Q D k w = Psi δ R Q D k w' := by
  unfold Psi
  refine sum_congr rfl fun q hq => sum_congr rfl fun B hB => ?_
  rw [h B.card (card_lt_of_mem_powerset_filter hq (mem_filter.mp hB).1)]

theorem Psi_smul (R Q : Finset ℕ) (D : ℝ) (k : ℕ) (w : ℕ → ℝ) (c : ℝ) :
    Psi δ R Q D k (fun j => c * w j) = c * Psi δ R Q D k w := by
  unfold Psi
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun B _ => ?_
  ring

theorem Psi_sum (R Q : Finset ℕ) (D : ℝ) (k : ℕ) (s : Finset ℕ) (w : ℕ → ℕ → ℝ) :
    ∑ m ∈ s, Psi δ R Q D k (w m) = Psi δ R Q D k (fun c => ∑ m ∈ s, w m c) := by
  unfold Psi
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun B _ => ?_
  rw [sum_mul]

theorem Psi_mod_two (R Q : Finset ℕ) (D : ℝ) (k : ℕ) (w : ℕ → ℝ) :
    Psi δ R Q D k w = Psi δ R Q D (k % 2) w := by
  unfold Psi
  refine sum_congr rfl fun q _ => ?_
  congr 1
  ext B
  simp only [mem_filter]
  rw [rosserAdm_mod_two (k := k)]

/-! ### D1: the main-term identity -/

/-- The weights `w_k(c) = (−1)^{c+1}·1[k + c + 1 even]` of §38.1 item 1. -/
noncomputable def wSign (k c : ℕ) : ℝ := (-1) ^ (c + 1) * if (k + c + 1) % 2 = 0 then 1 else 0

theorem wSign_succ (k c : ℕ) : wSign k (c + 1) = -wSign (k + 1) c := by
  unfold wSign
  rw [show k + (c + 1) + 1 = k + 1 + c + 1 by ring, pow_succ]
  ring

/-- **The identity behind D1**: `G_k^D(Q) = ∏_{p∈Q}(1 − δ(p)) − Ψ_Q(Q, D, k, w_k)` for
every finite set `Q` of positive integers, every level `D` and every offset `k`. -/
theorem rosserG_eq_sub_Psi (Q : Finset ℕ) :
    (∀ p ∈ Q, 0 < p) → ∀ (D : ℝ) (k : ℕ),
      rosserG D k δ Q = ∏ p ∈ Q, (1 - δ p) - Psi δ Q Q D k (wSign k) := by
  induction Q using Finset.induction_on_max with
  | empty =>
    intro _ D k
    simp [rosserG, Psi, rosserLam, rosserAdm_empty]
  | insert a Q hQ ih =>
    intro hpos D k
    have ha : 0 < a := hpos a (mem_insert_self a Q)
    have hposQ : ∀ p ∈ Q, 0 < p := fun p hp => hpos p (mem_insert_of_mem hp)
    have haQ : a ∉ Q := fun h => lt_irrefl a (hQ a h)
    rw [rosserG_insert hQ ha, Psi_insert _ hQ ha, ih hposQ, ih hposQ,
      Psi_congr_R (R := insert a Q) (R' := Q) (fun q hq => Vb_insert_of_lt Q (hQ q hq)),
      Psi_congr_R (R := insert a Q) (R' := Q) (fun q hq => Vb_insert_of_lt Q (hQ q hq)),
      Vb_insert_self hQ, prod_insert haQ]
    have hw : (fun c => wSign k (c + 1)) = fun c => -1 * wSign (k + 1) c := by
      funext c; rw [wSign_succ]; ring
    rw [hw, Psi_smul]
    have hw0 : wSign k 0 = -(if (k + 1) % 2 = 0 then 1 else 0) := by
      unfold wSign
      split_ifs <;> norm_num
    rw [hw0]
    by_cases hal : (k + 1) % 2 = 0 → ((a ^ 3 : ℕ) : ℝ) < D
    · rw [ite_eq_left hal, ite_eq_left hal]
      by_cases hk : (k + 1) % 2 = 0
      · rw [ite_eq_right (not_le.mpr (hal hk))]; ring
      · rw [ite_eq_right hk]; split_ifs <;> ring
    · rw [ite_eq_right hal, ite_eq_right hal]
      have hk : (k + 1) % 2 = 0 := by
        by_contra h
        exact hal fun h' => absurd h' h
      have hc : D ≤ ((a ^ 3 : ℕ) : ℝ) := not_lt.mp fun h => hal fun _ => h
      rw [ite_eq_left hc, ite_eq_left hk]; ring

theorem Vb_eq_prod {P : Finset ℕ} {z : ℝ} (hPz : ∀ p ∈ P, (p : ℝ) < z) :
    Vb P δ z = ∏ p ∈ P, (1 - δ p) := by
  unfold Vb
  rw [filter_true_of_mem hPz]

theorem filter_lt_eq_self {P : Finset ℕ} {z : ℝ} (hPz : ∀ p ∈ P, (p : ℝ) < z) :
    P.filter (fun p : ℕ => (p : ℝ) < z) = P := filter_true_of_mem hPz

theorem sum_ite_two_mul_add_one {N c : ℕ} (hc : c < N) :
    ∑ m ∈ range N, (if c + 1 = 2 * m + 1 then (1 : ℝ) else 0) =
      if c % 2 = 0 then 1 else 0 := by
  by_cases h : c % 2 = 0
  · rw [ite_eq_left h, sum_eq_single (c / 2)]
    · rw [ite_eq_left (by omega)]
    · intro m _ hm; rw [ite_eq_right (by omega)]
    · intro hm; exact absurd (mem_range.mpr (by omega)) hm
  · rw [ite_eq_right h]
    exact sum_eq_zero fun m _ => ite_eq_right (by omega)

theorem sum_ite_two_mul_add_two {N c : ℕ} (hc : c < N) :
    ∑ m ∈ range N, (if c + 1 = 2 * m + 2 then (1 : ℝ) else 0) =
      if c % 2 = 1 then 1 else 0 := by
  by_cases h : c % 2 = 1
  · rw [ite_eq_left h, sum_eq_single (c / 2)]
    · rw [ite_eq_left (by omega)]
    · intro m _ hm; rw [ite_eq_right (by omega)]
    · intro hm; exact absurd (mem_range.mpr (by omega)) hm
  · rw [ite_eq_right h]
    exact sum_eq_zero fun m _ => ite_eq_right (by omega)

/-- **D1, the upper main term** ([L] (4.4), [BJS] (28)): for a finite set `P` of primes
below `z`, `G⁺ = V(z) + Σ_{n odd} T_n(D, z)`, the sum over `n = 2m + 1` with `m < |P|`
(the terms with `n > |P|` vanish). -/
theorem rosserG_upper_eq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {z : ℝ}
    (hPz : ∀ p ∈ P, (p : ℝ) < z) (D : ℝ) :
    rosserG D 1 δ P = Vb P δ z + ∑ m ∈ range P.card, Tn δ P (2 * m + 1) D z := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).pos
  rw [rosserG_eq_sub_Psi P hpos D 1, Vb_eq_prod hPz]
  have hT : ∀ m ∈ range P.card, Tn δ P (2 * m + 1) D z =
      Psi δ P P D 1 (fun c => if c + 1 = 2 * m + 1 then 1 else 0) := by
    intro m _
    rw [Tn_eq_Psi, filter_lt_eq_self hPz, show (2 * m + 1) % 2 = 1 by omega]
  rw [sum_congr rfl hT, Psi_sum]
  have hw : Psi δ P P D 1 (wSign 1) =
      Psi δ P P D 1 (fun c => -1 * ∑ m ∈ range P.card, if c + 1 = 2 * m + 1 then 1 else 0) := by
    refine Psi_congr_w (fun c hc => ?_) D 1
    rw [sum_ite_two_mul_add_one hc]
    unfold wSign
    by_cases h : c % 2 = 0
    · rw [ite_eq_left (by omega), ite_eq_left h, pow_succ, pow_mul_comm']
      rw [show (-1 : ℝ) ^ c = 1 from (Even.neg_one_pow ⟨c / 2, by omega⟩)]; ring
    · rw [ite_eq_right (by omega), ite_eq_right h]; ring
  rw [hw, Psi_smul]
  ring

/-- **D1, the lower main term**: for a finite set `P` of primes below `z`,
`G⁻ = V(z) − Σ_{n even ⩾ 2} T_n(D, z)`, the sum over `n = 2m + 2` with `m < |P|`. -/
theorem rosserG_lower_eq {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {z : ℝ}
    (hPz : ∀ p ∈ P, (p : ℝ) < z) (D : ℝ) :
    rosserG D 0 δ P = Vb P δ z - ∑ m ∈ range P.card, Tn δ P (2 * m + 2) D z := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (hP p hp).pos
  rw [rosserG_eq_sub_Psi P hpos D 0, Vb_eq_prod hPz]
  have hT : ∀ m ∈ range P.card, Tn δ P (2 * m + 2) D z =
      Psi δ P P D 0 (fun c => if c + 1 = 2 * m + 2 then 1 else 0) := by
    intro m _
    rw [Tn_eq_Psi, filter_lt_eq_self hPz, show (2 * m + 2) % 2 = 0 by omega]
  rw [sum_congr rfl hT, Psi_sum]
  have hw : Psi δ P P D 0 (wSign 0) =
      Psi δ P P D 0 (fun c => 1 * ∑ m ∈ range P.card, if c + 1 = 2 * m + 2 then 1 else 0) := by
    refine Psi_congr_w (fun c hc => ?_) D 0
    rw [sum_ite_two_mul_add_two hc]
    unfold wSign
    by_cases h : c % 2 = 1
    · rw [ite_eq_left (by omega), ite_eq_left h]
      rw [show (-1 : ℝ) ^ (c + 1) = 1 from (Even.neg_one_pow ⟨c / 2 + 1, by omega⟩)]
    · rw [ite_eq_right (by omega), ite_eq_right h]; ring
  rw [hw, Psi_smul]
  ring

/-! ### D2: the recursion and `T₁` -/

/-- The recursion for the weighted sum, by induction on `Q` adding its largest element. -/
theorem Psi_succ_eq_sum (P Q : Finset ℕ) :
    (∀ p ∈ Q, 0 < p) → ∀ (D : ℝ) (n : ℕ), 1 ≤ n →
      Psi δ P Q D ((n + 1) % 2) (fun c => if c + 1 = n + 1 then 1 else 0) =
        ∑ p ∈ Q, (if ((n + 1) % 2 = 1 → ((p ^ 3 : ℕ) : ℝ) < D) then
          δ p * Psi δ P (Q.filter (fun r => r < p)) (D / p) (n % 2)
            (fun c => if c + 1 = n then 1 else 0) else 0) := by
  induction Q using Finset.induction_on_max with
  | empty => intro _ D n _; simp [Psi]
  | insert a Q hQ ih =>
    intro hpos D n hn
    have ha : 0 < a := hpos a (mem_insert_self a Q)
    have hposQ : ∀ p ∈ Q, 0 < p := fun p hp => hpos p (mem_insert_of_mem hp)
    have haQ : a ∉ Q := fun h => lt_irrefl a (hQ a h)
    rw [Psi_insert _ hQ ha, ih hposQ D n hn, sum_insert haQ]
    have h0 : (if (0 : ℕ) + 1 = n + 1 then (1 : ℝ) else 0) = 0 := ite_eq_right (by omega)
    have hmid : (if D ≤ ((a ^ 3 : ℕ) : ℝ) then
        (if (0 : ℕ) + 1 = n + 1 then (1 : ℝ) else 0) * (δ a * Vb P δ a) else 0) = 0 := by
      rw [h0]; split_ifs <;> ring
    have hcond : (((n + 1) % 2 + 1) % 2 = 0 → ((a ^ 3 : ℕ) : ℝ) < D) ↔
        ((n + 1) % 2 = 1 → ((a ^ 3 : ℕ) : ℝ) < D) := by
      constructor <;> intro h h' <;> exact h (by omega)
    have hPsi : Psi δ P Q (D / a) ((n + 1) % 2 + 1)
        (fun c => if c + 1 + 1 = n + 1 then 1 else 0) =
        Psi δ P Q (D / a) (n % 2) (fun c => if c + 1 = n then 1 else 0) := by
      rw [Psi_mod_two, show ((n + 1) % 2 + 1) % 2 = n % 2 by omega]
      congr 1
      funext c
      simp only [Nat.add_right_cancel_iff]
    have hfa : (insert a Q).filter (fun r => r < a) = Q := by
      rw [filter_insert, ite_eq_right (lt_irrefl a), filter_true_of_mem hQ]
    have hfp : ∀ p ∈ Q, (insert a Q).filter (fun r => r < p) = Q.filter (fun r => r < p) :=
      fun p hp => by rw [filter_insert, ite_eq_right (not_lt.mpr (hQ p hp).le)]
    rw [hmid, add_zero, if_congr hcond rfl rfl, hPsi, hfa, add_comm]
    congr 1
    exact sum_congr rfl fun p hp => by rw [hfp p hp]

/-- **D2, the recursion**: for `n ⩾ 1`,
`T_{n+1}(D, z) = Σ_{p∈P, p<z, [n+1 odd ⟹ p³ < D]} δ(p)·T_n(D/p, p)`. It removes the largest
prime of the set. -/
theorem Tn_succ {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) {n : ℕ} (hn : 1 ≤ n) (D z : ℝ) :
    Tn δ P (n + 1) D z = ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < z),
      (if ((n + 1) % 2 = 1 → ((p ^ 3 : ℕ) : ℝ) < D) then δ p * Tn δ P n (D / p) p else 0) := by
  rw [Tn_eq_Psi, Psi_succ_eq_sum P _ (fun p hp => (hP p (mem_filter.mp hp).1).pos) D n hn]
  refine sum_congr rfl fun p hp => ?_
  have hpz := (mem_filter.mp hp).2
  rw [Tn_eq_Psi]
  have : (P.filter (fun p : ℕ => (p : ℝ) < z)).filter (fun r => r < p) =
      P.filter (fun r : ℕ => (r : ℝ) < p) := by
    ext r
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hr, _⟩, h⟩; exact ⟨hr, by exact_mod_cast h⟩
    · rintro ⟨hr, h⟩
      exact ⟨⟨hr, lt_trans h hpz⟩, by exact_mod_cast h⟩
  rw [this]

/-- `T₁` as a single sum: only `B = ∅` occurs. -/
theorem Tn_one (P : Finset ℕ) (D z : ℝ) :
    Tn δ P 1 D z = ∑ q ∈ P.filter (fun p : ℕ => (p : ℝ) < z),
      (if D ≤ ((q ^ 3 : ℕ) : ℝ) then δ q * Vb P δ q else 0) := by
  unfold Tn
  refine sum_congr rfl fun q _ => ?_
  rw [sum_filter, sum_eq_single_of_mem ∅ (empty_mem_powerset _)]
  · simp [rosserAdm_empty]
  · intro B _ hB
    rw [ite_eq_right fun h => hB (card_eq_zero.mp (by omega))]

theorem cube_le_iff {D q : ℝ} (hD : 0 < D) (hq : 0 ≤ q) :
    D ≤ q ^ 3 ↔ D ^ ((3 : ℝ)⁻¹) ≤ q := by
  have h := Real.rpow_inv_natCast_pow (x := D) hD.le (n := 3) (by norm_num)
  push_cast at h
  conv_lhs => rw [← h]
  exact pow_le_pow_iff_left₀ (Real.rpow_nonneg hD.le _) hq (by norm_num)

theorem cbrt_le_iff_ratio_le {D z : ℝ} (hD : 1 < D) (hz : 1 < z) :
    D ^ ((3 : ℝ)⁻¹) ≤ z ↔ Real.log D / Real.log z ≤ 3 := by
  have hlz : 0 < Real.log z := Real.log_pos hz
  rw [← cube_le_iff (by linarith) (by linarith), div_le_iff₀ hlz,
    ← Real.log_le_log_iff (by linarith) (by positivity), Real.log_pow]
  push_cast
  constructor <;> intro h <;> linarith

/-- **D2, `T₁` for `1 ⩽ s ⩽ 3`**: `T₁(D, z) = V(D^{1/3}) − V(z)` when `log D/log z ⩽ 3`. -/
theorem Tn_one_eq (P : Finset ℕ) {D z : ℝ} (hD : 1 < D) (hz : 1 < z)
    (hs : Real.log D / Real.log z ≤ 3) :
    Tn δ P 1 D z = Vb P δ (D ^ ((3 : ℝ)⁻¹)) - Vb P δ z := by
  rw [Tn_one, ← sum_delta_Vb P δ ((cbrt_le_iff_ratio_le hD hz).mpr hs), ← sum_filter,
    filter_filter]
  congr 1
  ext q
  simp only [mem_filter]
  have hc : D ≤ ((q ^ 3 : ℕ) : ℝ) ↔ D ^ ((3 : ℝ)⁻¹) ≤ (q : ℝ) := by
    push_cast; exact cube_le_iff (by linarith) (Nat.cast_nonneg q)
  rw [hc]
  tauto

/-- **D2, `T₁` for `s > 3`**: `T₁(D, z) = 0` when `log D/log z > 3`. -/
theorem Tn_one_eq_zero (P : Finset ℕ) {D z : ℝ} (hD : 1 < D) (hz : 1 < z)
    (hs : 3 < Real.log D / Real.log z) : Tn δ P 1 D z = 0 := by
  rw [Tn_one]
  refine sum_eq_zero fun q hq => ite_eq_right fun h => ?_
  have hqz := (mem_filter.mp hq).2
  have h1 : D ^ ((3 : ℝ)⁻¹) ≤ (q : ℝ) := by
    rw [← cube_le_iff (by linarith) (Nat.cast_nonneg q)]; exact_mod_cast h
  have h2 := (cbrt_le_iff_ratio_le hD hz).mp (le_trans h1 hqz.le)
  linarith

end LinearSieveMain

end PsiQ2
