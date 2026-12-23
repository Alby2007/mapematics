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

/-! ### D3: partial summation -/

section PartialSummation

variable {P : Finset ℕ} {w z K : ℝ} {Φ J : ℝ → ℝ}

/-- The one-step claim of §38.1 item 3, for `t` with `n` primes of `P` in `[t, z)`. -/
theorem partial_summation_claim (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) (hw : 1 < w)
    (hK : 1 ≤ K)
    (hdim : ∀ u, 1 < u → u ≤ z → Vb P δ u ≤ K * (Real.log z / Real.log u) * Vb P δ z)
    (hΦ : MonotoneOn Φ (Set.Icc w z))
    (hJ : ∀ a b, w ≤ a → a ≤ b → b ≤ z →
      Φ a * (Real.log z / Real.log a - Real.log z / Real.log b) ≤ J a - J b) (n : ℕ) :
    ∀ t, w ≤ t → t ≤ z → (P.filter (fun p : ℕ => t ≤ (p : ℝ) ∧ (p : ℝ) < z)).card = n →
      ∑ p ∈ P.filter (fun p : ℕ => t ≤ (p : ℝ) ∧ (p : ℝ) < z), δ p * Vb P δ p * Φ p ≤
        Vb P δ t * Φ t - K * Vb P δ z * (Real.log z / Real.log t) * Φ t +
          (K - 1) * Vb P δ z * Φ z + K * Vb P δ z * (J t - J z) := by
  have hz1 : ∀ t, w ≤ t → 1 < t := fun t ht => lt_of_lt_of_le hw ht
  have hV0 : 0 ≤ Vb P δ z := Vb_nonneg hδ z
  induction n with
  | zero =>
    intro t hwt htz hc
    have hF : P.filter (fun p : ℕ => t ≤ (p : ℝ) ∧ (p : ℝ) < z) = ∅ := card_eq_zero.mp hc
    have hVt : Vb P δ z = Vb P δ t := by rw [Vb_split P δ htz, hF, prod_empty, mul_one]
    rw [hF, sum_empty]
    have hlz : Real.log z ≠ 0 := (Real.log_pos (lt_of_lt_of_le (hz1 t hwt) htz)).ne'
    have hJt := hJ t z hwt htz le_rfl
    rw [div_self hlz] at hJt
    have hmono : Φ t ≤ Φ z := hΦ ⟨hwt, htz⟩ ⟨le_trans hwt htz, le_rfl⟩ htz
    have h1 : 0 ≤ (K - 1) * Vb P δ z * (Φ z - Φ t) :=
      mul_nonneg (mul_nonneg (by linarith) hV0) (by linarith)
    have h2 : K * Vb P δ z * (Φ t * (Real.log z / Real.log t - 1)) ≤
        K * Vb P δ z * (J t - J z) :=
      mul_le_mul_of_nonneg_left hJt (mul_nonneg (by linarith) hV0)
    rw [← hVt]
    nlinarith
  | succ n ih =>
    intro t hwt htz hc
    set F := P.filter (fun p : ℕ => t ≤ (p : ℝ) ∧ (p : ℝ) < z) with hFdef
    have hne : F.Nonempty := card_pos.mp (by omega)
    set q := F.min' hne with hqdef
    have hqF : q ∈ F := min'_mem F hne
    have hqP : q ∈ P := (mem_filter.mp hqF).1
    have htq : t ≤ (q : ℝ) := (mem_filter.mp hqF).2.1
    have hqz : (q : ℝ) < z := (mem_filter.mp hqF).2.2
    have hqmin : ∀ p ∈ F, q ≤ p := fun p hp => min'_le F p hp
    set t' := min ((q : ℝ) + 1) z with ht'def
    have ht'z : t' ≤ z := min_le_right _ _
    have hqt' : (q : ℝ) < t' := lt_min (by linarith) hqz
    have hwq : w ≤ (q : ℝ) := le_trans hwt htq
    have hwt' : w ≤ t' := le_trans hwq hqt'.le
    -- the primes in `[t', z)` are those in `[t, z)` other than `q`
    have hF' : P.filter (fun p : ℕ => t' ≤ (p : ℝ) ∧ (p : ℝ) < z) = F.erase q := by
      ext p
      simp only [mem_erase, hFdef, mem_filter]
      constructor
      · rintro ⟨hp, h1, h2⟩
        refine ⟨fun h => ?_, hp, by linarith, h2⟩
        rw [h] at h1
        linarith
      · rintro ⟨hpq, hp, h1, h2⟩
        have hle : q ≤ p := hqmin p (mem_filter.mpr ⟨hp, h1, h2⟩)
        have hlt : q + 1 ≤ p := by omega
        have : (q : ℝ) + 1 ≤ p := by exact_mod_cast hlt
        exact ⟨hp, le_trans (min_le_left _ _) this, h2⟩
    have hc' : (P.filter (fun p : ℕ => t' ≤ (p : ℝ) ∧ (p : ℝ) < z)).card = n := by
      rw [hF', card_erase_of_mem hqF]; omega
    have IH := ih t' hwt' ht'z hc'
    -- the sum splits off `q`
    have hS : ∑ p ∈ F, δ p * Vb P δ p * Φ p = δ q * Vb P δ q * Φ q +
        ∑ p ∈ P.filter (fun p : ℕ => t' ≤ (p : ℝ) ∧ (p : ℝ) < z), δ p * Vb P δ p * Φ p := by
      rw [hF']
      exact (add_sum_erase F (fun p => δ p * Vb P δ p * Φ p) hqF).symm
    -- `V(t) = V(q)` and `V(t') = (1 − δ q) V(q)`
    have hVt : Vb P δ q = Vb P δ t := by
      rw [Vb_split P δ htq]
      have : P.filter (fun p : ℕ => t ≤ (p : ℝ) ∧ (p : ℝ) < q) = ∅ := by
        refine filter_eq_empty_iff.mpr fun p hp h => ?_
        have hle := hqmin p (mem_filter.mpr ⟨hp, h.1, lt_trans h.2 hqz⟩)
        have : (q : ℝ) ≤ p := by exact_mod_cast hle
        linarith [h.2]
      rw [this, prod_empty, mul_one]
    have hVt' : Vb P δ t' = (1 - δ q) * Vb P δ q := by
      rw [Vb_split P δ hqt'.le]
      have : P.filter (fun p : ℕ => (q : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < t') = {q} := by
        ext p
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨_, h1, h2⟩
          have h3 : (p : ℝ) < q + 1 := lt_of_lt_of_le h2 (min_le_left _ _)
          have h4 : p < q + 1 := by exact_mod_cast h3
          have h5 : q ≤ p := by exact_mod_cast h1
          omega
        · rintro rfl; exact ⟨hqP, le_rfl, hqt'⟩
      rw [this, prod_singleton, mul_comm]
    -- the two applications of (J) and the dimension condition
    have hJ1 := hJ t q hwt htq hqz.le
    have hJ2 := hJ q t' hwq hqt'.le ht'z
    have hKV : 0 ≤ K * Vb P δ z := mul_nonneg (by linarith) hV0
    have hJ1' := mul_le_mul_of_nonneg_left hJ1 hKV
    have hJ2' := mul_le_mul_of_nonneg_left hJ2 hKV
    have hdq := hdim q (hz1 q hwq) hqz.le
    have hdt' := hdim t' (hz1 t' hwt') ht'z
    have hm1 : Φ t ≤ Φ q := hΦ ⟨hwt, htz⟩ ⟨hwq, hqz.le⟩ htq
    have hm2 : Φ q ≤ Φ t' := hΦ ⟨hwq, hqz.le⟩ ⟨hwt', ht'z⟩ hqt'.le
    have hp1 : 0 ≤ (K * (Real.log z / Real.log q) * Vb P δ z - Vb P δ q) * (Φ q - Φ t) :=
      mul_nonneg (by linarith) (by linarith)
    have hp2 : 0 ≤ (K * (Real.log z / Real.log t') * Vb P δ z - Vb P δ t') * (Φ t' - Φ q) :=
      mul_nonneg (by linarith) (by linarith)
    rw [hS, ← hVt]
    rw [hVt'] at IH hp2
    nlinarith

/-- **The core of D3**, for any `J` with the one-step inequality (J) of §38.1 item 3. -/
theorem partial_summation_core (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) (hw : 1 < w) (hwz : w ≤ z)
    (hK : 1 ≤ K)
    (hdim : ∀ u, 1 < u → u ≤ z → Vb P δ u ≤ K * (Real.log z / Real.log u) * Vb P δ z)
    (hΦ : MonotoneOn Φ (Set.Icc w z)) (hΦw : 0 ≤ Φ w)
    (hJ : ∀ a b, w ≤ a → a ≤ b → b ≤ z →
      Φ a * (Real.log z / Real.log a - Real.log z / Real.log b) ≤ J a - J b) :
    ∑ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), δ p * Vb P δ p * Φ p ≤
      (K - 1) * Vb P δ z * Φ z + K * Vb P δ z * (J w - J z) := by
  have h := partial_summation_claim hδ hw hK hdim hΦ hJ _ w le_rfl hwz rfl
  have hd := hdim w hw hwz
  have : Φ w * (Vb P δ w - K * (Real.log z / Real.log w) * Vb P δ z) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hΦw (by linarith)
  nlinarith

theorem continuousOn_density (z : ℝ) {a b : ℝ} (hpos : ∀ x ∈ Set.uIcc a b, 1 < x) :
    ContinuousOn (fun u => Real.log z / (u * Real.log u ^ 2)) (Set.uIcc a b) := by
  refine ContinuousOn.div continuousOn_const ?_ fun x hx => ?_
  · exact continuousOn_id.mul ((Real.continuousOn_log.mono fun x hx =>
      (by linarith [hpos x hx] : x ≠ 0)).pow 2)
  · exact mul_ne_zero (by linarith [hpos x hx]) (pow_ne_zero 2 (Real.log_pos (hpos x hx)).ne')

theorem uIcc_one_lt {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) : ∀ x ∈ Set.uIcc a b, 1 < x :=
  fun x hx => by rw [Set.uIcc_of_le hab] at hx; exact lt_of_lt_of_le ha hx.1

/-- The density `log z/(u (log u)²)` integrates to `log z/log a − log z/log b`. -/
theorem integral_density (z : ℝ) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    ∫ u in a..b, Real.log z / (u * Real.log u ^ 2) =
      Real.log z / Real.log a - Real.log z / Real.log b := by
  have hpos := uIcc_one_lt ha hab
  have hd : ∀ x ∈ Set.uIcc a b, HasDerivAt (fun v => -Real.log z * (Real.log v)⁻¹)
      (Real.log z / (x * Real.log x ^ 2)) x := by
    intro x hx
    have hx1 := hpos x hx
    have hl : Real.log x ≠ 0 := (Real.log_pos hx1).ne'
    have h := ((Real.hasDerivAt_log (by linarith : x ≠ 0)).inv hl).const_mul (-Real.log z)
    convert h using 1
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuousOn_density z hpos).intervalIntegrable)]
  ring

theorem intervalIntegrable_mul_density (hw : 1 < w) (hΦ : MonotoneOn Φ (Set.Icc w z))
    {a b : ℝ} (ha : w ≤ a) (hab : a ≤ b) (hb : b ≤ z) :
    IntervalIntegrable (fun u => Φ u * (Real.log z / (u * Real.log u ^ 2)))
      MeasureTheory.volume a b := by
  have hΦi : IntervalIntegrable Φ MeasureTheory.volume a b :=
    (hΦ.mono (by rw [Set.uIcc_of_le hab]; exact Set.Icc_subset_Icc ha hb)).intervalIntegrable
  exact hΦi.mul_continuousOn (continuousOn_density z (uIcc_one_lt (lt_of_lt_of_le hw ha) hab))

/-- The inequality (J) for `J(u) = ∫_u^z Φ(v)·log z/(v (log v)²) dv`. -/
theorem integral_J_step (hw : 1 < w) (hz : 1 < z) (hΦ : MonotoneOn Φ (Set.Icc w z))
    {a b : ℝ} (ha : w ≤ a) (hab : a ≤ b) (hb : b ≤ z) :
    Φ a * (Real.log z / Real.log a - Real.log z / Real.log b) ≤
      (∫ v in a..z, Φ v * (Real.log z / (v * Real.log v ^ 2))) -
        ∫ v in b..z, Φ v * (Real.log z / (v * Real.log v ^ 2)) := by
  have ha1 : 1 < a := lt_of_lt_of_le hw ha
  set g : ℝ → ℝ := fun v => Φ v * (Real.log z / (v * Real.log v ^ 2)) with hg
  set d : ℝ → ℝ := fun v => Φ a * (Real.log z / (v * Real.log v ^ 2)) with hd
  have hsplit : (∫ v in a..b, g v) + (∫ v in b..z, g v) = ∫ v in a..z, g v :=
    intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_mul_density hw hΦ ha hab hb)
      (intervalIntegrable_mul_density hw hΦ (le_trans ha hab) hb le_rfl)
  have hdi : ∫ v in a..b, d v =
      Φ a * (Real.log z / Real.log a - Real.log z / Real.log b) := by
    rw [hd, intervalIntegral.integral_const_mul, integral_density z ha1 hab]
  have hdint : IntervalIntegrable d MeasureTheory.volume a b :=
    (continuousOn_const.mul (continuousOn_density z (uIcc_one_lt ha1 hab))).intervalIntegrable
  have hmono : ∫ v in a..b, d v ≤ ∫ v in a..b, g v := by
    refine intervalIntegral.integral_mono_on hab hdint
      (intervalIntegrable_mul_density hw hΦ ha hab hb) fun x hx => ?_
    simp only [hd, hg]
    have hx1 : 1 < x := lt_of_lt_of_le ha1 hx.1
    have hg0 : 0 ≤ Real.log z / (x * Real.log x ^ 2) :=
      div_nonneg (Real.log_pos hz).le (mul_nonneg (by linarith) (sq_nonneg _))
    have hm : Φ a ≤ Φ x := hΦ ⟨ha, le_trans hab hb⟩ ⟨le_trans ha hx.1, le_trans hx.2 hb⟩ hx.1
    exact mul_le_mul_of_nonneg_right hm hg0
  linarith

theorem dim_le_of_lt (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) (hz : 1 < z) (hK : 1 ≤ K)
    (hdim : ∀ u, 1 < u → u < z → Vb P δ u ≤ K * (Real.log z / Real.log u) * Vb P δ z) :
    ∀ u, 1 < u → u ≤ z → Vb P δ u ≤ K * (Real.log z / Real.log u) * Vb P δ z := by
  intro u hu huz
  rcases huz.lt_or_eq with h | rfl
  · exact hdim u hu h
  · rw [div_self (Real.log_pos hz).ne', mul_one]
    nlinarith [Vb_nonneg hδ u]

/-- **D3, partial summation** (Nathanson's Lemma 9.8; [B20] Lemma 7, stated there without
proof; proof in §38.1 item 3). Let `P` be a finite set with `0 ⩽ δ < 1` on it, `1 < w ⩽ z`,
`K ⩾ 1`, and let the dimension condition `V(u) ⩽ K(log z/log u)V(z)` hold for
`1 < u < z`. For `Φ` nondecreasing on `[w, z]` with `Φ(w) ⩾ 0`,
`Σ_{p∈P, w⩽p<z} δ(p)V(p)Φ(p) ⩽ (K − 1)V(z)Φ(z) + K·V(z)·∫_w^z Φ(u)·log z/(u (log u)²) du`.
The hypothesis `Φ(w) ⩾ 0` is not in [B20]; it is needed (§38.1 item 3). -/
theorem partial_summation (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) (hw : 1 < w) (hwz : w ≤ z)
    (hK : 1 ≤ K)
    (hdim : ∀ u, 1 < u → u < z → Vb P δ u ≤ K * (Real.log z / Real.log u) * Vb P δ z)
    (hΦ : MonotoneOn Φ (Set.Icc w z)) (hΦw : 0 ≤ Φ w) :
    ∑ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z), δ p * Vb P δ p * Φ p ≤
      (K - 1) * Vb P δ z * Φ z +
        K * Vb P δ z * ∫ u in w..z, Φ u * (Real.log z / (u * Real.log u ^ 2)) := by
  have hz : 1 < z := lt_of_lt_of_le hw hwz
  have h := partial_summation_core
    (J := fun u => ∫ v in u..z, Φ v * (Real.log z / (v * Real.log v ^ 2)))
    hδ hw hwz hK (dim_le_of_lt hδ hz hK hdim) hΦ hΦw
    (fun a b ha hab hb => integral_J_step hw hz hΦ ha hab hb)
  simpa only [intervalIntegral.integral_same, sub_zero] using h

end PartialSummation

/-! ### D4: the constants `τ_n` -/

/-- `τ₁ = 3`, `τ_{n+2} = ρ·τ_{n+1} + 10·κ^n`, with `ρ = 0.9913` and `κ = 0.9607`
(§38.1 item 4). `τ₀ = 0` is not used. -/
noncomputable def tauSeq : ℕ → ℝ
  | 0 => 0
  | 1 => 3
  | n + 2 => 9913 / 10000 * tauSeq (n + 1) + 10 * (9607 / 10000) ^ n

theorem tauSeq_succ_succ (n : ℕ) :
    tauSeq (n + 2) = 9913 / 10000 * tauSeq (n + 1) + 10 * (9607 / 10000) ^ n := rfl

theorem tauSeq_nonneg : ∀ n, 0 ≤ tauSeq n
  | 0 => le_rfl
  | 1 => by norm_num [tauSeq]
  | n + 2 => by
      rw [tauSeq_succ_succ]
      have := tauSeq_nonneg (n + 1)
      positivity

theorem geom_kappa_le (N : ℕ) :
    ∑ j ∈ range N, (9607 / 10000 : ℝ) ^ j ≤ 10000 / 393 := by
  have h := geom_sum_mul (9607 / 10000 : ℝ) N
  have hp : 0 ≤ (9607 / 10000 : ℝ) ^ N := by positivity
  have hle : (9607 / 10000 : ℝ) ^ N ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

/-- **The bound on `Σ τ_n`** (§38.1 item 4): every partial sum is at most `29600`. -/
theorem sum_tauSeq_le (N : ℕ) : ∑ n ∈ range N, tauSeq n ≤ 29600 := by
  have hmono : ∀ M, ∑ n ∈ range M, tauSeq n ≤ ∑ n ∈ range (M + 1), tauSeq n := fun M => by
    rw [sum_range_succ]; linarith [tauSeq_nonneg M]
  have key : ∀ M, ∑ n ∈ range (M + 2), tauSeq n =
      3 + 9913 / 10000 * ∑ n ∈ range (M + 1), tauSeq n +
        10 * ∑ j ∈ range M, (9607 / 10000 : ℝ) ^ j := by
    intro M
    rw [sum_range_succ', sum_range_succ']
    have : ∑ j ∈ range M, tauSeq (j + 1 + 1) =
        9913 / 10000 * ∑ j ∈ range M, tauSeq (j + 1) +
          10 * ∑ j ∈ range M, (9607 / 10000 : ℝ) ^ j := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => tauSeq_succ_succ j
    rw [this, sum_range_succ' (fun n => tauSeq n) M]
    simp only [tauSeq]
    ring
  have hbound : ∀ M, ∑ n ∈ range (M + 2), tauSeq n ≤ 29600 := by
    intro M
    have h1 := key M
    have h2 := hmono (M + 1)
    have h3 := geom_kappa_le M
    nlinarith
  rcases N with _ | _ | M
  · simp
  · simp [tauSeq]
  · exact hbound M

/-! ### D4: the function `φ` -/

theorem hfn_antitone : Antitone hfn := by
  intro a b hab
  unfold hfn
  have h1 : exp (-max b 2) ≤ exp (-max a 2) := exp_le_exp.mpr (by
    have := max_le_max hab (le_refl (2 : ℝ)); linarith)
  have h2 : 3 / max b 3 ≤ 3 / max a 3 :=
    div_le_div_of_nonneg_left (by norm_num) (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
      (max_le_max hab le_rfl)
  exact mul_le_mul h1 h2 (div_nonneg (by norm_num) (le_trans (by norm_num) (le_max_right _ _)))
    (exp_pos _).le

/-- `φ(t) = f_m(t − 1) + c·h(t − 1)`; with `c = ε·τ_m·e²` this is the bound for `T_m` at
`s = t − 1` (§38.1 item 4). -/
noncomputable def phiFn (m : ℕ) (c t : ℝ) : ℝ := fn m (t - 1) + c * hfn (t - 1)

theorem phiFn_nonneg {m : ℕ} (hm : 1 ≤ m) {c t : ℝ} (hc : 0 ≤ c) (ht : 1 < t) :
    0 ≤ phiFn m c t :=
  add_nonneg (fn_nonneg hm (by linarith)) (mul_nonneg hc (hfn_nonneg _))

theorem phiFn_antitoneOn {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c) :
    AntitoneOn (phiFn m c) (Set.Ioi 1) := by
  intro a ha b hb hab
  unfold phiFn
  have h1 : fn m (b - 1) ≤ fn m (a - 1) :=
    fn_antitoneOn hm (show (0 : ℝ) < a - 1 by linarith [Set.mem_Ioi.mp ha])
      (show (0 : ℝ) < b - 1 by linarith [Set.mem_Ioi.mp hb]) (show a - 1 ≤ b - 1 by linarith)
  have h2 : hfn (b - 1) ≤ hfn (a - 1) := hfn_antitone (by linarith)
  have := mul_le_mul_of_nonneg_left h2 hc
  linarith

theorem phiFn_intervalIntegrable {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c) {a b : ℝ}
    (ha : 1 < a) (hab : a ≤ b) : IntervalIntegrable (phiFn m c) MeasureTheory.volume a b :=
  ((phiFn_antitoneOn hm hc).mono fun x hx => by
    rw [Set.uIcc_of_le hab] at hx; exact lt_of_lt_of_le ha hx.1).intervalIntegrable

/-- `∫_a^b f_{n+1}(t − 1) dt ⩽ a·f_{n+2}(a)` for `c_{n+2} ⩽ a ⩽ b`. -/
theorem integral_fn_sub_one_le (n : ℕ) {a b : ℝ} (ha : cLow (n + 2) ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, fn (n + 1) (t - 1) ≤ a * fn (n + 2) a := by
  have h := fnGood (n + 1) (by omega)
  have ha2 : 2 ≤ a := le_trans (two_le_cLow _) ha
  have hcongr : ∫ t in a..b, fn (n + 1) (t - 1) = ∫ t in a..b, gClamp n t := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hab] at ht
    simp only [gClamp, max_eq_left (le_trans ha2 ht.1)]
  have hJ : a * fn (n + 2) a = Jfn n a := by
    rw [fn_two_add_eq, max_eq_left ha]
    field_simp
  rw [hcongr, hJ, ← setIntegral_gClamp h, intervalIntegral.integral_of_le hab]
  exact MeasureTheory.setIntegral_mono_set (gClamp_integrableOn h a)
    (Filter.Eventually.of_forall fun t => gClamp_nonneg h t)
    (Filter.Eventually.of_forall fun t (ht : t ∈ Set.Ioc a b) => Set.Ioc_subset_Ioi_self ht)

/-- `∫_a^b h(t − 1) dt ⩽ H(a)`. -/
theorem integral_hfn_sub_one_le {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, hfn (t - 1) ≤ Hfn a := by
  rw [intervalIntegral.integral_comp_sub_right (fun u => hfn u), Hfn,
    intervalIntegral.integral_of_le (by linarith)]
  exact MeasureTheory.setIntegral_mono_set (integrableOn_hfn _)
    (Filter.Eventually.of_forall fun u => hfn_nonneg u)
    (Filter.Eventually.of_forall fun u (hu : u ∈ Set.Ioc _ _) => Set.Ioc_subset_Ioi_self hu)

/-- `∫_a^b φ ⩽ a·f_{n+2}(a) + c·H(a)` for `c_{n+2} ⩽ a ⩽ b` (the recursion of Brief 78 and the
definition of `H`). -/
theorem integral_phiFn_le (n : ℕ) {c : ℝ} (hc : 0 ≤ c) {a b : ℝ} (ha : cLow (n + 2) ≤ a)
    (hab : a ≤ b) :
    ∫ t in a..b, phiFn (n + 1) c t ≤ a * fn (n + 2) a + c * Hfn a := by
  have ha1 : 1 < a := lt_of_lt_of_le (by norm_num) (le_trans (two_le_cLow _) ha)
  have hi1 : IntervalIntegrable (fun t => fn (n + 1) (t - 1)) MeasureTheory.volume a b :=
    AntitoneOn.intervalIntegrable fun x hx y hy hxy => by
      rw [Set.uIcc_of_le hab] at hx hy
      exact fn_antitoneOn (n := n + 1) (by omega) (show (0 : ℝ) < x - 1 by linarith [hx.1])
        (show (0 : ℝ) < y - 1 by linarith [hy.1]) (show x - 1 ≤ y - 1 by linarith)
  have hi2 : IntervalIntegrable (fun t => c * hfn (t - 1)) MeasureTheory.volume a b :=
    (continuous_const.mul (hfn_continuous.comp (continuous_id.sub continuous_const))).intervalIntegrable _ _
  have hsplit : ∫ t in a..b, phiFn (n + 1) c t =
      (∫ t in a..b, fn (n + 1) (t - 1)) + c * ∫ t in a..b, hfn (t - 1) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
    rfl
  rw [hsplit]
  have h1 := integral_fn_sub_one_le n ha hab
  have h2 := mul_le_mul_of_nonneg_left (integral_hfn_sub_one_le (a := a) hab) hc
  linarith

/-! ### D4: range checks and the recursion bound -/

/-- `λ(u) = log D/log u` is nonincreasing on `(1, ∞)`. -/
theorem ratio_antitone {D a b : ℝ} (hD : 1 < D) (ha : 1 < a) (hab : a ≤ b) :
    Real.log D / Real.log b ≤ Real.log D / Real.log a :=
  div_le_div_of_nonneg_left (Real.log_pos hD).le (Real.log_pos ha)
    (Real.log_le_log (by linarith) hab)

theorem log_div_ratio {D p : ℝ} (hD : 0 < D) (hp : 1 < p) :
    Real.log (D / p) / Real.log p = Real.log D / Real.log p - 1 := by
  have hl : Real.log p ≠ 0 := (Real.log_pos hp).ne'
  rw [Real.log_div hD.ne' (by linarith)]
  field_simp

/-- The range check for even `n = m + 1` (`m` odd): `s_p ⩾ 1` when `p < z'` and
`log D/log z' ⩾ 2`. -/
theorem range_even {D z' : ℝ} (hD : 1 < D) {p : ℕ} (hp : 2 ≤ p) (hpz : (p : ℝ) < z')
    (hs : 2 ≤ Real.log D / Real.log z') {m : ℕ} (hm : m % 2 = 1) :
    thr m ≤ Real.log D / Real.log p - 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have h := ratio_antitone hD hp1 hpz.le
  simp only [thr, hm, ite_true]
  linarith

/-- The range check for odd `n = m + 1` (`m` even): `s_p ⩾ 2` when `p³ < D`. -/
theorem range_odd {D : ℝ} {p : ℕ} (hp : 2 ≤ p) (hp3 : ((p ^ 3 : ℕ) : ℝ) < D)
    {m : ℕ} (hm : m % 2 = 0) :
    thr m ≤ Real.log D / Real.log p - 1 := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hlp : 0 < Real.log p := Real.log_pos hp1
  have h3 : 3 * Real.log p < Real.log D := by
    have := Real.log_lt_log (by positivity) hp3
    push_cast at this
    rw [Real.log_pow] at this
    push_cast at this
    linarith
  have : 3 ≤ Real.log D / Real.log p := by rw [le_div_iff₀ hlp]; linarith
  simp only [thr, show m % 2 ≠ 1 by omega, ite_false]
  linarith

variable {P : Finset ℕ}

/-- **The recursion bound**: with the induction hypothesis for `T_m` in the form
`T_m(D, z) ⩽ V(z)(f_m(s) + c·h(s))`, D2 gives
`T_{m+1}(D, z') ⩽ Σ_{p<z', [m+1 odd ⟹ p³<D]} δ(p)V(p)φ(log D/log p)`. -/
theorem Tn_succ_le (hP : ∀ p ∈ P, p.Prime) (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) {m : ℕ}
    {c : ℝ}
    (IH : ∀ D z : ℝ, 1 < D → 1 < z → thr m ≤ Real.log D / Real.log z →
      Tn δ P m D z ≤ Vb P δ z * (fn m (Real.log D / Real.log z) +
        c * hfn (Real.log D / Real.log z)))
    (hm : 1 ≤ m) {D z' : ℝ} (hD : 1 < D)
    (hrange : ∀ p ∈ P, (p : ℝ) < z' → ((m + 1) % 2 = 1 → ((p ^ 3 : ℕ) : ℝ) < D) →
      thr m ≤ Real.log D / Real.log p - 1) :
    Tn δ P (m + 1) D z' ≤
      ∑ p ∈ (P.filter (fun p : ℕ => (p : ℝ) < z')).filter
          (fun p : ℕ => (m + 1) % 2 = 1 → ((p ^ 3 : ℕ) : ℝ) < D),
        δ p * Vb P δ p * phiFn m c (Real.log D / Real.log p) := by
  rw [Tn_succ hP hm D z',
    Finset.sum_filter (fun p : ℕ => (m + 1) % 2 = 1 → ((p ^ 3 : ℕ) : ℝ) < D)]
  apply Finset.sum_le_sum
  intro p hp
  have hpP := (mem_filter.mp hp).1
  have hpz := (mem_filter.mp hp).2
  by_cases hc : (m + 1) % 2 = 1 → ((p ^ 3 : ℕ) : ℝ) < D
  · rw [ite_eq_left hc, ite_eq_left hc]
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (hP p hpP).one_lt
    have hr := hrange p hpP hpz hc
    have hr2 : 2 ≤ Real.log D / Real.log p := by linarith [one_le_thr m]
    have hDp : 1 < D / p := by
      have hlp := Real.log_pos hp1
      have : Real.log p < Real.log D := by
        rw [le_div_iff₀ hlp] at hr2; linarith
      rw [lt_div_iff₀ (by linarith)]
      simpa using (Real.log_lt_log_iff (by linarith) (by linarith)).mp this
    have hratio := log_div_ratio (by linarith : (0 : ℝ) < D) hp1
    have hT := IH (D / p) p hDp hp1 (by rw [hratio]; exact hr)
    rw [hratio] at hT
    have hδp := (hδ p hpP).1
    calc δ p * Tn δ P m (D / p) p
        ≤ δ p * (Vb P δ p * (fn m (Real.log D / Real.log p - 1) +
            c * hfn (Real.log D / Real.log p - 1))) := mul_le_mul_of_nonneg_left hT hδp
      _ = δ p * Vb P δ p * phiFn m c (Real.log D / Real.log p) := by unfold phiFn; ring
  · rw [ite_eq_right hc, ite_eq_right hc]

/-! ### D4: the bound (★) -/

/-- **(★)** (§38.1 item 4): at a scale `z'` with `s' = log D/log z' ⩾ c_{n+2}`,
`Σ_{p<z'} δ(p)V(p)φ(log D/log p) ⩽ V(z')(ε·φ(s') + (1 + ε)(f_{n+2}(s') + c·H(s')/s'))`,
by D3 with `w = 2` and `J(u) = (1/s')∫_{s'}^{log D/log u} φ`. -/
theorem star_bound (hP : ∀ p ∈ P, p.Prime) (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) {ε : ℝ}
    (hε0 : 0 ≤ ε)
    (hdim : ∀ u v, 1 < u → u ≤ v → Vb P δ u ≤ (1 + ε) * (Real.log v / Real.log u) * Vb P δ v)
    (n : ℕ) {c : ℝ} (hc : 0 ≤ c) {D z' : ℝ} (hD : 1 < D) (hz' : 1 < z')
    (hs' : cLow (n + 2) ≤ Real.log D / Real.log z') :
    ∑ p ∈ P.filter (fun p : ℕ => (p : ℝ) < z'),
        δ p * Vb P δ p * phiFn (n + 1) c (Real.log D / Real.log p) ≤
      Vb P δ z' * (ε * phiFn (n + 1) c (Real.log D / Real.log z') +
        (1 + ε) * (fn (n + 2) (Real.log D / Real.log z') +
          c * Hfn (Real.log D / Real.log z') / (Real.log D / Real.log z'))) := by
  set s' := Real.log D / Real.log z' with hs'def
  have hs2 : 2 ≤ s' := le_trans (two_le_cLow _) hs'
  have hs0 : 0 < s' := by linarith
  have hlD : 0 < Real.log D := Real.log_pos hD
  have hlz : 0 < Real.log z' := Real.log_pos hz'
  have hV0 := Vb_nonneg hδ z'
  have hrhs : 0 ≤ ε * phiFn (n + 1) c s' + (1 + ε) * (fn (n + 2) s' + c * Hfn s' / s') := by
    have h1 := phiFn_nonneg (m := n + 1) (by omega) hc (by linarith : (1 : ℝ) < s')
    have h2 := fn_nonneg (n := n + 2) (by omega) hs0
    have h3 : 0 ≤ c * Hfn s' / s' := div_nonneg (mul_nonneg hc (Hfn_nonneg _)) hs0.le
    positivity
  rcases le_or_gt z' 2 with hz2 | hz2
  · have hemp : P.filter (fun p : ℕ => (p : ℝ) < z') = ∅ := by
      refine filter_eq_empty_iff.mpr fun p hp h => ?_
      have : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
      linarith
    rw [hemp, sum_empty]
    exact mul_nonneg hV0 hrhs
  -- the filter is `[2, z')`
  have hfil : P.filter (fun p : ℕ => (p : ℝ) < z') =
      P.filter (fun p : ℕ => (2 : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) < z') := by
    refine filter_congr fun p hp => ?_
    have : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    tauto
  rw [hfil]
  set φ := phiFn (n + 1) c with hφ
  have hanti := phiFn_antitoneOn (m := n + 1) (by omega) hc
  have hlam : ∀ u, 2 ≤ u → u ≤ z' → s' ≤ Real.log D / Real.log u := fun u hu huz =>
    ratio_antitone hD (by linarith) huz
  have hdim' : ∀ u, 1 < u → u ≤ z' →
      Vb P δ u ≤ (1 + ε) * (Real.log z' / Real.log u) * Vb P δ z' :=
    fun u hu huz => hdim u z' hu huz
  have hΦ : MonotoneOn (fun u => φ (Real.log D / Real.log u)) (Set.Icc 2 z') := by
    intro a ha b hb hab
    have hla := hlam a ha.1 ha.2
    have hlb := hlam b hb.1 hb.2
    exact hanti (show (1 : ℝ) < Real.log D / Real.log b by linarith)
      (show (1 : ℝ) < Real.log D / Real.log a by linarith)
      (ratio_antitone hD (by linarith [ha.1]) hab)
  have hΦ2 : 0 ≤ φ (Real.log D / Real.log 2) :=
    phiFn_nonneg (m := n + 1) (by omega) hc (by linarith [hlam 2 le_rfl hz2.le])
  have hJ : ∀ a b, 2 ≤ a → a ≤ b → b ≤ z' →
      φ (Real.log D / Real.log a) * (Real.log z' / Real.log a - Real.log z' / Real.log b) ≤
        (1 / s') * (∫ t in s'..(Real.log D / Real.log a), φ t) -
          (1 / s') * ∫ t in s'..(Real.log D / Real.log b), φ t := by
    intro a b ha hab hb
    have hla := hlam a ha (le_trans hab hb)
    have hlb := hlam b (le_trans ha hab) hb
    have hba : Real.log D / Real.log b ≤ Real.log D / Real.log a :=
      ratio_antitone hD (by linarith) hab
    have hla0 : 0 < Real.log a := Real.log_pos (by linarith)
    have hlb0 : 0 < Real.log b := Real.log_pos (by linarith)
    have hL : Real.log z' / Real.log a - Real.log z' / Real.log b =
        (Real.log D / Real.log a - Real.log D / Real.log b) / s' := by
      rw [hs'def]; field_simp
    have hsub : (∫ t in s'..(Real.log D / Real.log a), φ t) -
        ∫ t in s'..(Real.log D / Real.log b), φ t =
        ∫ t in (Real.log D / Real.log b)..(Real.log D / Real.log a), φ t :=
      intervalIntegral.integral_interval_sub_left
        (phiFn_intervalIntegrable (by omega) hc (by linarith) hla)
        (phiFn_intervalIntegrable (by omega) hc (by linarith) hlb)
    have hmono : (Real.log D / Real.log a - Real.log D / Real.log b) *
        φ (Real.log D / Real.log a) ≤
        ∫ t in (Real.log D / Real.log b)..(Real.log D / Real.log a), φ t := by
      have := intervalIntegral.integral_mono_on hba intervalIntegrable_const
        (phiFn_intervalIntegrable (by omega) hc (by linarith) hba)
        (fun t ht => hanti (show (1 : ℝ) < t by linarith [ht.1])
          (show (1 : ℝ) < Real.log D / Real.log a by linarith) ht.2)
      rwa [intervalIntegral.integral_const, smul_eq_mul] at this
    rw [← mul_sub, hsub, hL]
    calc φ (Real.log D / Real.log a) *
          ((Real.log D / Real.log a - Real.log D / Real.log b) / s')
        = (1 / s') * ((Real.log D / Real.log a - Real.log D / Real.log b) *
            φ (Real.log D / Real.log a)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmono (by positivity)
  have h := partial_summation_core
    (J := fun u => (1 / s') * ∫ t in s'..(Real.log D / Real.log u), φ t)
    hδ (by norm_num : (1 : ℝ) < 2) hz2.le (by linarith : (1 : ℝ) ≤ 1 + ε) hdim' hΦ hΦ2 hJ
  simp only [← hs'def, intervalIntegral.integral_same, mul_zero, sub_zero,
    show 1 + ε - 1 = ε by ring] at h
  have hint := integral_phiFn_le n hc hs' (hlam 2 le_rfl hz2.le)
  have hJ2 : (1 / s') * ∫ t in s'..(Real.log D / Real.log 2), φ t ≤
      fn (n + 2) s' + c * Hfn s' / s' := by
    rw [one_div, inv_mul_le_iff₀ hs0]
    have : s' * (fn (n + 2) s' + c * Hfn s' / s') = s' * fn (n + 2) s' + c * Hfn s' := by
      field_simp
    rw [this]; exact hint
  have hfin := mul_le_mul_of_nonneg_left hJ2 (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + ε) hV0)
  nlinarith

/-! ### D4: the two closing inequalities (real algebra) -/

/-- **Case (a)** of §38.1 item 4, as an inequality between reals: with `k = κ^{m−1}`,
`E = e²` and the four bounds B4–B6, the right side of (★) is at most
`f_n(s) + ε(ρτ + 10k)e²h(s)`. -/
theorem caseA_alg {ε τ k E h h1 H fm fs s : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 150)
    (hτ : 0 ≤ τ) (hk : 0 ≤ k) (hE : 0 ≤ E) (hh : 0 ≤ h) (hs : 0 < s)
    (hfm : fm ≤ 2 * E * k * h1) (hh1 : h1 ≤ 4 * exp 1 / 3 * h)
    (hH : H ≤ 9607 / 10000 * s * h) (hfs : fs ≤ 2 * E * (k * (9607 / 10000)) * h) :
    ε * (fm + ε * τ * E * h1) + (1 + ε) * (fs + ε * τ * E * H / s) ≤
      fs + ε * (9913 / 10000 * τ + 10 * k) * E * h := by
  have e1 := Real.exp_one_lt_d9
  have e0 := Real.exp_pos 1
  set A := 4 * exp 1 / 3 with hAdef
  have hA : A ≤ 4 * 2.7182818286 / 3 := by rw [hAdef]; linarith
  have hA0 : 0 ≤ A := by positivity
  have t1 : fm ≤ 2 * E * k * (A * h) :=
    hfm.trans (mul_le_mul_of_nonneg_left hh1 (by positivity))
  have t3 : H / s ≤ 9607 / 10000 * h := by rw [div_le_iff₀ hs]; linarith
  rw [mul_div_assoc]
  have b1 : ε * fm ≤ ε * (2 * E * k * (A * h)) := mul_le_mul_of_nonneg_left t1 hε0
  have b2 : ε * (ε * τ * E * h1) ≤ ε * (ε * τ * E * (A * h)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh1 (by positivity)) hε0
  have b3 : (1 + ε) * (ε * τ * E * (H / s)) ≤ (1 + ε) * (ε * τ * E * (9607 / 10000 * h)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t3 (by positivity)) (by linarith)
  have b4 : ε * fs ≤ ε * (2 * E * (k * (9607 / 10000)) * h) := mul_le_mul_of_nonneg_left hfs hε0
  have c1 : k * A ≤ k * (4 * 2.7182818286 / 3) := mul_le_mul_of_nonneg_left hA hk
  have c2 : ε * (τ * (A + 9607 / 10000)) ≤ 1 / 150 * (τ * (A + 9607 / 10000)) :=
    mul_le_mul_of_nonneg_right hε (by positivity)
  have c3 : τ * A ≤ τ * (4 * 2.7182818286 / 3) := mul_le_mul_of_nonneg_left hA hτ
  have hcoef : 2 * k * A + ε * τ * A + 2 * k * (9607 / 10000) + (1 + ε) * τ * (9607 / 10000) ≤
      9913 / 10000 * τ + 10 * k := by nlinarith
  have hX : 0 ≤ ε * E * h := by positivity
  have hfin := mul_le_mul_of_nonneg_left hcoef hX
  nlinarith

/-- **Case (b)** of §38.1 item 4 (odd `n ⩾ 3`, `1 ⩽ s ⩽ 3`), as an inequality between reals:
(★) at `z₃ = D^{1/3}` (where `s' = 3`), times the factor `(1 + ε)(3/s)` from the dimension
condition, is at most `f_n(s) + ε(ρτ + 10k)e²h(s)`. -/
theorem caseB_alg {ε τ k E h h2 H3 fm fn3 fs s : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 150)
    (hτ : 0 ≤ τ) (hk : 0 ≤ k) (hE : 0 ≤ E) (hh : 0 ≤ h) (hs1 : 1 ≤ s)
    (hfm : fm ≤ 2 * E * k * h2) (hh2s : h2 ≤ s * h) (hH3 : H3 ≤ 9214 / 10000 * s * h)
    (hfn3 : 3 * fn3 = s * fs) (hfs : fs ≤ 2 * E * (k * (9607 / 10000)) * h) :
    (1 + ε) * (3 / s) * (ε * (fm + ε * τ * E * h2) + (1 + ε) * (fn3 + ε * τ * E * H3 / 3)) ≤
      fs + ε * (9913 / 10000 * τ + 10 * k) * E * h := by
  set u := 3 / s with hudef
  have hs0 : 0 < s := by linarith
  have hu0 : 0 ≤ u := by positivity
  have hu : u * s = 3 := by rw [hudef]; field_simp
  have key2 : u * h2 ≤ 3 * h := by
    have h1 := mul_le_mul_of_nonneg_left hh2s hu0
    have h2 : u * (s * h) = 3 * h := by rw [← mul_assoc, hu]
    linarith
  have key1 : u * fm ≤ 2 * E * k * (3 * h) := by
    have h1 := mul_le_mul_of_nonneg_left hfm hu0
    have h2 := mul_le_mul_of_nonneg_left key2 (by positivity : (0 : ℝ) ≤ 2 * E * k)
    linarith
  have key3 : u * H3 ≤ 3 * (9214 / 10000) * h := by
    have h1 := mul_le_mul_of_nonneg_left hH3 hu0
    have h2 : u * (9214 / 10000 * s * h) = 9214 / 10000 * (u * s) * h := by ring
    rw [hu] at h2
    linarith
  have key4 : u * fn3 = fs := by
    have h1 : u * (3 * fn3) = u * (s * fs) := by rw [hfn3]
    have h2 : u * (s * fs) = 3 * fs := by rw [← mul_assoc, hu]
    linarith
  have hexp : (1 + ε) * u * (ε * (fm + ε * τ * E * h2) + (1 + ε) * (fn3 + ε * τ * E * H3 / 3)) =
      (1 + ε) * ε * (u * fm) + (1 + ε) * (ε * ε * τ * E) * (u * h2) + (1 + ε) ^ 2 * (u * fn3) +
        (1 + ε) ^ 2 * (ε * τ * E) * (u * H3) / 3 := by ring
  rw [hexp, key4]
  have b1 := mul_le_mul_of_nonneg_left key1 (by positivity : (0 : ℝ) ≤ (1 + ε) * ε)
  have b2 := mul_le_mul_of_nonneg_left key2 (by positivity : (0 : ℝ) ≤ (1 + ε) * (ε * ε * τ * E))
  have b3 := mul_le_mul_of_nonneg_left hfs (by positivity : (0 : ℝ) ≤ 2 * ε + ε ^ 2)
  have b4 := mul_le_mul_of_nonneg_left key3 (by positivity : (0 : ℝ) ≤ (1 + ε) ^ 2 * (ε * τ * E))
  have hε2 : ε * ε ≤ ε * (1 / 150) := mul_le_mul_of_nonneg_left hε hε0
  have c1 : ε * k ≤ 1 / 150 * k := mul_le_mul_of_nonneg_right hε hk
  have c2 : ε * τ ≤ 1 / 150 * τ := mul_le_mul_of_nonneg_right hε hτ
  have c3 : ε * ε * τ ≤ ε * (1 / 150) * τ := mul_le_mul_of_nonneg_right hε2 hτ
  have c4 : ε * k * (9607 / 10000) ≤ 1 / 150 * k * (9607 / 10000) :=
    mul_le_mul_of_nonneg_right c1 (by norm_num)
  have hcoef : 6 * (1 + ε) * k + 3 * (1 + ε) * ε * τ + 2 * (2 + ε) * k * (9607 / 10000) +
      (1 + ε) ^ 2 * τ * (9214 / 10000) ≤ 9913 / 10000 * τ + 10 * k := by
    have e : (1 + ε) ^ 2 * τ * (9214 / 10000) =
        τ * (9214 / 10000) + 2 * (ε * τ) * (9214 / 10000) + (ε * ε * τ) * (9214 / 10000) := by
      ring
    rw [e]
    linarith
  have hX : 0 ≤ ε * E * h := by positivity
  have hfin := mul_le_mul_of_nonneg_left hcoef hX
  have e2 : (1 + ε) ^ 2 * fs = fs + (2 * ε + ε ^ 2) * fs := by ring
  rw [e2]
  linarith

/-! ### D4: the case `n = 1` and the induction -/

theorem one_lt_cbrt {D : ℝ} (hD : 1 < D) : 1 < D ^ ((3 : ℝ)⁻¹) :=
  Real.one_lt_rpow hD (by norm_num)

theorem log_cbrt {D : ℝ} (hD : 0 < D) : Real.log (D ^ ((3 : ℝ)⁻¹)) = Real.log D / 3 := by
  rw [Real.log_rpow hD]; ring

theorem ratio_cbrt {D : ℝ} (hD : 1 < D) : Real.log D / Real.log (D ^ ((3 : ℝ)⁻¹)) = 3 := by
  rw [log_cbrt (by linarith)]
  have := Real.log_pos hD
  field_simp

theorem ratio_z_cbrt {D z : ℝ} (hD : 1 < D) (hz : 1 < z) :
    Real.log z / Real.log (D ^ ((3 : ℝ)⁻¹)) = 3 / (Real.log D / Real.log z) := by
  rw [log_cbrt (by linarith)]
  have := Real.log_pos hD
  have := Real.log_pos hz
  field_simp

theorem inv_le_exp_two_mul_hfn {s : ℝ} (h1 : 1 ≤ s) (h3 : s ≤ 3) : 1 / s ≤ exp 2 * hfn s := by
  have h := exp_neg_two_le_mul_hfn h1 h3
  have he : exp 2 * exp (-2) = 1 := by rw [← Real.exp_add]; norm_num
  rw [div_le_iff₀ (by linarith)]
  have : 0 < exp 2 := Real.exp_pos 2
  nlinarith

theorem cube_lt_of_lt {D z : ℝ} (hD1 : 1 < D) (hz : 1 < z) (hs : 3 ≤ Real.log D / Real.log z)
    {p : ℕ} (hp : 1 ≤ p) (hpz : (p : ℝ) < z) : ((p ^ 3 : ℕ) : ℝ) < D := by
  have hlz := Real.log_pos hz
  have hD : 3 * Real.log z ≤ Real.log D := by rw [le_div_iff₀ hlz] at hs; linarith
  have hD0 : 0 < D := by linarith
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h3 : (p : ℝ) ^ 3 < z ^ 3 := by
    exact pow_lt_pow_left₀ hpz (by linarith) (by norm_num)
  have hz3 : z ^ 3 ≤ D := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < z ^ 3), ← Real.exp_log hD0, Real.log_pow]
    exact Real.exp_le_exp.mpr (by push_cast; linarith)
  push_cast
  linarith

/-- **D4, the case `n = 1`** ([BJS] p. 11): `T₁(D, z) ⩽ V(z)(f₁(s) + 3εe²h(s))` for `s ⩾ 1`. -/
theorem Tn_one_le (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hdim : ∀ u v, 1 < u → u ≤ v → Vb P δ u ≤ (1 + ε) * (Real.log v / Real.log u) * Vb P δ v)
    {D z : ℝ} (hD : 1 < D) (hz : 1 < z) (hs : 1 ≤ Real.log D / Real.log z) :
    Tn δ P 1 D z ≤ Vb P δ z * (fn 1 (Real.log D / Real.log z) +
      ε * tauSeq 1 * exp 2 * hfn (Real.log D / Real.log z)) := by
  set s := Real.log D / Real.log z with hsdef
  have hV0 := Vb_nonneg hδ z
  have hrhs : 0 ≤ fn 1 s + ε * tauSeq 1 * exp 2 * hfn s := by
    have := fn_nonneg (n := 1) le_rfl (by linarith : (0 : ℝ) < s)
    have : 0 ≤ tauSeq 1 := tauSeq_nonneg 1
    have := hfn_nonneg s
    positivity
  rcases le_or_gt s 3 with hs3 | hs3
  · rw [Tn_one_eq P hD hz hs3]
    have hz3 := one_lt_cbrt hD
    have hle : D ^ ((3 : ℝ)⁻¹) ≤ z := (cbrt_le_iff_ratio_le hD hz).mpr hs3
    have hd := hdim _ z hz3 hle
    rw [ratio_z_cbrt hD hz, ← hsdef] at hd
    have hf1 : fn 1 s = (3 - s) / s := by
      show max (3 - s) 0 / s = (3 - s) / s
      rw [max_eq_left (by linarith)]
    have hinv := inv_le_exp_two_mul_hfn hs hs3
    rw [hf1, show tauSeq 1 = 3 by rfl]
    have hs0 : 0 < s := by linarith
    have key : (1 + ε) * (3 / s) * Vb P δ z - Vb P δ z =
        Vb P δ z * ((3 - s) / s + 3 * ε * (1 / s)) := by field_simp; ring
    have hb := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ Vb P δ z * (3 * ε))
    linarith
  · rw [Tn_one_eq_zero P hD hz hs3]
    exact mul_nonneg hV0 hrhs

theorem cLow_of_even {k : ℕ} (hk : k % 2 = 0) : cLow (k + 2) = 2 := by
  unfold cLow; exact ite_eq_right (by omega)

theorem cLow_of_odd {k : ℕ} (hk : k % 2 = 1) : cLow (k + 2) = 3 := by
  unfold cLow; exact ite_eq_left (by omega)

theorem thr_of_odd {m : ℕ} (hm : m % 2 = 1) : thr m = 1 := by
  unfold thr; exact ite_eq_left hm

theorem thr_of_even {m : ℕ} (hm : m % 2 = 0) : thr m = 2 := by
  unfold thr; exact ite_eq_right (by omega)

/-- The decay B6 in the form used by D4: `f_{k+1}(t) ⩽ 2e²κ^k h(t)` for `t ⩾ thr(k+1)`. -/
theorem fn_succ_le {k : ℕ} {t : ℝ} (ht : thr (k + 1) ≤ t) :
    fn (k + 1) t ≤ 2 * exp 2 * (9607 / 10000) ^ k * hfn t := by
  have := fn_decay (k + 1) (by omega) t ht
  simpa using this

theorem fn_succ_succ_le {k : ℕ} {t : ℝ} (ht : thr (k + 2) ≤ t) :
    fn (k + 2) t ≤ 2 * exp 2 * ((9607 / 10000) ^ k * (9607 / 10000)) * hfn t := by
  have := fn_decay (k + 2) (by omega) t ht
  rw [show k + 2 - 1 = k + 1 by omega, pow_succ] at this
  exact this

/-- **D4** (§38.1 item 4; the structure of [BJS] Lemma 11, with the single ratio
`ρ = 0.9913`). Let `P` be a finite set of primes with `0 ⩽ δ < 1` on it, and let the
`(1 + ε)` dimension condition `V(u) ⩽ (1 + ε)(log v/log u)V(v)` hold for all `1 < u ⩽ v`,
with `0 ⩽ ε ⩽ 1/150`. Then for every `n ⩾ 1` and all `D, z > 1` with
`s = log D/log z ⩾ thr(n)` (`1` for odd, `2` for even `n`),
`T_n(D, z) ⩽ V(z)(f_n(s) + ε·τ_n·e²·h(s))`. -/
theorem Tn_le (hP : ∀ p ∈ P, p.Prime) (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 150)
    (hdim : ∀ u v, 1 < u → u ≤ v → Vb P δ u ≤ (1 + ε) * (Real.log v / Real.log u) * Vb P δ v) :
    ∀ n : ℕ, 1 ≤ n → ∀ D z : ℝ, 1 < D → 1 < z → thr n ≤ Real.log D / Real.log z →
      Tn δ P n D z ≤ Vb P δ z * (fn n (Real.log D / Real.log z) +
        ε * tauSeq n * exp 2 * hfn (Real.log D / Real.log z)) := by
  suffices H : ∀ k : ℕ, ∀ D z : ℝ, 1 < D → 1 < z → thr (k + 1) ≤ Real.log D / Real.log z →
      Tn δ P (k + 1) D z ≤ Vb P δ z * (fn (k + 1) (Real.log D / Real.log z) +
        ε * tauSeq (k + 1) * exp 2 * hfn (Real.log D / Real.log z)) by
    intro n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    exact H k
  intro k
  induction k with
  | zero =>
    intro D z hD hz hs
    exact Tn_one_le hδ hε0 hdim hD hz (by simpa [thr] using hs)
  | succ k ih =>
    intro D z hD hz hs
    set s := Real.log D / Real.log z with hsdef
    set τ := tauSeq (k + 1) with hτdef
    set c := ε * τ * exp 2 with hcdef
    have hτ0 : 0 ≤ τ := tauSeq_nonneg _
    have hc0 : 0 ≤ c := by positivity
    have hE0 : 0 ≤ exp 2 := (Real.exp_pos 2).le
    have hV0 := Vb_nonneg hδ z
    have hk0 : (0 : ℝ) ≤ (9607 / 10000) ^ k := by positivity
    have hgoal : fn (k + 2) s + ε * tauSeq (k + 1 + 1) * exp 2 * hfn s =
        fn (k + 2) s + ε * (9913 / 10000 * τ + 10 * (9607 / 10000) ^ k) * exp 2 * hfn s := by
      rw [tauSeq_succ_succ]
    show Tn δ P (k + 1 + 1) D z ≤ Vb P δ z * (fn (k + 2) s + ε * tauSeq (k + 1 + 1) * exp 2 * hfn s)
    rw [hgoal]
    have hlz := Real.log_pos hz
    have hP2 : ∀ p ∈ P, 2 ≤ p := fun p hp => (hP p hp).two_le
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · -- `n = k + 2` even: case (a) at `z`
      have hs2 : 2 ≤ s := by rwa [thr_of_even (by omega : (k + 1 + 1) % 2 = 0)] at hs
      have hR := Tn_succ_le hP hδ (m := k + 1) (c := c) ih (by omega) (z' := z) hD
        (fun p hp hpz _ => range_even hD (hP2 p hp) hpz hs2 (by omega))
      rw [filter_true_of_mem (fun p _ (h : (k + 1 + 1) % 2 = 1) => absurd h (by omega))] at hR
      have hst := star_bound hP hδ hε0 hdim k hc0 hD hz (by rw [cLow_of_even hk]; exact hs2)
      have halg := caseA_alg (τ := τ) (E := exp 2) (fm := fn (k + 1) (s - 1))
        (h1 := hfn (s - 1)) (H := Hfn s) (fs := fn (k + 2) s) hε0 hε hτ0 hk0 hE0 (hfn_nonneg s)
        (by linarith) (fn_succ_le (by rw [thr_of_odd (by omega)]; linarith))
        (hfn_sub_one_le hs2) (Hfn_le hs2) (fn_succ_succ_le (by rw [thr_of_even (by omega)]; exact hs2))
      have hle := mul_le_mul_of_nonneg_left halg hV0
      unfold phiFn at hst
      calc Tn δ P (k + 1 + 1) D z ≤ _ := hR
        _ ≤ _ := hst
        _ ≤ _ := by rw [hcdef]; exact hle
    · -- `n = k + 2` odd
      have hs1 : 1 ≤ s := by rwa [thr_of_odd (by omega : (k + 1 + 1) % 2 = 1)] at hs
      have hrange : ∀ p ∈ P, (p : ℝ) < z → ((k + 1 + 1) % 2 = 1 → ((p ^ 3 : ℕ) : ℝ) < D) →
          thr (k + 1) ≤ Real.log D / Real.log p - 1 :=
        fun p hp _ hc => range_odd (hP2 p hp) (hc (by omega)) (by omega)
      have hR := Tn_succ_le hP hδ (m := k + 1) (c := c) ih (by omega) (z' := z) hD hrange
      rcases le_or_gt 3 s with hs3 | hs3
      · -- case (a) at `z`
        rw [filter_true_of_mem (fun p hp _ => cube_lt_of_lt hD hz hs3
          (by have := hP2 p (mem_filter.mp hp).1; omega) (mem_filter.mp hp).2)] at hR
        have hst := star_bound hP hδ hε0 hdim k hc0 hD hz (by rw [cLow_of_odd hk]; exact hs3)
        have hs2 : 2 ≤ s := by linarith
        have halg := caseA_alg (τ := τ) (E := exp 2) (fm := fn (k + 1) (s - 1))
          (h1 := hfn (s - 1)) (H := Hfn s) (fs := fn (k + 2) s) hε0 hε hτ0 hk0 hE0 (hfn_nonneg s)
          (by linarith) (fn_succ_le (by rw [thr_of_even (by omega)]; linarith))
          (hfn_sub_one_le hs2) (Hfn_le hs2)
          (fn_succ_succ_le (by rw [thr_of_odd (by omega)]; exact hs1))
        have hle := mul_le_mul_of_nonneg_left halg hV0
        unfold phiFn at hst
        calc Tn δ P (k + 1 + 1) D z ≤ _ := hR
          _ ≤ _ := hst
          _ ≤ _ := by rw [hcdef]; exact hle
      · -- case (b): every prime of the recursion lies below `z₃ = D^{1/3}`
        set z₃ := D ^ ((3 : ℝ)⁻¹) with hz₃def
        have hz₃ : 1 < z₃ := one_lt_cbrt hD
        have hz₃z : z₃ ≤ z := (cbrt_le_iff_ratio_le hD hz).mpr hs3.le
        have hfil : (P.filter (fun p : ℕ => (p : ℝ) < z)).filter
            (fun p : ℕ => (k + 1 + 1) % 2 = 1 → ((p ^ 3 : ℕ) : ℝ) < D) =
            P.filter (fun p : ℕ => (p : ℝ) < z₃) := by
          ext p
          simp only [mem_filter]
          have hc : ((p ^ 3 : ℕ) : ℝ) < D ↔ (p : ℝ) < z₃ := by
            rw [← not_le, ← not_le, hz₃def]
            push_cast
            rw [cube_le_iff (by linarith) (Nat.cast_nonneg p)]
          constructor
          · rintro ⟨⟨hp, _⟩, h⟩; exact ⟨hp, hc.mp (h (by omega))⟩
          · rintro ⟨hp, h⟩
            exact ⟨⟨hp, lt_of_lt_of_le h hz₃z⟩, fun _ => hc.mpr h⟩
        rw [hfil] at hR
        have hst := star_bound hP hδ hε0 hdim k hc0 hD hz₃
          (by rw [cLow_of_odd hk, ratio_cbrt hD])
        rw [ratio_cbrt hD] at hst
        unfold phiFn at hst
        norm_num at hst
        have hd := hdim z₃ z hz₃ hz₃z
        rw [ratio_z_cbrt hD hz, ← hsdef] at hd
        set B := ε * (fn (k + 1) 2 + c * hfn 2) + (1 + ε) * (fn (k + 2) 3 + c * Hfn 3 / 3)
          with hBdef
        have hB0 : 0 ≤ B := by
          have := fn_nonneg (n := k + 1) (by omega) (by norm_num : (0 : ℝ) < 2)
          have := fn_nonneg (n := k + 2) (by omega) (by norm_num : (0 : ℝ) < 3)
          have := hfn_nonneg 2
          have := Hfn_nonneg 3
          positivity
        have hfn3 : 3 * fn (k + 2) 3 = s * fn (k + 2) s := by
          rw [fn_recursion k (by norm_num : (0 : ℝ) < 3), fn_recursion k (by linarith : (0 : ℝ) < s),
            cLow_of_odd hk, max_eq_left le_rfl, max_eq_right hs3.le]
        have hh2s : hfn 2 ≤ s * hfn s := by
          rw [hfn_of_le_two le_rfl]; exact exp_neg_two_le_mul_hfn hs1 hs3.le
        have halg := caseB_alg (τ := τ) (E := exp 2) (fm := fn (k + 1) 2) (h2 := hfn 2)
          (H3 := Hfn 3) (fn3 := fn (k + 2) 3) (fs := fn (k + 2) s) hε0 hε hτ0 hk0 hE0
          (hfn_nonneg s) hs1 (fn_succ_le (by rw [thr_of_even (by omega)]))
          hh2s (Hfn_three_le hs1 hs3.le) hfn3
          (fn_succ_succ_le (by rw [thr_of_odd (by omega)]; exact hs1))
        have hVB := mul_le_mul_of_nonneg_right hd hB0
        have hle := mul_le_mul_of_nonneg_left halg hV0
        calc Tn δ P (k + 1 + 1) D z ≤ _ := hR
          _ ≤ Vb P δ z₃ * B := hst
          _ ≤ (1 + ε) * (3 / s) * Vb P δ z * B := hVB
          _ = Vb P δ z * ((1 + ε) * (3 / s) * B) := by ring
          _ ≤ _ := by rw [hBdef, hcdef]; exact hle

/-! ### D5: the main terms against `𝔽` and `𝕗` -/

theorem sum_tauSeq_comp_le (g : ℕ → ℕ) (hg : Function.Injective g) (N M : ℕ)
    (hgM : ∀ m < N, g m < M) : ∑ m ∈ range N, tauSeq (g m) ≤ 29600 := by
  rw [← sum_image (fun a _ b _ h => hg h)]
  refine le_trans (sum_le_sum_of_subset_of_nonneg (t := range M) ?_ fun i _ _ => tauSeq_nonneg i)
    (sum_tauSeq_le M)
  intro x hx
  obtain ⟨m, hm, rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (hgM m (mem_range.mp hm))

theorem exp_two_mul_hfn_le (s : ℝ) : exp 2 * hfn s ≤ 1 := by
  have := mul_le_mul_of_nonneg_left (hfn_le_exp_neg_two s) (Real.exp_pos 2).le
  rwa [exp_two_mul_exp_neg_two] at this

/-- The error term: `ε·e²h(s)·Σ τ ⩽ 29600·ε` for a partial sum `S ⩽ 29600` of the `τ_n`. -/
theorem error_le {ε S s : ℝ} (hε0 : 0 ≤ ε) (hS0 : 0 ≤ S) (hS : S ≤ 29600) :
    ε * exp 2 * hfn s * S ≤ 29600 * ε := by
  have h1 := exp_two_mul_hfn_le s
  have h0 : 0 ≤ exp 2 * hfn s := mul_nonneg (Real.exp_pos 2).le (hfn_nonneg s)
  have h2 : exp 2 * hfn s * S ≤ 1 * 29600 := mul_le_mul h1 hS hS0 (by norm_num)
  have := mul_le_mul_of_nonneg_left h2 hε0
  linarith

variable {P : Finset ℕ}

/-- The sum of the D4 bounds over a range of indices. -/
theorem sum_Tn_le (hP : ∀ p ∈ P, p.Prime) (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 150)
    (hdim : ∀ u v, 1 < u → u ≤ v → Vb P δ u ≤ (1 + ε) * (Real.log v / Real.log u) * Vb P δ v)
    {D z : ℝ} (hD : 1 < D) (hz : 1 < z) (g : ℕ → ℕ) (N : ℕ) (hg1 : ∀ m, 1 ≤ g m)
    (hthr : ∀ m, thr (g m) ≤ Real.log D / Real.log z) :
    ∑ m ∈ range N, Tn δ P (g m) D z ≤
      Vb P δ z * (∑ m ∈ range N, fn (g m) (Real.log D / Real.log z) +
        ε * exp 2 * hfn (Real.log D / Real.log z) * ∑ m ∈ range N, tauSeq (g m)) := by
  have e : Vb P δ z * (∑ m ∈ range N, fn (g m) (Real.log D / Real.log z) +
        ε * exp 2 * hfn (Real.log D / Real.log z) * ∑ m ∈ range N, tauSeq (g m)) =
      ∑ m ∈ range N, Vb P δ z * (fn (g m) (Real.log D / Real.log z) +
        ε * exp 2 * hfn (Real.log D / Real.log z) * tauSeq (g m)) := by
    rw [← mul_sum, sum_add_distrib, ← mul_sum]
  rw [e]
  refine Finset.sum_le_sum fun m _ => ?_
  have := Tn_le hP hδ hε0 hε hdim (g m) (hg1 m) D z hD hz (hthr m)
  calc Tn δ P (g m) D z ≤ _ := this
    _ = _ := by ring

/-- **D5, the upper main term** ([BJS] Prop. 13, with the project's constants; §38.1
item 5). Let `P` be a finite set of primes below `z`, with `0 ⩽ δ < 1` on `P`, and let
the `(1 + ε)` dimension condition `V(u) ⩽ (1 + ε)(log v/log u)V(v)` hold for all
`1 < u ⩽ v`, with `0 ⩽ ε ⩽ 1/150`. Then for `1 < D`, `1 < z` and `s = log D/log z ⩾ 1`,
`G⁺ ⩽ V(z)(𝔽(s) + 29600ε)`. Unconditional: no obligation is a premise. -/
theorem rosserG_upper_le (hP : ∀ p ∈ P, p.Prime) {z : ℝ} (hPz : ∀ p ∈ P, (p : ℝ) < z)
    (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 150)
    (hdim : ∀ u v, 1 < u → u ≤ v → Vb P δ u ≤ (1 + ε) * (Real.log v / Real.log u) * Vb P δ v)
    {D : ℝ} (hD : 1 < D) (hz : 1 < z) (hs : 1 ≤ Real.log D / Real.log z) :
    rosserG D 1 δ P ≤ Vb P δ z * (FF (Real.log D / Real.log z) + 29600 * ε) := by
  set s := Real.log D / Real.log z with hsdef
  rw [rosserG_upper_eq hP hPz D]
  have hsum := sum_Tn_le hP hδ hε0 hε hdim hD hz (fun m => 2 * m + 1) P.card
    (fun m => by omega) (fun m => by rw [thr_of_odd (by omega)]; exact hs)
  have hA : ∑ m ∈ range P.card, fn (2 * m + 1) s ≤ FF s - 1 := by
    unfold FF
    have := (summable_fn_odd hs).sum_le_tsum (range P.card) (fun i _ => fn_odd_nonneg i hs)
    linarith
  have hS := sum_tauSeq_comp_le (fun m => 2 * m + 1) (fun a b h => by simp at h; omega)
    P.card (2 * P.card) (fun m hm => by omega)
  have hS0 : 0 ≤ ∑ m ∈ range P.card, tauSeq (2 * m + 1) := sum_nonneg fun i _ => tauSeq_nonneg _
  have herr := error_le (s := s) hε0 hS0 hS
  have hV0 := Vb_nonneg hδ z
  have h1 := mul_le_mul_of_nonneg_left (add_le_add hA herr) hV0
  linarith

/-- **D5, the lower main term** ([BJS] Prop. 13, with the project's constants; §38.1
item 5). Under the hypotheses of `rosserG_upper_le`, for `s = log D/log z ⩾ 2`,
`G⁻ ⩾ V(z)(𝕗(s) − 29600ε)`. Unconditional: no obligation is a premise. -/
theorem rosserG_lower_ge (hP : ∀ p ∈ P, p.Prime) {z : ℝ} (hPz : ∀ p ∈ P, (p : ℝ) < z)
    (hδ : ∀ p ∈ P, 0 ≤ δ p ∧ δ p < 1) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 150)
    (hdim : ∀ u v, 1 < u → u ≤ v → Vb P δ u ≤ (1 + ε) * (Real.log v / Real.log u) * Vb P δ v)
    {D : ℝ} (hD : 1 < D) (hz : 1 < z) (hs : 2 ≤ Real.log D / Real.log z) :
    Vb P δ z * (ff (Real.log D / Real.log z) - 29600 * ε) ≤ rosserG D 0 δ P := by
  set s := Real.log D / Real.log z with hsdef
  rw [rosserG_lower_eq hP hPz D, ff_of_ge hs]
  have hsum := sum_Tn_le hP hδ hε0 hε hdim hD hz (fun m => 2 * m + 2) P.card
    (fun m => by omega) (fun m => by rw [thr_of_even (by omega)]; exact hs)
  have hA : ∑ m ∈ range P.card, fn (2 * m + 2) s ≤ ∑' n : ℕ, fn (2 * n + 2) s :=
    (summable_fn_even hs).sum_le_tsum (range P.card) (fun i _ => fn_even_nonneg i hs)
  have hS := sum_tauSeq_comp_le (fun m => 2 * m + 2) (fun a b h => by simp at h; omega)
    P.card (2 * P.card + 1) (fun m hm => by omega)
  have hS0 : 0 ≤ ∑ m ∈ range P.card, tauSeq (2 * m + 2) := sum_nonneg fun i _ => tauSeq_nonneg _
  have herr := error_le (s := s) hε0 hS0 hS
  have hV0 := Vb_nonneg hδ z
  have h1 := mul_le_mul_of_nonneg_left (add_le_add hA herr) hV0
  linarith

end LinearSieveMain

end PsiQ2
