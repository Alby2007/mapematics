import PsiQ2.General.SylowIndexFour
import PsiQ2.General.NonNormalSylowGeneral

/-!
# Step 1″: cyclic subgroups of index below `q r`

This is the widened form of Step 1′ used by the v4 hypothesis framework.
-/

namespace PsiQ2

universe u

/-- The index arithmetic in the divisible case of Step 1″.  If all prime
divisors of the index are at least `q`, then divisibility by `r` together
with the bound `< qr` forces the index to be exactly `r`. -/
theorem zpowers_index_eq_of_dvd_of_lt_q_mul {q r : ℕ}
    (hrprime : r.Prime) {G : Type u} [Group G] [Fintype G] (x : G)
    (hdivmin : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (Subgroup.zpowers x).index → q ≤ ℓ)
    (hdiv : r ∣ (Subgroup.zpowers x).index)
    (hlt : (Subgroup.zpowers x).index < q * r) :
    (Subgroup.zpowers x).index = r := by
  obtain ⟨t, ht⟩ := hdiv
  have hidxpos : 0 < (Subgroup.zpowers x).index := Subgroup.index_pos
  have htpos : 0 < t := by
    by_contra hz
    have ht0 : t = 0 := by omega
    rw [ht0, mul_zero] at ht
    omega
  have htlt : t < q := by
    rw [ht, mul_comm r t] at hlt
    exact (Nat.mul_lt_mul_right hrprime.pos).mp hlt
  have ht1 : t = 1 := by
    apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
    intro ℓ hℓprime hℓt
    have hℓidx : ℓ ∣ (Subgroup.zpowers x).index := by
      exact hℓt.trans ⟨r, by rw [ht, mul_comm]⟩
    have hqle := hdivmin ℓ hℓprime hℓidx
    have hℓlet : ℓ ≤ t := Nat.le_of_dvd htpos hℓt
    omega
  rw [ht1, mul_one] at ht
  exact ht

/-- Natural-index form of the strict Step 1″ averaging estimate. -/
theorem exists_zpowers_index_lt_q_mul_of_large_ratio_param {q : ℕ} {c : ℚ}
    (hqprime : q.Prime) (hcpos : 0 < c)
    {G : Type u} [Group G] [Fintype G] {r : ℕ}
    (hq : (Fintype.card G).minFac = q)
    (hr : (Fintype.card G).maxPrimeFac = r)
    (hcoeff : ((r : ℚ) + 1) < q * q * (r : ℚ) * c)
    (hbig : c < psiRatio G) :
    ∃ x : G, (Subgroup.zpowers x).index < q * r := by
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hqprime.pos
  obtain ⟨x, hxrat⟩ := small_index_param_scaled (K := q) hqprime hcpos hqpos G hq hr hcoeff hbig
  refine ⟨x, ?_⟩
  let C : Subgroup G := Subgroup.zpowers x
  have hcardmul : orderOf x * C.index = Fintype.card G := by
    have hnat := Subgroup.card_mul_index C
    repeat rw [Nat.card_eq_fintype_card] at hnat
    rw [Fintype.card_zpowers] at hnat
    exact hnat
  have horderdvd : orderOf x ∣ Fintype.card G := orderOf_dvd_card (x := x)
  have hdiv : Fintype.card G / orderOf x = C.index := by
    apply Nat.div_eq_of_eq_mul_left (orderOf_pos x)
    rw [mul_comm]
    exact hcardmul.symm
  have hcast : (C.index : ℚ) = (Fintype.card G : ℚ) / (orderOf x : ℚ) := by
    rw [← hdiv]
    exact Nat.cast_div_charZero horderdvd
  have hqidx : (C.index : ℚ) < q * (r : ℚ) := by
    rwa [hcast]
  exact_mod_cast hqidx

/-- Natural-index form of the non-strict Step 1″ averaging estimate. -/
theorem exists_zpowers_index_lt_q_mul_of_large_ratio_of_ge_param {q : ℕ} {c : ℚ}
    (hqprime : q.Prime) (hcpos : 0 < c)
    {G : Type u} [Group G] [Fintype G] {r : ℕ}
    (hq : (Fintype.card G).minFac = q)
    (hr : (Fintype.card G).maxPrimeFac = r)
    (hcoeff : ((r : ℚ) + 1) < q * q * (r : ℚ) * c)
    (hge : c ≤ psiRatio G) :
    ∃ x : G, (Subgroup.zpowers x).index < q * r := by
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hqprime.pos
  obtain ⟨x, hxrat⟩ := small_index_of_ge_param_scaled (K := q) hqprime hcpos hqpos G hq hr hcoeff hge
  refine ⟨x, ?_⟩
  let C : Subgroup G := Subgroup.zpowers x
  have hcardmul : orderOf x * C.index = Fintype.card G := by
    have hnat := Subgroup.card_mul_index C
    repeat rw [Nat.card_eq_fintype_card] at hnat
    rw [Fintype.card_zpowers] at hnat
    exact hnat
  have horderdvd : orderOf x ∣ Fintype.card G := orderOf_dvd_card (x := x)
  have hdiv : Fintype.card G / orderOf x = C.index := by
    apply Nat.div_eq_of_eq_mul_left (orderOf_pos x)
    rw [mul_comm]
    exact hcardmul.symm
  have hcast : (C.index : ℚ) = (Fintype.card G : ℚ) / (orderOf x : ℚ) := by
    rw [← hdiv]
    exact Nat.cast_div_charZero horderdvd
  have hqidx : (C.index : ℚ) < q * (r : ℚ) := by
    rwa [hcast]
  exact_mod_cast hqidx

/-- **Step 1″ trichotomy.**  A cyclic subgroup of index below `qr` either has
index exactly `r`, or it contains a cyclic Sylow `r`-subgroup.  In the latter
case the Sylow subgroup is either normal, or its number of conjugates is at
least `2r + 1` and below `qr`, and its normalizer centralises it. -/
theorem step1_index_lt_q_mul_r {q r : ℕ} (hqprime : q.Prime) (hqge3 : 3 ≤ q)
    (hrprime : r.Prime) {G : Type u} [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Nat.card G)
    (hqmin : (Fintype.card G).minFac = q)
    (hrG : r ∣ Nat.card G)
    (x : G) (hlt : (Subgroup.zpowers x).index < q * r) :
    (Subgroup.zpowers x).index = r ∨
      (∃ P : Sylow r G, P.Normal ∧ IsCyclic P) ∨
      (∃ P : Sylow r G, IsCyclic P ∧ 2 * r + 1 ≤ Nat.card (Sylow r G) ∧
        Nat.card (Sylow r G) < q * r ∧
        ((Subgroup.normalizer (P : Set G) : Subgroup G) ≤
          Subgroup.centralizer (P : Set G))) := by
  classical
  haveI : Fact r.Prime := ⟨hrprime⟩
  by_cases hdiv : r ∣ (Subgroup.zpowers x).index
  · left
    apply zpowers_index_eq_of_dvd_of_lt_q_mul hrprime x ?_ hdiv hlt
    intro ℓ hℓprime hℓidx
    have hℓcardF : ℓ ∣ Fintype.card G := by
      have hidxdvd : (Subgroup.zpowers x).index ∣ Nat.card G :=
        Subgroup.index_dvd_card (Subgroup.zpowers x)
      exact hℓidx.trans (by simpa [Nat.card_eq_fintype_card] using hidxdvd)
    have hminle : (Fintype.card G).minFac ≤ ℓ :=
      Nat.minFac_le_of_dvd hℓprime.two_le hℓcardF
    rw [hqmin] at hminle
    exact hminle
  · right
    obtain ⟨P, hPC, hPcyclic⟩ := exists_cyclic_sylow_le_zpowers hrprime x hdiv
    let C : Subgroup G := Subgroup.zpowers x
    let N : Subgroup G := Subgroup.normalizer ((P : Subgroup G) : Set G)
    have hCN : C ≤ N := by
      dsimp [C, N]
      exact le_normalizer_of_le_of_isCyclic hPC
    have hdividx : N.index ∣ C.index := Subgroup.index_dvd_of_le hCN
    have hle : N.index ≤ C.index := Nat.le_of_dvd Subgroup.index_pos hdividx
    have hNlt : N.index < q * r := lt_of_le_of_lt hle hlt
    have hcardEq : Nat.card (Sylow r G) = N.index := by
      dsimp [N]
      exact Sylow.card_eq_index_normalizer P
    have hmod : N.index ≡ 1 [MOD r] := by
      rw [← hcardEq]
      exact card_sylow_modEq_one r G
    have hNodd : ¬ 2 ∣ N.index := by
      intro h2N
      exact hodd (h2N.trans (Subgroup.index_dvd_card N))
    have hrne2 : r ≠ 2 := by
      intro h2
      subst r
      exact hodd hrG
    by_cases hN1 : N.index = 1
    · left
      refine ⟨P, ?_, hPcyclic⟩
      have hNtop : N = ⊤ := Subgroup.index_eq_one.mp hN1
      dsimp [N] at hNtop
      exact Subgroup.normalizer_eq_top_iff.mp hNtop
    · right
      have hNpos : 0 < N.index := Subgroup.index_pos
      have hNgt1 : 1 < N.index := by omega
      have hNge : 2 * r + 1 ≤ N.index :=
        two_mul_add_one_le_of_modEq_one_odd hrprime hrne2 hmod hNgt1 hNodd
      have hrelprod : C.relIndex N * N.index = C.index :=
        Subgroup.relIndex_mul_index hCN
      have hrelpos : 0 < C.relIndex N := by
        by_contra hz
        have hzero : C.relIndex N = 0 := by omega
        rw [hzero, zero_mul] at hrelprod
        have hCpos : 0 < C.index := Subgroup.index_pos
        omega
      have hprodge : (2 * r + 1) * C.relIndex N ≤ N.index * C.relIndex N :=
        Nat.mul_le_mul_right (C.relIndex N) hNge
      have hprodge' : (2 * r + 1) * C.relIndex N ≤ C.index := by
        calc
          (2 * r + 1) * C.relIndex N ≤ N.index * C.relIndex N := hprodge
          _ = C.relIndex N * N.index := by rw [mul_comm]
          _ = C.index := hrelprod
      have hprodlt : (2 * r + 1) * C.relIndex N < q * r :=
        lt_of_le_of_lt hprodge' hlt
      have hprodltQ : ((2 * r + 1 : ℕ) * C.relIndex N : ℚ) < q * r := by
        exact_mod_cast hprodlt
      have hrelposQ : (0 : ℚ) < C.relIndex N := by exact_mod_cast hrelpos
      have hrposQ : (0 : ℚ) < r := by exact_mod_cast hrprime.pos
      have htwiceprod : (2 * (C.relIndex N : ℚ)) * r < q * r := by
        push_cast at hprodltQ
        nlinarith
      have htwice_lt : 2 * (C.relIndex N : ℚ) < q :=
        (mul_lt_mul_iff_left₀ hrposQ).mp htwiceprod
      have htwice_nat : 2 * C.relIndex N < q := by
        exact_mod_cast htwice_lt
      have hrel1 : C.relIndex N = 1 := by
        apply Nat.eq_one_iff_not_exists_prime_dvd.mpr
        intro ℓ hℓprime hℓu
        have hℓleu : ℓ ≤ C.relIndex N := Nat.le_of_dvd hrelpos hℓu
        have hudividx : C.relIndex N ∣ C.index :=
          ⟨N.index, hrelprod.symm⟩
        have hℓidx : ℓ ∣ C.index := hℓu.trans hudividx
        have hℓcardF : ℓ ∣ Fintype.card G := by
          have hidxdvd : C.index ∣ Nat.card G := Subgroup.index_dvd_card C
          exact hℓidx.trans (by simpa [Nat.card_eq_fintype_card] using hidxdvd)
        have hminle : (Fintype.card G).minFac ≤ ℓ :=
          Nat.minFac_le_of_dvd hℓprime.two_le hℓcardF
        rw [hqmin] at hminle
        omega
      have hNC : N ≤ C := Subgroup.relIndex_eq_one.mp hrel1
      refine ⟨P, hPcyclic, ?_, ?_, ?_⟩
      · rw [hcardEq]
        exact hNge
      · rw [hcardEq]
        exact hNlt
      · exact hNC.trans (zpowers_le_centralizer_of_le x hPC)

end PsiQ2
