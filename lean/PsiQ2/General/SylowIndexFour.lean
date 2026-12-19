import PsiQ2.General.SylowSmallIndex
import PsiQ2.General.NonNormalSylow
import Mathlib.Algebra.Ring.Parity

namespace PsiQ2

universe u

/-- Scaled form of the Step 1 averaging estimate.  The numerical coefficient
`K` is `4` in the v3 applications. -/
theorem small_index_param_scaled {q : ℕ} {c K : ℚ} (hqprime : q.Prime)
    (hcpos : 0 < c) (hKpos : 0 < K)
    (G : Type*) [Group G] [Fintype G] {r : ℕ}
    (hq : (Fintype.card G).minFac = q)
    (hr : (Fintype.card G).maxPrimeFac = r)
    (hcoeffinput : ((r : ℚ) + 1) < K * q * (r : ℚ) * c)
    (hbig : c < psiRatio G) :
    ∃ x : G, (Fintype.card G : ℚ) / orderOf x < K * (r : ℚ) := by
  let n : ℕ := Fintype.card G
  have hn0 : n ≠ 0 := by
    dsimp [n]
    exact Fintype.card_ne_zero
  have hn1_ne : n ≠ 1 := by
    intro hn1
    change n.minFac = q at hq
    rw [hn1] at hq
    have hqmin1 : q = 1 := by
      simpa using hq.symm
    exact hqprime.ne_one hqmin1
  have hqdvd : q ∣ n := by
    dsimp [n] at hq ⊢
    rw [← hq]
    exact Nat.minFac_dvd _
  have hn1 : 1 < n := by
    exact lt_of_lt_of_le hqprime.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqdvd)
  have hpsiC_pos : (0 : ℚ) < psiC n := by
    exact_mod_cast psiC_pos hn0
  have hbig' : c * psiC n < psi G := by
    have hbig0 := hbig
    dsimp [psiRatio, n] at hbig0
    exact (lt_div_iff₀ hpsiC_pos).mp hbig0
  have hlower0 := psiC_lower (n := n) hn1
  dsimp [n] at hlower0
  rw [hq, hr] at hlower0
  have hscaled : c * ((q : ℚ) * (n : ℚ) ^ 2 / ((r : ℚ) + 1)) < psi G := by
    have hle := mul_le_mul_of_nonneg_left hlower0 hcpos.le
    exact hle.trans_lt hbig'
  have hnavg : (n : ℚ) * ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) < psi G := by
    have hrewrite : c * ((q : ℚ) * (n : ℚ) ^ 2 / ((r : ℚ) + 1)) =
        (n : ℚ) * ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) := by
      ring
    rwa [hrewrite] at hscaled
  have hsum_cast : (psi G : ℚ) = ∑ x : G, (orderOf x : ℚ) := by
    dsimp [psi]
    exact_mod_cast rfl
  have hconst_lt : ∑ x : G, ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) <
      ∑ x : G, (orderOf x : ℚ) := by
    have hcard : Fintype.card G = n := rfl
    have hsumconst : ∑ x : G, ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) =
        (n : ℚ) * ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) := by
      simp [hcard]
    rw [hsumconst, ← hsum_cast]
    exact hnavg
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_of_sum_lt hconst_lt
  refine ⟨x, ?_⟩
  have hnpos : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hrprime : r.Prime := by
    have hmaxprime := Nat.prime_maxPrimeFac_of_one_lt (n := n) hn1
    change n.maxPrimeFac = r at hr
    rw [← hr]
    exact hmaxprime
  have hrposq : (0 : ℚ) < r := by exact_mod_cast hrprime.pos
  have hr1pos : (0 : ℚ) < (r : ℚ) + 1 := by linarith
  have hcoefflinear : (r : ℚ) + 1 < K * (r : ℚ) * ((q : ℚ) * c) := by
    ring_nf at hcoeffinput ⊢
    exact hcoeffinput
  have hcoeff : (n : ℚ) <
      (K * (r : ℚ) * ((q : ℚ) * c) * (n : ℚ)) / ((r : ℚ) + 1) := by
    apply (lt_div_iff₀ hr1pos).mpr
    have hfactor : ((r : ℚ) + 1) * n < (K * (r : ℚ) * ((q : ℚ) * c)) * n := by
      exact (mul_lt_mul_iff_left₀ hnpos).mpr hcoefflinear
    calc
      (n : ℚ) * ((r : ℚ) + 1) = ((r : ℚ) + 1) * n := by ring
      _ < (K * (r : ℚ) * ((q : ℚ) * c)) * n := hfactor
      _ = K * (r : ℚ) * ((q : ℚ) * c) * (n : ℚ) := by ring
  have hxpos : (0 : ℚ) < orderOf x := by
    exact_mod_cast orderOf_pos x
  have hKrpos : (0 : ℚ) < K * (r : ℚ) := by
    exact mul_pos hKpos (by exact_mod_cast hrprime.pos)
  have hxscaled : (K * (r : ℚ)) *
        (((q : ℚ) * c) * (n : ℚ) / ((r : ℚ) + 1)) <
      (K * (r : ℚ)) * (orderOf x : ℚ) :=
    mul_lt_mul_of_pos_left hx hKrpos
  have hlefteq : (K * (r : ℚ)) *
        (((q : ℚ) * c) * (n : ℚ) / ((r : ℚ) + 1)) =
      (K * (r : ℚ) * ((q : ℚ) * c) * (n : ℚ)) / ((r : ℚ) + 1) := by
    ring
  have hnlt : (n : ℚ) < (K * (r : ℚ)) * (orderOf x : ℚ) := by
    rw [hlefteq] at hxscaled
    exact hcoeff.trans hxscaled
  apply (div_lt_iff₀ hxpos).mpr
  exact hnlt

/-- Non-strict scaled form of the Step 1 averaging estimate. -/
theorem small_index_of_ge_param_scaled {q : ℕ} {c K : ℚ} (hqprime : q.Prime)
    (hcpos : 0 < c) (hKpos : 0 < K)
    (G : Type*) [Group G] [Fintype G] {r : ℕ}
    (hq : (Fintype.card G).minFac = q)
    (hr : (Fintype.card G).maxPrimeFac = r)
    (hcoeffinput : ((r : ℚ) + 1) < K * q * (r : ℚ) * c)
    (hge : c ≤ psiRatio G) :
    ∃ x : G, (Fintype.card G : ℚ) / orderOf x < K * (r : ℚ) := by
  let n : ℕ := Fintype.card G
  have hn0 : n ≠ 0 := by
    dsimp [n]
    exact Fintype.card_ne_zero
  have hn1_ne : n ≠ 1 := by
    intro hn1
    change n.minFac = q at hq
    rw [hn1] at hq
    have hqmin1 : q = 1 := by
      simpa using hq.symm
    exact hqprime.ne_one hqmin1
  have hqdvd : q ∣ n := by
    dsimp [n] at hq ⊢
    rw [← hq]
    exact Nat.minFac_dvd _
  have hn1 : 1 < n := by
    exact lt_of_lt_of_le hqprime.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqdvd)
  have hpsiC_pos : (0 : ℚ) < psiC n := by
    exact_mod_cast psiC_pos hn0
  have hbig' : c * psiC n ≤ psi G := by
    have hge0 := hge
    dsimp [psiRatio, n] at hge0
    exact (le_div_iff₀ hpsiC_pos).mp hge0
  have hlower0 := psiC_lower (n := n) hn1
  dsimp [n] at hlower0
  rw [hq, hr] at hlower0
  have hscaled : c * ((q : ℚ) * (n : ℚ) ^ 2 / ((r : ℚ) + 1)) ≤ psi G := by
    have hle := mul_le_mul_of_nonneg_left hlower0 hcpos.le
    exact hle.trans hbig'
  have hnavg : (n : ℚ) * ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) ≤ psi G := by
    have hrewrite : c * ((q : ℚ) * (n : ℚ) ^ 2 / ((r : ℚ) + 1)) =
        (n : ℚ) * ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) := by
      ring
    rwa [hrewrite] at hscaled
  have hsum_cast : (psi G : ℚ) = ∑ x : G, (orderOf x : ℚ) := by
    dsimp [psi]
    exact_mod_cast rfl
  have hex : ∃ x : G, ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) ≤ orderOf x := by
    by_contra hnone
    push_neg at hnone
    have hslt : ∑ x : G, (orderOf x : ℚ) <
        ∑ x : G, ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro x _
      exact hnone x
    have hcard : Fintype.card G = n := rfl
    have hsumconst : ∑ x : G, ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) =
        (n : ℚ) * ((q : ℚ) * c * (n : ℚ) / ((r : ℚ) + 1)) := by
      simp [hcard]
    rw [hsumconst] at hslt
    rw [← hsum_cast] at hslt
    linarith
  obtain ⟨x, hx⟩ := hex
  refine ⟨x, ?_⟩
  have hnpos : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hrprime : r.Prime := by
    have hmaxprime := Nat.prime_maxPrimeFac_of_one_lt (n := n) hn1
    change n.maxPrimeFac = r at hr
    rw [← hr]
    exact hmaxprime
  have hr1pos : (0 : ℚ) < (r : ℚ) + 1 := by
    have hrposq : (0 : ℚ) < r := by exact_mod_cast hrprime.pos
    linarith
  have hcoefflinear : (r : ℚ) + 1 < K * (r : ℚ) * ((q : ℚ) * c) := by
    ring_nf at hcoeffinput ⊢
    exact hcoeffinput
  have hcoeff : (n : ℚ) <
      (K * (r : ℚ) * ((q : ℚ) * c) * (n : ℚ)) / ((r : ℚ) + 1) := by
    apply (lt_div_iff₀ hr1pos).mpr
    have hfactor : ((r : ℚ) + 1) * n < (K * (r : ℚ) * ((q : ℚ) * c)) * n := by
      exact (mul_lt_mul_iff_left₀ hnpos).mpr hcoefflinear
    calc
      (n : ℚ) * ((r : ℚ) + 1) = ((r : ℚ) + 1) * n := by ring
      _ < (K * (r : ℚ) * ((q : ℚ) * c)) * n := hfactor
      _ = K * (r : ℚ) * ((q : ℚ) * c) * (n : ℚ) := by ring
  have hxpos : (0 : ℚ) < orderOf x := by
    exact_mod_cast orderOf_pos x
  have hKrpos : (0 : ℚ) < K * (r : ℚ) := by
    exact mul_pos hKpos (by exact_mod_cast hrprime.pos)
  have hxscaled : (K * (r : ℚ)) *
        (((q : ℚ) * c) * (n : ℚ) / ((r : ℚ) + 1)) ≤
      (K * (r : ℚ)) * (orderOf x : ℚ) :=
    mul_le_mul_of_nonneg_left hx hKrpos.le
  have hlefteq : (K * (r : ℚ)) *
        (((q : ℚ) * c) * (n : ℚ) / ((r : ℚ) + 1)) =
      (K * (r : ℚ) * ((q : ℚ) * c) * (n : ℚ)) / ((r : ℚ) + 1) := by
    ring
  have hnlt : (n : ℚ) < (K * (r : ℚ)) * (orderOf x : ℚ) := by
    rw [hlefteq] at hxscaled
    exact hcoeff.trans_le hxscaled
  apply (div_lt_iff₀ hxpos).mpr
  exact hnlt


/-- Natural-index form of the strict Step 1′ averaging estimate. -/
theorem exists_zpowers_index_lt_four_of_large_ratio_param {q : ℕ} {c : ℚ}
    (hqprime : q.Prime) (hcpos : 0 < c)
    {G : Type u} [Group G] [Fintype G] {r : ℕ}
    (hq : (Fintype.card G).minFac = q)
    (hr : (Fintype.card G).maxPrimeFac = r)
    (hcoeff : ((r : ℚ) + 1) < 4 * q * (r : ℚ) * c)
    (hbig : c < psiRatio G) :
    ∃ x : G, (Subgroup.zpowers x).index < 4 * r := by
  obtain ⟨x, hxrat⟩ := small_index_param_scaled (K := 4) hqprime hcpos (by norm_num) G hq hr hcoeff hbig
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
  have hqidx : (C.index : ℚ) < 4 * (r : ℚ) := by
    rwa [hcast]
  exact_mod_cast hqidx

/-- Natural-index form of the non-strict Step 1′ averaging estimate. -/
theorem exists_zpowers_index_lt_four_of_large_ratio_of_ge_param {q : ℕ} {c : ℚ}
    (hqprime : q.Prime) (hcpos : 0 < c)
    {G : Type u} [Group G] [Fintype G] {r : ℕ}
    (hq : (Fintype.card G).minFac = q)
    (hr : (Fintype.card G).maxPrimeFac = r)
    (hcoeff : ((r : ℚ) + 1) < 4 * q * (r : ℚ) * c)
    (hge : c ≤ psiRatio G) :
    ∃ x : G, (Subgroup.zpowers x).index < 4 * r := by
  obtain ⟨x, hxrat⟩ := small_index_of_ge_param_scaled (K := 4) hqprime hcpos (by norm_num) G hq hr hcoeff hge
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
  have hqidx : (C.index : ℚ) < 4 * (r : ℚ) := by
    rwa [hcast]
  exact_mod_cast hqidx


/-- The index arithmetic in the divisible case of Step 1′.  If all prime
divisors of the index are at least `q ≥ 5`, then divisibility by `r` together
with the bound `< 4r` forces the index to be exactly `r`. -/
theorem zpowers_index_eq_of_dvd_of_lt_four_mul_of_minFac_ge_five {q r : ℕ}
    (hrprime : r.Prime) (hqge5 : 5 ≤ q) {G : Type u} [Group G] [Fintype G] (x : G)
    (hdivmin : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ (Subgroup.zpowers x).index → q ≤ ℓ)
    (hdiv : r ∣ (Subgroup.zpowers x).index)
    (hlt : (Subgroup.zpowers x).index < 4 * r) :
    (Subgroup.zpowers x).index = r := by
  obtain ⟨t, ht⟩ := hdiv
  have hidxpos : 0 < (Subgroup.zpowers x).index := Subgroup.index_pos
  have htpos : 0 < t := by
    by_contra hz
    have ht0 : t = 0 := by omega
    rw [ht0, mul_zero] at ht
    omega
  have htdiv : (Subgroup.zpowers x).index / r = t := by
    exact Nat.div_eq_of_eq_mul_right hrprime.pos ht
  have htlt4 : (Subgroup.zpowers x).index / r < 4 :=
    (Nat.div_lt_iff_lt_mul hrprime.pos).mpr hlt
  have htlt : t < 4 := by rwa [htdiv] at htlt4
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



/-- Two odd primes differing strictly differ by at least two. -/
lemma add_two_le_of_odd_primes_lt {q r : ℕ} (hqprime : q.Prime)
    (hqge5 : 5 ≤ q) (hrprime : r.Prime) (hqr : q < r) : q + 2 ≤ r := by
  have hqne2 : q ≠ 2 := by omega
  have hrne2 : r ≠ 2 := by omega
  have hqodd : Odd q := hqprime.odd_of_ne_two hqne2
  have hrodd : Odd r := hrprime.odd_of_ne_two hrne2
  obtain ⟨tq, htq⟩ := hqodd
  obtain ⟨tr, htr⟩ := hrodd
  omega

/-- Monotonicity of the first factor in the non-normal Sylow estimate.  The
shifted expression `q² + 3q + 3` is `(q+2)² - (q+2) + 1`. -/
lemma inv_sq_sub_add_one_le_of_ge_add_two {q r : ℕ} (hrge : q + 2 ≤ r) :
    1 / ((r : ℚ) ^ 2 - r + 1) ≤ 1 / ((q : ℚ) ^ 2 + 3 * q + 3) := by
  let a : ℚ := q + 2
  let b : ℚ := r
  have hab : a ≤ b := by
    dsimp [a, b]
    exact_mod_cast hrge
  have ha1 : 1 ≤ a := by
    dsimp [a]
    have hqnonneg : (0 : ℚ) ≤ q := by exact_mod_cast Nat.zero_le q
    linarith
  have hdiffnonneg : 0 ≤ (b - a) * (a + b - 1) := by
    apply mul_nonneg
    · exact sub_nonneg.mpr hab
    · have hb1 : 1 ≤ b := le_trans ha1 hab
      linarith
  have hmono : a ^ 2 - a + 1 ≤ b ^ 2 - b + 1 := by
    have hdiff : (b ^ 2 - b + 1) - (a ^ 2 - a + 1) =
        (b - a) * (a + b - 1) := by ring
    nlinarith
  have hqeq : (q : ℚ) ^ 2 + 3 * q + 3 = a ^ 2 - a + 1 := by
    dsimp [a]
    ring
  have hreq : (r : ℚ) ^ 2 - r + 1 = b ^ 2 - b + 1 := rfl
  have hqpos : 0 < (q : ℚ) ^ 2 + 3 * q + 3 := by
    have hqnonneg : (0 : ℚ) ≤ q := by exact_mod_cast Nat.zero_le q
    nlinarith [sq_nonneg ((q : ℚ) + 1)]
  rw [hqeq, hreq]
  exact one_div_le_one_div_of_le (hqeq ▸ hqpos) hmono


/-- Elementary finite case split used in the Step 1′ congruence analysis. -/
lemma eq_zero_or_one_or_two_or_three_of_lt_four {a : ℕ} (ha : a < 4) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega

/-- A cyclic ambient subgroup centralises every subgroup contained in it. -/
lemma zpowers_le_centralizer_of_le {G : Type u} [Group G] [Fintype G]
    (x : G) {P : Subgroup G} (hPC : P ≤ Subgroup.zpowers x) :
    Subgroup.zpowers x ≤ Subgroup.centralizer (P : Set G) := by
  intro c hc
  rw [Subgroup.mem_centralizer_iff]
  intro p hpP
  have hpC : p ∈ Subgroup.zpowers x := hPC hpP
  letI : CommGroup (Subgroup.zpowers x) := IsCyclic.commGroup
  exact congrArg Subtype.val (mul_comm (⟨p, hpC⟩ : Subgroup.zpowers x) ⟨c, hc⟩)

/-- **Step 1′ trichotomy.**  A cyclic subgroup of index below `4r` either has
index exactly `r`, or it contains a cyclic Sylow `r`-subgroup.  In the latter
case the Sylow subgroup is either normal, or its number of conjugates is
`2r + 1` and its normalizer centralises it. -/
theorem step1_prime_trichotomy {q r : ℕ} (hqprime : q.Prime) (hqge5 : 5 ≤ q)
    (hrprime : r.Prime) {G : Type u} [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Nat.card G)
    (hqmin : (Fintype.card G).minFac = q)
    (hrG : r ∣ Nat.card G)
    (x : G) (hlt : (Subgroup.zpowers x).index < 4 * r) :
    (Subgroup.zpowers x).index = r ∨
      (∃ P : Sylow r G, P.Normal ∧ IsCyclic P) ∨
      (∃ P : Sylow r G, IsCyclic P ∧ Nat.card (Sylow r G) = 2 * r + 1 ∧
        ((Subgroup.normalizer (P : Set G) : Subgroup G) ≤ Subgroup.centralizer (P : Set G))) := by
  classical
  haveI : Fact r.Prime := ⟨hrprime⟩
  by_cases hdiv : r ∣ (Subgroup.zpowers x).index
  · left
    apply zpowers_index_eq_of_dvd_of_lt_four_mul_of_minFac_ge_five
      hrprime hqge5 x ?_ hdiv hlt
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
    have hNlt : N.index < 4 * r := lt_of_le_of_lt hle hlt
    have hcardEq : Nat.card (Sylow r G) = N.index := by
      dsimp [N]
      exact Sylow.card_eq_index_normalizer P
    have hmod : N.index ≡ 1 [MOD r] := by
      rw [← hcardEq]
      exact card_sylow_modEq_one r G
    have hmoddef : N.index % r = 1 % r := hmod
    have h1r : 1 < r := hrprime.one_lt
    have hmodm : N.index % r = 1 := by
      rw [Nat.mod_eq_of_lt h1r] at hmoddef
      exact hmoddef
    have hquotlt : N.index / r < 4 := by
      rw [Nat.div_lt_iff_lt_mul hrprime.pos]
      exact hNlt
    have hdecomp : r * (N.index / r) + 1 = N.index := by
      simpa [hmodm] using Nat.div_add_mod N.index r
    have hqcases : N.index / r = 0 ∨ N.index / r = 1 ∨ N.index / r = 2 ∨
        N.index / r = 3 := eq_zero_or_one_or_two_or_three_of_lt_four hquotlt
    have hrne2 : r ≠ 2 := by
      intro h2
      subst r
      exact hodd hrG
    have hrodd : Odd r := hrprime.odd_of_ne_two hrne2
    obtain ⟨tr, htr⟩ := hrodd
    have hNodd : ¬ 2 ∣ N.index := by
      intro h2N
      exact hodd (h2N.trans (Subgroup.index_dvd_card N))
    have hcases : N.index = 1 ∨ N.index = 2 * r + 1 := by
      rcases hqcases with hq0 | hq1 | hq2 | hq3
      · left
        rw [hq0, mul_zero, zero_add] at hdecomp
        exact hdecomp.symm
      · exfalso
        apply hNodd
        rw [← hdecomp, hq1, mul_one]
        use tr + 1
        omega
      · right
        rw [hq2] at hdecomp
        rw [mul_comm r 2] at hdecomp
        exact hdecomp.symm
      · exfalso
        apply hNodd
        rw [← hdecomp, hq3]
        use 3 * tr + 2
        omega
    rcases hcases with hN1 | hN2
    · left
      refine ⟨P, ?_, hPcyclic⟩
      have hNtop : N = ⊤ := Subgroup.index_eq_one.mp hN1
      dsimp [N] at hNtop
      exact Subgroup.normalizer_eq_top_iff.mp hNtop
    · right
      have hrelprod : C.relIndex N * N.index = C.index :=
        Subgroup.relIndex_mul_index hCN
      have hrelpos : 0 < C.relIndex N := by
        by_contra hz
        have hzero : C.relIndex N = 0 := by omega
        rw [hzero, zero_mul] at hrelprod
        have hCpos : 0 < C.index := Subgroup.index_pos
        omega
      have hrellt2 : C.relIndex N < 2 := by
        by_contra hge
        have h2le : 2 ≤ C.relIndex N := by omega
        have hmulge : (2 * r + 1) * 2 ≤ (2 * r + 1) * C.relIndex N :=
          Nat.mul_le_mul_left _ h2le
        have hklower : 4 * r < C.index := by
          calc
            4 * r < (2 * r + 1) * 2 := by omega
            _ ≤ (2 * r + 1) * C.relIndex N := hmulge
            _ = C.relIndex N * (2 * r + 1) := by rw [mul_comm]
            _ = C.relIndex N * N.index := by rw [hN2]
            _ = C.index := hrelprod
        exact (lt_irrefl (4 * r)) (lt_trans hklower hlt)
      have hrel1 : C.relIndex N = 1 := by omega
      have hNC : N ≤ C := Subgroup.relIndex_eq_one.mp hrel1
      have hCNeq : N = C := le_antisymm hNC hCN
      refine ⟨P, hPcyclic, ?_, ?_⟩
      · rw [hcardEq, hN2]
      · change N ≤ Subgroup.centralizer ((P : Subgroup G) : Set G)
        rw [hCNeq]
        exact zpowers_le_centralizer_of_le x hPC

end PsiQ2
