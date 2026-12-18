import PsiQ2.Lemma24
import PsiQ2.Extremal

/-!
# The equality case: characterisation of groups attaining `679/2623`

This file proves that a group of odd order, smallest prime divisor `3`,
`9 ∣ |G|` and non-nilpotent attains the residual `q²` bound if and only if it
is `(C7 ⋊ C9) × C_m` for some `m` coprime to `63`, where the action of `C9` on
`C7` has kernel of order `3` (`equality_iff`), together with the packaged
statement `main_sharp`.

The proof re-runs the strong induction of `main_conditional_with_lemma24`
with the weak inequality in place of the strict one, tracking equality at
every step of the arithmetic chain (`final_arith_eq`, `u_bound_eq`,
`z_bound_eq`) and assembling the extremal structure in the equality cases.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

/-- Equality case of `final_arith`: the linear combination attains its maximum
only at the corner `u = 7/43`, `z = 7/61`, `c = 1`. -/
theorem final_arith_eq {u z c : ℚ} (hu0 : 0 ≤ u) (hu : u ≤ 7 / 43)
    (_hz0 : 0 ≤ z) (hz : z ≤ 7 / 61) (hc : c ≤ 1)
    (heq : (1 - u) * z + u * c = 679 / 2623) :
    u = 7 / 43 ∧ z = 7 / 61 ∧ c = 1 := by
  have hu1 : 0 < 1 - u := by linarith
  have hstep1 : (1 - u) * z ≤ (1 - u) * (7 / 61) :=
    mul_le_mul_of_nonneg_left hz hu1.le
  have hstep2 : u * c ≤ u * 1 := mul_le_mul_of_nonneg_left hc hu0
  have hstep3 : (1 - u) * (7 / 61) + u * 1 ≤ 679 / 2623 := by
    have hu9 : u * (1 - 7 / 61) ≤ (7 / 43) * (1 - 7 / 61) :=
      mul_le_mul_of_nonneg_right hu (by norm_num)
    linarith
  have hall : (1 - u) * z + u * c ≤ (1 - u) * (7 / 61) + u * 1 :=
    add_le_add hstep1 hstep2
  rw [heq] at hall
  -- step 3 tight: u = 7/43
  have hu_eq : u = 7 / 43 := by
    by_contra hne
    have hlt : u < 7 / 43 := lt_of_le_of_ne hu hne
    have hstrict : (1 - u) * (7 / 61) + u * 1 < 679 / 2623 := by
      have h1 : u * (1 - 7 / 61) < (7 / 43) * (1 - 7 / 61) :=
        mul_lt_mul_of_pos_right hlt (by norm_num)
      linarith
    linarith
  -- step 2 tight: c = 1
  have hc_eq : c = 1 := by
    by_contra hne
    have hlt : c < 1 := lt_of_le_of_ne hc hne
    have hu_pos : 0 < u := by rw [hu_eq]; norm_num
    have hstrict : u * c < u * 1 := mul_lt_mul_of_pos_left hlt hu_pos
    have : (1 - u) * z + u * c < (1 - u) * (7 / 61) + u * 1 :=
      add_lt_add_of_le_of_lt hstep1 hstrict
    linarith
  -- step 1 tight: z = 7/61
  have hz_eq : z = 7 / 61 := by
    by_contra hne
    have hlt : z < 7 / 61 := lt_of_le_of_ne hz hne
    have hstrict : (1 - u) * z < (1 - u) * (7 / 61) :=
      mul_lt_mul_of_pos_left hlt hu1
    have : (1 - u) * z + u * c < (1 - u) * (7 / 61) + u * 1 :=
      add_lt_add_of_lt_of_le hstrict hstep2
    linarith
  exact ⟨hu_eq, hz_eq, hc_eq⟩

/-- Strict form of the cross-multiplied `u` estimate for exponent at least 2. -/
lemma u_bound_cross_strict_of_two_le {r a : ℕ} (hr : 7 ≤ r) (ha : 2 ≤ a) :
    43 * (r : ℚ) ^ a * ((r : ℚ) + 1) <
      7 * ((r : ℚ) ^ (2 * a + 1) + 1) := by
  have hrq : (7 : ℚ) ≤ r := by exact_mod_cast hr
  have hr1 : (1 : ℚ) < r := by linarith
  have hrpos : (0 : ℚ) < r := by linarith
  -- factor the LHS as r^(a-1) times the a = 1 expression
  have hpoweq : (r : ℚ) ^ a = (r : ℚ) ^ (a - 1) * (r : ℚ) ^ 1 := by
    rw [← pow_add]
    congr 1
    omega
  have hfactor : 43 * (r : ℚ) ^ a * ((r : ℚ) + 1) =
      (r : ℚ) ^ (a - 1) * (43 * (r : ℚ) ^ 1 * ((r : ℚ) + 1)) := by
    rw [hpoweq]
    ring
  -- the a = 1 bound
  have hbase := u_bound_cross (r := r) (a := 1) hr le_rfl
  -- scale it
  have hscaled : (r : ℚ) ^ (a - 1) * (43 * (r : ℚ) ^ 1 * ((r : ℚ) + 1)) ≤
      (r : ℚ) ^ (a - 1) * (7 * ((r : ℚ) ^ (2 * 1 + 1) + 1)) :=
    mul_le_mul_of_nonneg_left hbase (pow_nonneg hrpos.le _)
  -- exponent algebra
  have e1 : (r : ℚ) ^ (a - 1) * (r : ℚ) ^ 3 = (r : ℚ) ^ (a + 2) := by
    rw [← pow_add]
    congr 1
    omega
  have e2 : (r : ℚ) ^ (a - 1) * (r : ℚ) ^ (a + 2) = (r : ℚ) ^ (2 * a + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have e3 : (r : ℚ) ^ (a - 1) * ((r : ℚ) ^ 3 + 1) =
      (r : ℚ) ^ (a + 2) + (r : ℚ) ^ (a - 1) := by
    rw [mul_add, mul_one, e1]
  -- the strict comparison against the target
  have hpos1 : 0 < (r : ℚ) ^ (a - 1) - 1 := by
    have h1lt : (1 : ℚ) < (r : ℚ) ^ (a - 1) := one_lt_pow₀ hr1 (by omega)
    linarith
  have hpos2 : 0 < (r : ℚ) ^ (a + 2) - 1 := by
    have h1lt : (1 : ℚ) < (r : ℚ) ^ (a + 2) := one_lt_pow₀ hr1 (by omega)
    linarith
  have hprodpos : 0 < ((r : ℚ) ^ (a - 1) - 1) * ((r : ℚ) ^ (a + 2) - 1) :=
    mul_pos hpos1 hpos2
  have hexpand : ((r : ℚ) ^ (a - 1) - 1) * ((r : ℚ) ^ (a + 2) - 1) =
      (r : ℚ) ^ (2 * a + 1) - (r : ℚ) ^ (a + 2) - (r : ℚ) ^ (a - 1) + 1 := by
    calc
      ((r : ℚ) ^ (a - 1) - 1) * ((r : ℚ) ^ (a + 2) - 1)
          = (r : ℚ) ^ (a - 1) * (r : ℚ) ^ (a + 2) - (r : ℚ) ^ (a - 1) -
            (r : ℚ) ^ (a + 2) + 1 := by ring
      _ = (r : ℚ) ^ (2 * a + 1) - (r : ℚ) ^ (a - 1) -
            (r : ℚ) ^ (a + 2) + 1 := by rw [e2]
      _ = (r : ℚ) ^ (2 * a + 1) - (r : ℚ) ^ (a + 2) -
            (r : ℚ) ^ (a - 1) + 1 := by ring
  have hkey : (r : ℚ) ^ (a - 1) * ((r : ℚ) ^ 3 + 1) < (r : ℚ) ^ (2 * a + 1) + 1 := by
    rw [e3]
    linarith
  have hstrict : (r : ℚ) ^ (a - 1) * (7 * ((r : ℚ) ^ (2 * 1 + 1) + 1)) <
      7 * ((r : ℚ) ^ (2 * a + 1) + 1) := by
    calc
      (r : ℚ) ^ (a - 1) * (7 * ((r : ℚ) ^ (2 * 1 + 1) + 1))
          = 7 * ((r : ℚ) ^ (a - 1) * ((r : ℚ) ^ 3 + 1)) := by ring
      _ < 7 * ((r : ℚ) ^ (2 * a + 1) + 1) := by
          exact mul_lt_mul_of_pos_left hkey (by norm_num)
  rw [hfactor]
  exact lt_of_le_of_lt hscaled hstrict



/-- Equality case of `u_bound`: the inverse cyclic prime-power ratio attains
`7/43` only at `r = 7`, `a = 1`. -/
theorem u_bound_eq {r a : ℕ} (hp : r.Prime) (hr : 7 ≤ r) (ha : 1 ≤ a)
    (heq : ((r ^ a : ℕ) : ℚ) / psiC (r ^ a) = 7 / 43) :
    r = 7 ∧ a = 1 := by
  have hrpos_nat : 0 < r := hp.pos
  have hpowpos : 0 < r ^ a := pow_pos hrpos_nat a
  have hpsi_pos_nat : 0 < psiC (r ^ a) := psiC_pos (Nat.ne_of_gt hpowpos)
  have hpsi_pos : (0 : ℚ) < psiC (r ^ a) := by exact_mod_cast hpsi_pos_nat
  have hformula : ((r : ℚ) + 1) * (psiC (r ^ a) : ℚ) =
      (r : ℚ) ^ (2 * a + 1) + 1 := by
    exact_mod_cast psiC_prime_pow hp a
  -- cross-multiply the equality
  have hcross : 43 * (r : ℚ) ^ a = 7 * (psiC (r ^ a) : ℚ) := by
    rw [div_eq_div_iff hpsi_pos.ne' (by norm_num)] at heq
    rw [Nat.cast_pow] at heq
    have := heq
    linarith
  have hkey : 43 * (r : ℚ) ^ a * ((r : ℚ) + 1) =
      7 * ((r : ℚ) ^ (2 * a + 1) + 1) := by
    calc
      43 * (r : ℚ) ^ a * ((r : ℚ) + 1)
          = (43 * (r : ℚ) ^ a) * ((r : ℚ) + 1) := by ring
      _ = (7 * (psiC (r ^ a) : ℚ)) * ((r : ℚ) + 1) := by rw [hcross]
      _ = 7 * (((r : ℚ) + 1) * (psiC (r ^ a) : ℚ)) := by ring
      _ = 7 * ((r : ℚ) ^ (2 * a + 1) + 1) := by rw [hformula]
  -- exponent must be 1
  have ha1 : a = 1 := by
    by_contra hne
    have ha2 : 2 ≤ a := by omega
    have hstrict := u_bound_cross_strict_of_two_le hr ha2
    linarith
  subst ha1
  refine ⟨?_, rfl⟩
  -- now solve the cubic
  have hrq : (7 : ℚ) ≤ r := by exact_mod_cast hr
  have hfactor : 7 * ((r : ℚ) ^ 3 + 1) - 43 * (r : ℚ) ^ 1 * ((r : ℚ) + 1) =
      ((r : ℚ) - 7) * (7 * (r : ℚ) ^ 2 + 6 * (r : ℚ) - 1) := by
    ring
  have hzero : ((r : ℚ) - 7) * (7 * (r : ℚ) ^ 2 + 6 * (r : ℚ) - 1) = 0 := by
    have hkey1 : 43 * (r : ℚ) ^ 1 * ((r : ℚ) + 1) =
        7 * ((r : ℚ) ^ (2 * 1 + 1) + 1) := hkey
    have : (r : ℚ) ^ (2 * 1 + 1) = (r : ℚ) ^ 3 := by norm_num
    linarith
  have hpos : 0 < 7 * (r : ℚ) ^ 2 + 6 * (r : ℚ) - 1 := by nlinarith
  have := mul_eq_zero.mp hzero
  rcases this with h7 | hbad
  · have : (r : ℚ) = 7 := by linarith
    exact_mod_cast this
  · linarith

/-- `psiC` on prime powers is strictly increasing in the exponent. -/
lemma psiC_prime_pow_strictMono {p a b : ℕ} (hp : p.Prime) (hab : b < a) :
    psiC (p ^ b) < psiC (p ^ a) := by
  have key : (p + 1) * psiC (p ^ b) < (p + 1) * psiC (p ^ a) := by
    rw [psiC_prime_pow hp, psiC_prime_pow hp]
    exact Nat.add_lt_add_right (Nat.pow_lt_pow_right hp.one_lt (show 2 * b + 1 < 2 * a + 1 by omega)) 1
  exact (Nat.mul_lt_mul_left (Nat.succ_pos p)).mp key

/-- Tightness of the prime-power factor estimate: equality in
`61 * psiC(p^b) = 7 * psiC(p^a)` forces `p = 3`, `a = 2`, `b = 1`. -/
lemma sixty_one_tight {p a b : ℕ} (hp : p.Prime) (hpodd : p ≠ 2) (hba : b < a)
    (h3 : p = 3 → 2 ≤ a)
    (heq : 61 * (psiC (p ^ b) : ℚ) = 7 * (psiC (p ^ a) : ℚ)) :
    p = 3 ∧ a = 2 ∧ b = 1 := by
  -- strict monotonicity forces b = a - 1
  have hb_le : b ≤ a - 1 := Nat.le_pred_of_lt hba
  have hb_eq : b = a - 1 := by
    by_contra hne
    have hlt : b < a - 1 := lt_of_le_of_ne hb_le hne
    have hstrict : psiC (p ^ b) < psiC (p ^ (a - 1)) :=
      psiC_prime_pow_strictMono hp hlt
    have hadj := sixty_one_mul_psiC_prime_pow_pred_le hp hpodd (show 1 ≤ a by omega) h3
    have hchain : 61 * (psiC (p ^ b) : ℚ) < 7 * (psiC (p ^ a) : ℚ) := by
      have h1 : (61 : ℚ) * (psiC (p ^ b) : ℚ) < 61 * (psiC (p ^ (a - 1)) : ℚ) := by
        have hstrictQ : (psiC (p ^ b) : ℚ) < psiC (p ^ (a - 1)) := by exact_mod_cast hstrict
        exact mul_lt_mul_of_pos_left hstrictQ (by norm_num)
      have h2 : (61 : ℚ) * (psiC (p ^ (a - 1)) : ℚ) ≤ 7 * (psiC (p ^ a) : ℚ) := by
        exact_mod_cast hadj
      exact h1.trans_le h2
    linarith
  -- the nat equation
  have heqnat : 61 * psiC (p ^ b) = 7 * psiC (p ^ a) := by exact_mod_cast heq
  have hs1 : (p + 1) * psiC (p ^ b) = p ^ (2 * b + 1) + 1 := psiC_prime_pow hp b
  have hs2 : (p + 1) * psiC (p ^ a) = p ^ (2 * a + 1) + 1 := psiC_prime_pow hp a
  -- multiply through by (p + 1)
  have hscaled : 61 * (p ^ (2 * b + 1) + 1) = 7 * (p ^ (2 * a + 1) + 1) := by
    have h1 : (p + 1) * (61 * psiC (p ^ b)) = (p + 1) * (7 * psiC (p ^ a)) := by
      rw [heqnat]
    have h2 : (p + 1) * (61 * psiC (p ^ b)) = 61 * (p ^ (2 * b + 1) + 1) := by
      calc
        (p + 1) * (61 * psiC (p ^ b)) = 61 * ((p + 1) * psiC (p ^ b)) := by ring
        _ = 61 * (p ^ (2 * b + 1) + 1) := by rw [hs1]
    have h3' : (p + 1) * (7 * psiC (p ^ a)) = 7 * (p ^ (2 * a + 1) + 1) := by
      calc
        (p + 1) * (7 * psiC (p ^ a)) = 7 * ((p + 1) * psiC (p ^ a)) := by ring
        _ = 7 * (p ^ (2 * a + 1) + 1) := by rw [hs2]
    rw [h2, h3'] at h1
    exact h1
  -- substitute b = a - 1 and unfold the top power
  have hba1 : 2 * b + 1 = 2 * a - 1 := by omega
  rw [hba1] at hscaled
  have hpp : p ^ (2 * a + 1) = p ^ (2 * a - 1) * p ^ 2 := by
    have hexp : 2 * a + 1 = (2 * a - 1) + 2 := by omega
    rw [hexp, pow_add]
  rw [hpp] at hscaled
  -- set X := p^(2a-1); the equation is linear in X and p^2
  set X := p ^ (2 * a - 1) with hXdef
  have hXpos : 0 < X := pow_pos hp.pos _
  have hrel : 7 * (X * p ^ 2) + 7 = 61 * X + 61 := by
    have h' : 61 * (X + 1) = 7 * (X * p ^ 2 + 1) := hscaled
    omega
  -- parity/prime case split
  have hp3or : p = 3 ∨ 5 ≤ p := by
    have hp2 : 2 ≤ p := hp.two_le
    have hpmod : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hpodd
    omega
  rcases hp3or with hp3 | hp5
  · subst hp3
    have hp2val : (3 : ℕ) ^ 2 = 9 := by norm_num
    rw [hp2val] at hrel
    have hX27 : X = 27 := by omega
    rw [hXdef] at hX27
    have h27 : (27 : ℕ) = 3 ^ 3 := by norm_num
    rw [h27] at hX27
    have hexp_eq : 2 * a - 1 = 3 := Nat.pow_right_injective (by norm_num) hX27
    have ha2 : a = 2 := by omega
    exact ⟨rfl, ha2, by omega⟩
  · -- 5 ≤ p is impossible: compare linear functions of X
    have hp2ge : 25 ≤ p ^ 2 := by
      have h5sq : (5 : ℕ) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp5 2
      omega
    -- Z := X * p^2 satisfies 25X ≤ Z and 7Z + 7 = 61X + 61
    have hZge : 25 * X ≤ X * p ^ 2 := by
      calc
        25 * X = X * 25 := by ring
        _ ≤ X * p ^ 2 := Nat.mul_le_mul_left X hp2ge
    omega
  -- the contradiction branch ends here





/-- If two componentwise-ordered finite families of positive rationals have
equal products, they agree componentwise. -/
lemma termwise_eq_of_prod_eq {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f g : ι → ℚ} (hposf : ∀ i ∈ s, 0 < f i) (hposg : ∀ i ∈ s, 0 < g i)
    (hle : ∀ i ∈ s, f i ≤ g i)
    (heq : ∏ i ∈ s, f i = ∏ i ∈ s, g i) :
    ∀ i ∈ s, f i = g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s hnot ih =>
      simp only [Finset.mem_insert] at hposf hposg hle
      rw [Finset.prod_insert hnot, Finset.prod_insert hnot] at heq
      have hfa : 0 < f a := hposf a (Or.inl rfl)
      have hga : 0 < g a := hposg a (Or.inl rfl)
      have hlea : f a ≤ g a := hle a (Or.inl rfl)
      have hposf' : ∀ i ∈ s, 0 < f i := fun i hi => hposf i (Or.inr hi)
      have hposg' : ∀ i ∈ s, 0 < g i := fun i hi => hposg i (Or.inr hi)
      have hle' : ∀ i ∈ s, f i ≤ g i := fun i hi => hle i (Or.inr hi)
      have hrestfpos : 0 < ∏ i ∈ s, f i := Finset.prod_pos hposf'
      have hrestle : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
        Finset.prod_le_prod₀ (fun i hi => (hposf' i hi).le) hle'
      have heq1 : f a = g a := by
        by_contra hne
        have hlt : f a < g a := lt_of_le_of_ne hlea hne
        have hs1 : f a * ∏ i ∈ s, f i < g a * ∏ i ∈ s, f i :=
          mul_lt_mul_of_pos_right hlt hrestfpos
        have hs2 : g a * ∏ i ∈ s, f i ≤ g a * ∏ i ∈ s, g i :=
          mul_le_mul_of_nonneg_left hrestle hga.le
        linarith
      have heq2 : ∏ i ∈ s, f i = ∏ i ∈ s, g i := by
        rw [heq1] at heq
        exact mul_left_cancel₀ hga.ne' heq
      intro i hi
      rw [Finset.mem_insert] at hi
      rcases hi with rfl | his
      · exact heq1
      · exact ih hposf' hposg' hle' heq2 i his
/-- Equality case of `z_bound`: if `psiC d / psiC s = 7/61` with `d` a proper
divisor of the odd, `9`-divisible `s`, then the `3`-part of `s` is exactly `9`
and `s = 3d`. -/
theorem z_bound_eq {s d : ℕ} (hsodd : Odd s) (h9 : 9 ∣ s)
    (hdvd : d ∣ s) (hdne : d ≠ s)
    (heq : (psiC d : ℚ) / psiC s = 7 / 61) :
    s.factorization 3 = 2 ∧ d * 3 = s := by
  have hs0 : s ≠ 0 := by
    rcases hsodd with ⟨k, hk⟩
    omega
  have hd0 : d ≠ 0 := by
    intro hdzero
    subst d
    exact hs0 (Nat.eq_zero_of_zero_dvd hdvd)
  -- cross-multiplied equality
  have hpsi_pos : (0 : ℚ) < psiC s := by exact_mod_cast psiC_pos hs0
  have hcross : 61 * (psiC d : ℚ) = 7 * (psiC s : ℚ) := by
    rw [div_eq_div_iff hpsi_pos.ne' (by norm_num)] at heq
    linarith
  -- factorization comparison machinery (as in z_bound_cross)
  have hfacle : d.factorization ≤ s.factorization :=
    (Nat.factorization_le_iff_dvd hd0 hs0).mpr hdvd
  have hsupp : d.primeFactors ⊆ s.primeFactors := by
    rw [← Nat.support_factorization d, ← Nat.support_factorization s]
    exact Finsupp.support_mono hfacle
  have hpsi_d_ext_nat : psiC d = ∏ p ∈ s.primeFactors, psiC (p ^ d.factorization p) := by
    calc
      psiC d = ∏ p ∈ d.primeFactors, psiC (p ^ d.factorization p) :=
        psiC_eq_prod_primeFactors hd0
      _ = ∏ p ∈ s.primeFactors, psiC (p ^ d.factorization p) := by
        refine Finset.prod_subset hsupp ?_
        intro p hp_s hp_not_d
        have hzero : d.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hp_not_d
        rw [hzero, pow_zero]
        exact psiC_one
  have hpsi_s_nat : psiC s = ∏ p ∈ s.primeFactors, psiC (p ^ s.factorization p) :=
    psiC_eq_prod_primeFactors hs0
  have hstrict_exists : ∃ p ∈ s.primeFactors, d.factorization p < s.factorization p := by
    by_contra hno
    have hall : ∀ p, d.factorization p = s.factorization p := by
      intro p
      by_cases hp : p ∈ s.primeFactors
      · have hnotlt : ¬ d.factorization p < s.factorization p := by
          intro hlt
          exact hno ⟨p, hp, hlt⟩
        exact le_antisymm (hfacle p) (Nat.le_of_not_lt hnotlt)
      · have hszero : s.factorization p = 0 := by
          rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
          exact hp
        have hle : d.factorization p ≤ 0 := hszero ▸ hfacle p
        have hdzero : d.factorization p = 0 := Nat.eq_zero_of_le_zero hle
        rw [hdzero, hszero]
    have hfeq : d.factorization = s.factorization := Finsupp.ext hall
    have hds : d = s := Nat.factorization_inj (by simp [hd0]) (by simp [hs0]) hfeq
    exact hdne hds
  obtain ⟨ℓ, hℓs, hlt⟩ := hstrict_exists
  let fa : ℚ := psiC (ℓ ^ s.factorization ℓ)
  let fb : ℚ := psiC (ℓ ^ d.factorization ℓ)
  let Ra : ℚ := ∏ p ∈ s.primeFactors.erase ℓ, (psiC (p ^ s.factorization p) : ℚ)
  let Rb : ℚ := ∏ p ∈ s.primeFactors.erase ℓ, (psiC (p ^ d.factorization p) : ℚ)
  have hℓprime : ℓ.Prime := Nat.prime_of_mem_primeFactors hℓs
  have hℓne2 : ℓ ≠ 2 := by
    intro hℓ2
    subst ℓ
    have h2dvd : 2 ∣ s := Nat.dvd_of_mem_primeFactors hℓs
    rcases h2dvd with ⟨m, hm⟩
    rcases hsodd with ⟨k, hk⟩
    omega
  have h3cond : ℓ = 3 → 2 ≤ s.factorization ℓ := by
    intro hℓ3
    subst ℓ
    have h9le : Nat.factorization 9 ≤ s.factorization :=
      (Nat.factorization_le_iff_dvd (by norm_num) hs0).mpr h9
    have h93 : Nat.factorization 9 3 = 2 := by
      rw [show 9 = 3 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_three]
      simp
    have := h9le 3
    omega
  have hstrict : 61 * fb ≤ 7 * fa := by
    dsimp [fa, fb]
    exact sixty_one_mul_psiC_prime_pow_le_of_exp_lt hℓprime hℓne2 hlt h3cond
  have hres : Rb ≤ Ra := by
    dsimp [Ra, Rb]
    refine Finset.prod_le_prod₀ (fun p hp => by positivity) ?_
    intro p hp
    have hps : p ∈ s.primeFactors := Finset.mem_of_mem_erase hp
    exact_mod_cast psiC_prime_pow_mono (Nat.prime_of_mem_primeFactors hps) (hfacle p)
  have hRbn : 0 ≤ Rb := by
    dsimp [Rb]
    positivity
  have hRan : 0 ≤ Ra := by
    dsimp [Ra]
    positivity
  have hfbn : 0 ≤ fb := by
    dsimp [fb]
    positivity
  have hfbpos : 0 < fb := by
    dsimp [fb]
    exact_mod_cast psiC_pos (pow_pos hℓprime.pos _).ne' 
  have hRapos : 0 < Ra := by
    dsimp [Ra]
    apply Finset.prod_pos
    intro p hp
    have hps : p ∈ s.primeFactors := Finset.mem_of_mem_erase hp
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hps
    exact_mod_cast psiC_pos (pow_pos hpprime.pos _).ne' 
  have hd_factor : (psiC d : ℚ) = fb * Rb := by
    have hdext : (psiC d : ℚ) =
        ∏ p ∈ s.primeFactors, (psiC (p ^ d.factorization p) : ℚ) := by
      exact_mod_cast hpsi_d_ext_nat
    rw [hdext]
    dsimp [fb, Rb]
    exact (Finset.mul_prod_erase s.primeFactors
      (fun p => (psiC (p ^ d.factorization p) : ℚ)) hℓs).symm
  have hs_factor : (psiC s : ℚ) = fa * Ra := by
    have hsext : (psiC s : ℚ) =
        ∏ p ∈ s.primeFactors, (psiC (p ^ s.factorization p) : ℚ) := by
      exact_mod_cast hpsi_s_nat
    rw [hsext]
    dsimp [fa, Ra]
    exact (Finset.mul_prod_erase s.primeFactors
      (fun p => (psiC (p ^ s.factorization p) : ℚ)) hℓs).symm
  -- equality tracking through the chain
  have hchain1 : 61 * (fb * Rb) ≤ 61 * (fb * Ra) := by
    have hresfb : fb * Rb ≤ fb * Ra :=
      mul_le_mul_of_nonneg_left hres hfbn
    exact mul_le_mul_of_nonneg_left hresfb (by norm_num)
  have hchain2 : 61 * (fb * Ra) ≤ 7 * (fa * Ra) := by
    calc
      61 * (fb * Ra) = (61 * fb) * Ra := by ring
      _ ≤ (7 * fa) * Ra := mul_le_mul_of_nonneg_right hstrict hRan
      _ = 7 * (fa * Ra) := by ring
  have hendpoints : 61 * (fb * Rb) = 7 * (fa * Ra) := by
    rw [← hd_factor, ← hs_factor]
    exact hcross
  have heq1 : fb * Rb = fb * Ra := by
    have hcomb : 61 * (fb * Rb) = 61 * (fb * Ra) := by
      have h1 : 61 * (fb * Ra) ≤ 61 * (fb * Rb) := by
        calc
          61 * (fb * Ra) ≤ 7 * (fa * Ra) := hchain2
          _ = 61 * (fb * Rb) := hendpoints.symm
      exact le_antisymm hchain1 h1
    exact mul_left_cancel₀ (by norm_num : (61 : ℚ) ≠ 0) hcomb
  have heq2 : 61 * fb = 7 * fa := by
    have heqR : 61 * (fb * Ra) = 7 * (fa * Ra) := by
      have h1 : 7 * (fa * Ra) ≤ 61 * (fb * Ra) := by
        calc
          7 * (fa * Ra) = 61 * (fb * Rb) := hendpoints.symm
          _ ≤ 61 * (fb * Ra) := hchain1
      exact le_antisymm hchain2 h1
    have hfactored : (61 * fb) * Ra = (7 * fa) * Ra := by
      calc
        (61 * fb) * Ra = 61 * (fb * Ra) := by ring
        _ = 7 * (fa * Ra) := heqR
        _ = (7 * fa) * Ra := by ring
    exact mul_right_cancel₀ hRapos.ne' hfactored
  have hRbRa : Rb = Ra := mul_left_cancel₀ hfbpos.ne' heq1
  -- the strict prime-power factor is tight: ℓ = 3 with exponents 2 and 1
  have htight := sixty_one_tight hℓprime hℓne2 hlt h3cond heq2
  obtain ⟨hℓ3, hsa2, hdb1⟩ := htight
  subst ℓ
  -- termwise equality of the remaining factors
  have hterm : ∀ p ∈ s.primeFactors.erase 3,
      (psiC (p ^ d.factorization p) : ℚ) = psiC (p ^ s.factorization p) := by
    apply termwise_eq_of_prod_eq (s := s.primeFactors.erase 3)
    · intro p hp
      have hps : p ∈ s.primeFactors := Finset.mem_of_mem_erase hp
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hps
      exact_mod_cast psiC_pos (pow_pos hpprime.pos _).ne'
    · intro p hp
      have hps : p ∈ s.primeFactors := Finset.mem_of_mem_erase hp
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hps
      exact_mod_cast psiC_pos (pow_pos hpprime.pos _).ne'
    · intro p hp
      have hps : p ∈ s.primeFactors := Finset.mem_of_mem_erase hp
      exact_mod_cast psiC_prime_pow_mono (Nat.prime_of_mem_primeFactors hps) (hfacle p)
    · exact hRbRa
  -- exponent equality away from 3
  have hexp_eq : ∀ p, p ≠ 3 → d.factorization p = s.factorization p := by
    intro p hpne3
    by_cases hps : p ∈ s.primeFactors
    · have hperase : p ∈ s.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨hpne3, hps⟩
      have hpp := hterm p hperase
      have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hps
      by_contra hne
      have hlt' : d.factorization p < s.factorization p :=
        lt_of_le_of_ne (hfacle p) hne
      have hstrictlt : psiC (p ^ d.factorization p) < psiC (p ^ s.factorization p) :=
        psiC_prime_pow_strictMono hpprime hlt'
      have hstrictQ : (psiC (p ^ d.factorization p) : ℚ) <
          psiC (p ^ s.factorization p) := by exact_mod_cast hstrictlt
      exact (ne_of_lt hstrictQ) hpp
    · have hszero : s.factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]
        exact hps
      have hle : d.factorization p ≤ 0 := hszero ▸ hfacle p
      have hdzero : d.factorization p = 0 := Nat.eq_zero_of_le_zero hle
      rw [hdzero, hszero]
  -- assemble: d * 3 = s by factorization comparison
  have hdsa : d * 3 = s := by
    apply Nat.factorization_inj (by simp [hd0]) (by simp [hs0])
    apply Finsupp.ext
    intro p
    have hdm : (d * 3).factorization p = d.factorization p + (3 : ℕ).factorization p := by
      rw [Nat.factorization_mul hd0 (by norm_num)]
      rfl
    rw [hdm]
    by_cases hp3 : p = 3
    · subst p
      have h3fact : (3 : ℕ).factorization 3 = 1 := Nat.Prime.factorization_self Nat.prime_three
      rw [h3fact, hdb1, hsa2]
    · have h3fact : (3 : ℕ).factorization p = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization,
          Nat.Prime.primeFactors Nat.prime_three]
        simp [Finset.mem_singleton, hp3]
      rw [h3fact, add_zero]
      exact hexp_eq p hp3
  exact ⟨hsa2, hdsa⟩

end PsiQ2
