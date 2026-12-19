import PsiQ2.Q3.Main
import PsiQ2.Q3.Assembly
import PsiQ2.Q3.Extremal
import PsiQ2.Parametric.Bounds
import PsiQ2.General.SemidirectIdentities
import PsiQ2.General.PrimeIndex
import Mathlib.GroupTheory.SemidirectProduct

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

universe u

/-- **The extremal shape**: `G` is the direct product of the order-`63`
extremal group with a cyclic group of order coprime to `63`.  The isomorphism
is universe-polymorphic: `G63` and the cyclic factor live in `Type 0`, while
`G` may live in any universe. -/
def IsExtremal63 (G : Type*) [Group G] : Prop :=
  ∃ m : ℕ, 0 < m ∧ Nat.Coprime m 63 ∧
    Nonempty (G ≃* (G63 × Multiplicative (ZMod m)))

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

section ConjAct

variable {G : Type*} [Group G] [Fintype G]


/-- The conjugation action of a complement on a normal subgroup, as a
homomorphism out of the complement. -/
noncomputable def conjAct (P F : Subgroup G) [P.Normal] : F →* MulAut P :=
  (MulAut.conjNormal (G := G) (H := P)).comp F.subtype

lemma conjAct_apply_coe (P F : Subgroup G) [P.Normal] (f : F) (x : P) :
    ((conjAct P F f) x : G) = (f : G) * (x : G) * (f : G)⁻¹ := by
  rw [conjAct, MonoidHom.comp_apply]
  have := MulAut.conjNormal_apply (H := P) (f : G) x
  rw [← this]
  rfl

/-- The conjugation action is trivial exactly on the centraliser. -/
lemma conjAct_eq_one_iff_mem_centralizerIn {P F : Subgroup G} [P.Normal] (f : F) :
    conjAct P F f = 1 ↔ f ∈ centralizerIn P F := by
  rw [mem_centralizerIn]
  constructor
  · intro h x
    have hx : (conjAct P F f) x = x := by rw [h]; rfl
    have hxco := congrArg Subtype.val hx
    rw [conjAct_apply_coe] at hxco
    calc
      (x : G) * (f : G) = ((f : G) * (x : G) * (f : G)⁻¹) * (f : G) := by
        conv_lhs => rw [← hxco]
      _ = (f : G) * (x : G) := by group
  · intro h
    apply DFunLike.ext
    intro x
    apply Subtype.ext
    rw [conjAct_apply_coe]
    have hcomm : (x : G) * (f : G) = (f : G) * (x : G) := h x
    calc
      (f : G) * (x : G) * (f : G)⁻¹ = (x : G) * (f : G) * (f : G)⁻¹ := by rw [← hcomm]
      _ = (x : G) := by group

/-- The kernel of the conjugation action is the centraliser subgroup. -/
lemma conjAct_ker_eq_centralizerIn (P F : Subgroup G) [P.Normal] :
    (conjAct P F).ker = centralizerIn P F := by
  ext f
  rw [MonoidHom.mem_ker, conjAct_eq_one_iff_mem_centralizerIn]



/-- The semidirect-product isomorphism for a complement, using the
conjugation action `conjAct` directly. -/
noncomputable def mulEquivSemidirectConjAct {P F : Subgroup G} [P.Normal]
    (hcomp : Subgroup.IsComplement' P F) :
    (P ⋊[conjAct P F] F) ≃* G := by
  let mhom : (P ⋊[conjAct P F] F) →* G :=
    { toFun := fun x => (x.1 : G) * (x.2 : G)
      map_one' := by simp
      map_mul' := by
        intro x y
        simp only [SemidirectProduct.mul_def]
        have hconj : ((conjAct P F x.2) y.1 : G) =
            (x.2 : G) * (y.1 : G) * (x.2 : G)⁻¹ :=
          conjAct_apply_coe P F x.2 y.1
        calc
          ((x.1 : G) * ((conjAct P F x.2) y.1 : G)) * ((x.2 : G) * (y.2 : G))
              = (x.1 : G) * ((x.2 : G) * (y.1 : G) * (x.2 : G)⁻¹) *
                  ((x.2 : G) * (y.2 : G)) := by rw [hconj]
          _ = ((x.1 : G) * (x.2 : G)) * ((y.1 : G) * (y.2 : G)) := by group }
  exact MulEquiv.ofBijective mhom
    ((SemidirectProduct.equivProd.bijective_comp _).mpr hcomp)


end ConjAct


/-- Non-strict variant of `small_index`: the strictness of the final index
bound is recovered from the coefficient slack `(r+1) < 2r·(2037/2623)`. -/
theorem small_index_of_ge (G : Type*) [Group G] [Fintype G] {r : ℕ}
    (h3 : (Fintype.card G).minFac = 3)
    (hr : (Fintype.card G).maxPrimeFac = r)
    (hge : (679 / 2623 : ℚ) ≤ psiRatio G) :
    ∃ x : G, (Fintype.card G : ℚ) / orderOf x < 2 * (r : ℚ) := by
  let n : ℕ := Fintype.card G
  have hn0 : n ≠ 0 := by
    dsimp [n]
    exact Fintype.card_ne_zero
  have hn1_ne : n ≠ 1 := by
    intro hn1
    change n.minFac = 3 at h3
    rw [hn1] at h3
    norm_num at h3
  have h3dvd : 3 ∣ n := by
    dsimp [n] at h3 ⊢
    rw [← h3]
    exact Nat.minFac_dvd _
  have hn1 : 1 < n := by
    exact lt_of_lt_of_le (by norm_num) (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h3dvd)
  have hpsiC_pos : (0 : ℚ) < psiC n := by
    exact_mod_cast psiC_pos hn0
  have hbig' : (679 / 2623 : ℚ) * psiC n ≤ psi G := by
    have hge0 := hge
    dsimp [psiRatio, n] at hge0
    exact (le_div_iff₀ hpsiC_pos).mp hge0
  have hlower0 := psiC_lower (n := n) hn1
  dsimp [n] at hlower0
  rw [h3, hr] at hlower0
  have hscaled : (679 / 2623 : ℚ) * ((3 : ℚ) * (n : ℚ) ^ 2 / (r + 1)) ≤ psi G := by
    have hconstpos : (0 : ℚ) < 679 / 2623 := by norm_num
    have hle := mul_le_mul_of_nonneg_left hlower0 hconstpos.le
    exact hle.trans hbig'
  have hnavg : (n : ℚ) * ((2037 / 2623 : ℚ) * (n : ℚ) / (r + 1)) ≤ psi G := by
    have hrewrite : (679 / 2623 : ℚ) * ((3 : ℚ) * (n : ℚ) ^ 2 / (r + 1)) =
        (n : ℚ) * ((2037 / 2623 : ℚ) * (n : ℚ) / (r + 1)) := by
      ring
    rwa [hrewrite] at hscaled
  have hsum_cast : (psi G : ℚ) = ∑ x : G, (orderOf x : ℚ) := by
    dsimp [psi]
    exact_mod_cast rfl
  have hnpos : (0 : ℚ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have hrprime : r.Prime := by
    have hmaxprime := Nat.prime_maxPrimeFac_of_one_lt (n := n) hn1
    change n.maxPrimeFac = r at hr
    rw [← hr]
    exact hmaxprime
  have hrge2 : (2 : ℚ) ≤ r := by exact_mod_cast hrprime.two_le
  have hr1pos : (0 : ℚ) < (r : ℚ) + 1 := by positivity
  set mean : ℚ := (2037 / 2623 : ℚ) * (n : ℚ) / (r + 1) with hmean
  have hex : ∃ x : G, mean ≤ (orderOf x : ℚ) := by
    by_contra hnone
    push_neg at hnone
    have hslt : ∑ x : G, (orderOf x : ℚ) < ∑ x : G, mean := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro x _
      exact hnone x
    have hsumconst : ∑ x : G, mean = (n : ℚ) * mean := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [hsumconst] at hslt
    rw [← hsum_cast] at hslt
    linarith
  obtain ⟨x, hx⟩ := hex
  refine ⟨x, ?_⟩
  have hxpos : (0 : ℚ) < orderOf x := by
    exact_mod_cast orderOf_pos x
  have hmeanpos : (0 : ℚ) < mean := by
    rw [hmean]
    positivity
  -- orderOf x ≥ mean ⟹ n/orderOf x ≤ n/mean
  have hdivle : (n : ℚ) / orderOf x ≤ (n : ℚ) / mean := by
    apply div_le_div_of_nonneg_left hnpos.le hmeanpos hx
  -- n/mean = (r+1)·2623/2037 which is strictly below 2r
  have hneval : (n : ℚ) / mean = (r + 1) * (2623 / 2037 : ℚ) := by
    rw [hmean]
    field_simp
  have hcoeff : (r + 1 : ℚ) * (2623 / 2037) < 2 * (r : ℚ) := by
    have h1 : ((r : ℚ) + 1) * 2623 < 2 * (r : ℚ) * 2037 := by nlinarith [hrge2]
    linarith
  rw [hneval] at hdivle
  exact lt_of_le_of_lt hdivle hcoeff

/-- Non-strict-index natural form. -/
theorem exists_zpowers_index_lt_two_of_large_ratio_of_ge {G : Type*} [Group G] [Fintype G]
    {r : ℕ}
    (h3 : (Fintype.card G).minFac = 3)
    (hr : (Fintype.card G).maxPrimeFac = r)
    (hge : (679 / 2623 : ℚ) ≤ psiRatio G) :
    ∃ x : G, (Subgroup.zpowers x).index < 2 * r := by
  obtain ⟨x, hxrat⟩ := small_index_of_ge G h3 hr hge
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
  have hq : (C.index : ℚ) < 2 * (r : ℚ) := by
    rwa [hcast]
  exact_mod_cast hq



/-- **Abstract form of the uniqueness theorem**: a semidirect product of a
cyclic group of order `7` by a cyclic group of order `9` acting with kernel
of order `3` is isomorphic to `G63`, with no explicit reference to the `ZMod`
models. -/
theorem semidirect_63_unique_of_cyclic {N H : Type*} [Group N] [Group H]
    [Fintype N] [Fintype H]
    (φ : H →* MulAut N) [IsCyclic N] (hcardN : Nat.card N = 7)
    [IsCyclic H] (hcardH : Nat.card H = 9) (hker : Nat.card φ.ker = 3) :
    Nonempty ((N ⋊[φ] H) ≃* G63) := by
  have hc7 : Nat.card C7 = 7 := by simp [C7]
  have hc9 : Nat.card C9 = 9 := by simp [C9]
  let iN : N ≃* C7 := mulEquivOfCyclicCardEq (hcardN.trans hc7.symm)
  let iH : H ≃* C9 := mulEquivOfCyclicCardEq (hcardH.trans hc9.symm)
  -- the transported action on the standard models
  let φ' : C9 →* MulAut C7 :=
    (MulAut.congr iN).toMonoidHom.comp (φ.comp iH.symm.toMonoidHom)
  -- key cardinality fact: the generator image has order 3
  have hgenH : orderOf (iH.symm c9gen) = 9 := by
    rw [MulEquiv.orderOf_eq]
    exact orderOf_c9gen
  have hztop : Subgroup.zpowers (iH.symm c9gen) = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hgenH, hcardH]
  have hrangeph : φ.range = Subgroup.zpowers (φ (iH.symm c9gen)) := by
    rw [MonoidHom.range_eq_map, ← hztop, MonoidHom.map_zpowers]
  have hcardrange : Nat.card φ.range = 3 := by
    have hcard := Subgroup.card_ker_mul_card_range φ
    rw [hker, hcardH] at hcard
    omega
  have hord3 : orderOf (φ (iH.symm c9gen)) = 3 := by
    have h := hrangeph
    rw [hrangeph, Nat.card_zpowers] at hcardrange
    exact hcardrange
  have hord' : orderOf (φ' c9gen) = 3 := by
    have hcmp : φ' c9gen = (MulAut.congr iN) (φ (iH.symm c9gen)) := by
      simp [φ']
    rw [hcmp]
    exact (MulEquiv.orderOf_eq (MulAut.congr iN) _).trans hord3
  have hker' : Nat.card φ'.ker = 3 := by
    have hcard := Subgroup.card_ker_mul_card_range φ'
    rw [range_eq_zpowers_apply, Nat.card_zpowers, hord', hc9] at hcard
    omega
  obtain ⟨e⟩ := semidirect_63_unique φ' hker'
  exact ⟨(SemidirectProduct.congr' iN iH).trans e⟩



/-- The left inclusion action for the splitting lemma. -/
noncomputable def inlAction {N H₁ H₂ : Type*} [Group N] [Group H₁] [Group H₂]
    (φ : H₁ × H₂ →* MulAut N) : H₁ →* MulAut N where
  toFun := fun h₁ => φ (h₁, 1)
  map_one' := map_one φ
  map_mul' := by
    intro a b
    rw [← map_mul φ]
    congr 1
    exact Prod.ext rfl ((one_mul 1).symm)

/-- **Splitting lemma**: if the second factor of a direct product acts
trivially, the semidirect product splits as a direct product of the restricted
semidirect product with the trivially-acting factor. -/
noncomputable def semidirectProdSplit {N H₁ H₂ : Type*} [Group N] [Group H₁] [Group H₂]
    (φ : H₁ × H₂ →* MulAut N) (htriv : ∀ h₂ : H₂, φ (1, h₂) = 1) :
    (N ⋊[φ] (H₁ × H₂)) ≃* (N ⋊[inlAction φ] H₁) × H₂ where
  toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  invFun := fun x => ⟨x.1.1, (x.1.2, x.2)⟩
  left_inv := fun x => rfl
  right_inv := fun x => rfl
  map_mul' := by
    intro x y
    have hact : ∀ h₁ h₂, φ (h₁, h₂) = inlAction φ h₁ := by
      intro h₁ h₂
      have hdecomp : (h₁, h₂) = (h₁, 1) * ((1, h₂) : H₁ × H₂) := by
        exact Prod.ext (mul_one h₁).symm (one_mul h₂).symm
      rw [hdecomp, map_mul, htriv h₂, mul_one]
      rfl
    obtain ⟨xn, xg⟩ := x
    obtain ⟨xg1, xg2⟩ := xg
    obtain ⟨yn, yg⟩ := y
    obtain ⟨yg1, yg2⟩ := yg
    apply Prod.ext
    · apply SemidirectProduct.ext
      · show xn * φ (xg1, xg2) yn = xn * inlAction φ xg1 yn
        rw [hact xg1 xg2]
      · rfl
    · rfl

section Step4Extremal

variable {G : Type*} [Group G] [Fintype G]

/-- The conjugation action of the complement generator has order exactly `3`
when the centraliser has index `3`. -/
theorem orderOf_conjAct_gen_eq_three' {P F : Subgroup G} [P.Normal]
    (hZ3 : Nat.card (centralizerIn P F) * 3 = Nat.card F)
    {y : F} (hy : Subgroup.zpowers y = ⊤) :
    orderOf (conjAct P F y) = 3 := by
  have hker : (conjAct P F).ker = centralizerIn P F := conjAct_ker_eq_centralizerIn P F
  have hcard := Subgroup.card_ker_mul_card_range (conjAct P F)
  rw [hker] at hcard
  have hZpos : 0 < Nat.card (centralizerIn P F) := Nat.card_pos
  have hrange3 : Nat.card (conjAct P F).range = 3 := by
    have e1 : Nat.card (centralizerIn P F) * Nat.card (conjAct P F).range =
        Nat.card (centralizerIn P F) * 3 := by
      rw [hcard, hZ3]
    exact Nat.mul_left_cancel hZpos e1
  have hrange : (conjAct P F).range = Subgroup.zpowers (conjAct P F y) := by
    rw [MonoidHom.range_eq_map, ← hy, MonoidHom.map_zpowers]
  rw [hrange, Nat.card_zpowers] at hrange3
  exact hrange3

/-- **The extremal assembly in the noncentralising case.** -/
theorem step4b_extremal {P F : Subgroup G} [P.Normal] [IsCyclic P]
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hcardP7 : Nat.card P = 7)
    (hcycF : IsCyclic F)
    (hZ3 : Nat.card (centralizerIn P F) * 3 = Nat.card F)
    (hfact3 : (Nat.card F).factorization 3 = 2)
    (h9F : 9 ∣ Nat.card F) :
    ∃ m : ℕ, 0 < m ∧ Nat.Coprime m 63 ∧
      Nonempty (G ≃* (G63 × Multiplicative (ZMod m))) := by
  classical
  -- ## Cardinality arithmetic for `m`
  have hcardFpos : 0 < Nat.card F := Nat.card_pos
  have h9le : 9 ≤ Nat.card F := Nat.le_of_dvd hcardFpos h9F
  set m : ℕ := Nat.card F / 9 with hm
  have hmpos : 0 < m := Nat.div_pos h9le (by norm_num)
  have hmne : m ≠ 0 := hmpos.ne'
  have hcardF9m : Nat.card F = 9 * m := by
    rw [hm]
    exact (Nat.mul_div_cancel' h9F).symm
  have hnot3 : ¬ 3 ∣ m := by
    intro h3m
    obtain ⟨t, ht⟩ := h3m
    have h27 : 27 ∣ Nat.card F := by
      refine ⟨t, ?_⟩
      rw [hcardF9m, ht]
      ring
    have hle3 : 3 ≤ (Nat.card F).factorization 3 := by
      have hne : Nat.card F ≠ 0 := by omega
      exact (Nat.prime_three.pow_dvd_iff_le_factorization hne).mp h27
    omega
  have hcop3m : Nat.Coprime 3 m := Nat.prime_three.coprime_iff_not_dvd.mpr hnot3
  have hnot7 : ¬ 7 ∣ m := by
    intro h7m
    have h7F : 7 ∣ Nat.card F := by
      rw [hcardF9m]
      exact dvd_mul_of_dvd_right h7m 9
    have hcop7 : Nat.Coprime 7 (Nat.card F) := hcardP7 ▸ hcop
    exact (Nat.prime_seven.coprime_iff_not_dvd.mp hcop7) h7F
  have hcopm63 : Nat.Coprime m 63 := by
    have h9cop : Nat.Coprime m 9 := (hcop3m.symm.pow_right 2)
    have h7cop : Nat.Coprime m 7 :=
      (Nat.prime_seven.coprime_iff_not_dvd.mpr hnot7).symm
    have h := h9cop.mul_right h7cop
    norm_num at h ⊢
    exact h
  refine ⟨m, hmpos, hcopm63, ?_⟩
  -- ## The cyclic structure of `F`
  obtain ⟨y, hy⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcycF
  have hordy : orderOf y = 9 * m := by
    have h1 : orderOf y = Nat.card (Subgroup.zpowers y) := (Nat.card_zpowers y).symm
    rw [hy] at h1
    rw [h1, Subgroup.card_top, hcardF9m]
  have hordym : orderOf (y ^ m) = 9 := by
    rw [orderOf_pow' y hmne, hordy]
    have hgcd : Nat.gcd (9 * m) m = m := Nat.gcd_eq_right (dvd_mul_left m 9)
    rw [hgcd, mul_comm 9 m]
    exact Nat.mul_div_cancel_left 9 hmpos
  have hordy9 : orderOf (y ^ 9) = m := by
    rw [orderOf_pow' y (by norm_num), hordy]
    have hgcd : Nat.gcd (9 * m) 9 = 9 := Nat.gcd_eq_right (dvd_mul_right 9 m)
    rw [hgcd, mul_comm 9 m]
    exact Nat.mul_div_cancel m (by norm_num : 0 < 9)
  set A' : Subgroup F := Subgroup.zpowers (y ^ m) with hA'
  set B' : Subgroup F := Subgroup.zpowers (y ^ 9) with hB'
  have hcardA' : Nat.card A' = 9 := by
    rw [hA', Nat.card_zpowers, hordym]
  have hcardB' : Nat.card B' = m := by
    rw [hB', Nat.card_zpowers, hordy9]
  have hcop9m : Nat.Coprime 9 m := (hcop3m.pow_left 2)
  have hcompAB : Subgroup.IsComplement' A' B' :=
    Subgroup.isComplement'_of_coprime (by rw [hcardA', hcardB', hcardF9m])
      (by rw [hcardA', hcardB']; exact hcop9m)
  -- ## The action analysis
  have hordyconj : orderOf (conjAct P F y) = 3 :=
    orderOf_conjAct_gen_eq_three' hZ3 hy
  have hy9triv : conjAct P F (y ^ 9) = 1 := by
    have h1 : conjAct P F (y ^ 9) = (conjAct P F y) ^ 9 := map_pow _ _ _
    rw [h1]
    have h9eq : (9 : ℕ) = 3 * 3 := rfl
    rw [h9eq, pow_mul]
    have h3eq : (conjAct P F y) ^ 3 = 1 := by
      have h := pow_orderOf_eq_one (conjAct P F y)
      rw [hordyconj] at h
      exact h
    rw [h3eq, one_pow]
  have hy9mem : (y ^ 9) ∈ centralizerIn P F :=
    (conjAct_eq_one_iff_mem_centralizerIn (y ^ 9)).mp hy9triv
  have hB'leZ : B' ≤ centralizerIn P F := by
    rw [hB']
    exact Subgroup.zpowers_le.mpr hy9mem
  let ψ : A' →* MulAut P := (conjAct P F).comp A'.subtype
  let aA : A' := ⟨y ^ m, Subgroup.mem_zpowers (y ^ m)⟩
  have hordaA : orderOf aA = 9 := by
    rw [← Subgroup.orderOf_coe aA]
    exact hordym
  have hgenA' : Subgroup.zpowers aA = ⊤ := by
    apply Subgroup.eq_top_of_card_eq
    rw [Nat.card_zpowers, hordaA, hcardA']
  have hψaA : ψ aA = (conjAct P F y) ^ m := by
    show conjAct P F (aA : F) = (conjAct P F y) ^ m
    exact map_pow _ _ _
  have hordψa : orderOf (ψ aA) = 3 := by
    rw [hψaA, orderOf_pow' _ hmne, hordyconj]
    have hgcd1 : Nat.gcd 3 m = 1 := hcop3m
    rw [hgcd1]
  have hker3 : Nat.card ψ.ker = 3 := by
    have hrange : ψ.range = Subgroup.zpowers (ψ aA) := by
      rw [MonoidHom.range_eq_map, ← hgenA', MonoidHom.map_zpowers]
    have hcard := Subgroup.card_ker_mul_card_range ψ
    rw [hrange, Nat.card_zpowers, hordψa, hcardA'] at hcard
    omega
  haveI : IsCyclic A' := inferInstance
  haveI : IsCyclic B' := inferInstance
  obtain ⟨e63⟩ := semidirect_63_unique_of_cyclic ψ hcardP7 hcardA' hker3
  -- ## The triple-product homomorphism
  have hcommpb : ∀ (b : B') (p : P), ((b : F) : G) * (p : G) = (p : G) * ((b : F) : G) := by
    intro b p
    have hbZ : (b : F) ∈ centralizerIn P F := hB'leZ b.2
    exact (mem_centralizerIn.mp hbZ p).symm
  have hcommab : ∀ (b : B') (a : A'), ((b : F) : G) * ((a : F) : G) = ((a : F) : G) * ((b : F) : G) := by
    intro b a
    have hF : (b : F) * (a : F) = (a : F) * (b : F) := by
      letI : CommGroup F := IsCyclic.commGroup
      exact mul_comm _ _
    have hmap := congrArg (⇑F.subtype) hF
    simpa using hmap
  let mhom : (P ⋊[ψ] A') × B' →* G :=
    { toFun := fun x => (x.1.1 : G) * ((x.1.2 : F) : G) * ((x.2 : F) : G)
      map_one' := by simp
      map_mul' := by
        intro x y
        have hact : ((ψ x.1.2) y.1.1 : G) =
            ((x.1.2 : F) : G) * (y.1.1 : G) * ((x.1.2 : F) : G)⁻¹ :=
          conjAct_apply_coe P F (x.1.2 : F) y.1.1
        simp only [Prod.fst_mul, Prod.snd_mul, SemidirectProduct.mul_left,
          SemidirectProduct.mul_right, Subgroup.coe_mul, map_mul]
        rw [hact]
        calc
          (x.1.1 : G) * (((x.1.2 : F) : G) * (y.1.1 : G) * ((x.1.2 : F) : G)⁻¹) *
                (((x.1.2 : F) : G) * ((y.1.2 : F) : G)) *
              (((x.2 : F) : G) * ((y.2 : F) : G))
              = (x.1.1 : G) * ((x.1.2 : F) : G) * (y.1.1 : G) * ((y.1.2 : F) : G) *
                  ((x.2 : F) : G) * ((y.2 : F) : G) := by group
          _ = (x.1.1 : G) * ((x.1.2 : F) : G) * (y.1.1 : G) *
                (((y.1.2 : F) : G) * ((x.2 : F) : G)) * ((y.2 : F) : G) := by group
          _ = (x.1.1 : G) * ((x.1.2 : F) : G) * (y.1.1 : G) *
                (((x.2 : F) : G) * ((y.1.2 : F) : G)) * ((y.2 : F) : G) := by
                rw [← hcommab x.2 y.1.2]
          _ = (x.1.1 : G) * ((x.1.2 : F) : G) *
                ((y.1.1 : G) * ((x.2 : F) : G)) * ((y.1.2 : F) : G) * ((y.2 : F) : G) := by group
          _ = (x.1.1 : G) * ((x.1.2 : F) : G) *
                (((x.2 : F) : G) * (y.1.1 : G)) * ((y.1.2 : F) : G) * ((y.2 : F) : G) := by
                rw [← hcommpb x.2 y.1.1]
          _ = ((x.1.1 : G) * ((x.1.2 : F) : G) * ((x.2 : F) : G)) *
                ((y.1.1 : G) * ((y.1.2 : F) : G) * ((y.2 : F) : G)) := by group }
  -- ## Bijectivity of the triple-product map
  have hsurj : Function.Surjective mhom := by
    intro g
    obtain ⟨⟨p, f⟩, hpf⟩ := hcomp.surjective g
    obtain ⟨⟨a, b⟩, hab⟩ := hcompAB.surjective f
    refine ⟨⟨⟨p, a⟩, b⟩, ?_⟩
    show (p : G) * ((a : F) : G) * ((b : F) : G) = g
    have habG : ((a : F) : G) * ((b : F) : G) = (f : G) := by
      have h1 : ((a : F) * (b : F) : F) = f := hab
      have h2 : (((a : F) * (b : F) : F) : G) = ((a : F) : G) * ((b : F) : G) := by
        rw [Subgroup.coe_mul]
      rw [← h2, h1]
    calc
      (p : G) * ((a : F) : G) * ((b : F) : G)
          = (p : G) * (((a : F) : G) * ((b : F) : G)) := by group
      _ = (p : G) * (f : G) := by rw [habG]
      _ = g := hpf
  have hinj : Function.Injective mhom := by
    intro x y hxy
    have hxy1 : (x.1.1 : G) * (((x.1.2 : F) : G) * ((x.2 : F) : G)) =
        (y.1.1 : G) * (((y.1.2 : F) : G) * ((y.2 : F) : G)) := by
      have hx := hxy
      unfold mhom at hx
      simp only [MonoidHom.coe_mk, OneHom.coe_mk] at hx
      calc
        (x.1.1 : G) * (((x.1.2 : F) : G) * ((x.2 : F) : G))
            = (x.1.1 : G) * ((x.1.2 : F) : G) * ((x.2 : F) : G) := by group
        _ = (y.1.1 : G) * ((y.1.2 : F) : G) * ((y.2 : F) : G) := hx
        _ = (y.1.1 : G) * (((y.1.2 : F) : G) * ((y.2 : F) : G)) := by group
    -- fold the products back into `F`
    have hfoldx : ((x.1.2 : F) : G) * ((x.2 : F) : G) =
        (((x.1.2 : F) * (x.2 : F) : F) : G) := by
      rw [← Subgroup.coe_mul]
    have hfoldy : ((y.1.2 : F) : G) * ((y.2 : F) : G) =
        (((y.1.2 : F) * (y.2 : F) : F) : G) := by
      rw [← Subgroup.coe_mul]
    rw [hfoldx, hfoldy] at hxy1
    -- apply the complement uniqueness twice
    have key : (⟨x.1.1, ((x.1.2 : F) * (x.2 : F))⟩ : ↥P × ↥F) =
        ⟨y.1.1, ((y.1.2 : F) * (y.2 : F))⟩ := by
      apply hcomp.injective
      show (x.1.1 : G) * (((x.1.2 : F) * (x.2 : F) : F) : G) =
          (y.1.1 : G) * (((y.1.2 : F) * (y.2 : F) : F) : G)
      exact hxy1
    have hpeq : x.1.1 = y.1.1 := (Prod.ext_iff.mp key).1
    have hfeq : (x.1.2 : F) * (x.2 : F) = (y.1.2 : F) * (y.2 : F) :=
      (Prod.ext_iff.mp key).2
    have keyAB : (⟨x.1.2, x.2⟩ : ↥A' × ↥B') = ⟨y.1.2, y.2⟩ := by
      apply hcompAB.injective
      show ((x.1.2 : F) * (x.2 : F)) = ((y.1.2 : F) * (y.2 : F))
      exact hfeq
    have haeq : x.1.2 = y.1.2 := (Prod.ext_iff.mp keyAB).1
    have hbeq : x.2 = y.2 := (Prod.ext_iff.mp keyAB).2
    apply Prod.ext
    · apply SemidirectProduct.ext
      · exact hpeq
      · exact haeq
    · exact hbeq
  have hbij : Function.Bijective mhom := ⟨hinj, hsurj⟩
  -- ## The final chain of isomorphisms
  have htriple : (P ⋊[ψ] A') × B' ≃* G := MulEquiv.ofBijective mhom hbij
  haveI : NeZero m := ⟨hmne⟩
  have hcardzm : Nat.card (Multiplicative (ZMod m)) = m := by
    simp
  have eB : B' ≃* Multiplicative (ZMod m) :=
    mulEquivOfCyclicCardEq (by rw [hcardB', hcardzm])
  exact ⟨(htriple.symm.trans (MulEquiv.prodCongr e63 eB))⟩

/-- **Step 4a equality case**: in the centralising-complement configuration,
if the complement is extremal then so is the ambient group, absorbing the
cyclic Sylow factor into the cyclic direct factor. -/
theorem step4a_eq {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {r a : ℕ} (hrprime : r.Prime) (ha : 0 < a)
    (hcard : Nat.card P = r ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hcentral : ∀ f : F, f ∈ centralizerIn P F)
    (hFext : IsExtremal63 F) :
    IsExtremal63 G := by
  classical
  obtain ⟨m', hm'pos, hm'cop, ⟨eFiso⟩⟩ := hFext
  haveI : NeZero m' := ⟨hm'pos.ne'⟩
  have hcardzm' : Nat.card (Multiplicative (ZMod m')) = m' := by
    simp
  have hcardG63 : Nat.card G63 = 63 := by
    have h := card_G63
    rwa [Nat.card_eq_fintype_card]
  have hcardF : Nat.card F = 63 * m' := by
    have h1 : Nat.card F = Nat.card (G63 × Multiplicative (ZMod m')) :=
      Nat.card_congr eFiso.toEquiv
    rw [h1, Nat.card_prod, hcardzm', hcardG63]
  have hrapos : 0 < r ^ a := pow_pos hrprime.pos a
  -- coprimality arithmetic
  have hcopra : Nat.Coprime (r ^ a) (63 * m') := by
    have h := hcop
    rw [hcard, hcardF] at h
    exact h
  have hcopra63 : Nat.Coprime (r ^ a) 63 :=
    hcopra.of_dvd_right ⟨m', rfl⟩
  have hcopram' : Nat.Coprime (r ^ a) m' :=
    hcopra.of_dvd_right (dvd_mul_left m' 63)
  -- the final exponent
  refine ⟨m' * r ^ a, mul_pos hm'pos hrapos, ?_, ?_⟩
  · rw [Nat.coprime_mul_iff_left]
    exact ⟨hm'cop, hcopra63⟩
  · -- the isomorphism chain
    have eG : (P × F) ≃* G := mulEquivProdOfCentralisingComplement hcomp hcentral
    have hcycprod : IsCyclic (Multiplicative (ZMod m') × P) := by
      rw [Group.isCyclic_prod_iff]
      refine ⟨inferInstance, inferInstance, ?_⟩
      rw [hcardzm', hcard]
      exact hcopram'.symm
    haveI : NeZero (m' * r ^ a) := ⟨(mul_pos hm'pos hrapos).ne'⟩
    have hcardcp : Nat.card (Multiplicative (ZMod m') × P) = m' * r ^ a := by
      rw [Nat.card_prod, hcardzm', hcard]
    have hcardzmcp : Nat.card (Multiplicative (ZMod (m' * r ^ a))) = m' * r ^ a := by
      simp
    have ecp : (Multiplicative (ZMod m') × P) ≃* Multiplicative (ZMod (m' * r ^ a)) :=
      mulEquivOfCyclicCardEq (hcardcp.trans hcardzmcp.symm)
    have chain : G ≃* (G63 × Multiplicative (ZMod (m' * r ^ a))) :=
      (((((eG.symm.trans (MulEquiv.prodCongr (MulEquiv.refl P) eFiso)).trans
        (MulEquiv.prodAssoc.symm)).trans
        (MulEquiv.prodCongr MulEquiv.prodComm (MulEquiv.refl _))).trans
        MulEquiv.prodAssoc).trans
        (MulEquiv.prodCongr (MulEquiv.refl _) MulEquiv.prodComm)).trans
        (MulEquiv.prodCongr (MulEquiv.refl _) ecp)
    exact ⟨chain⟩

/-- **Step 4b equality chain.**  In the noncentralising configuration, the
equality `psiRatio G = 679/2623` forces the extremal structure. -/
theorem step4b_eq
    {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {r a : ℕ} (hrprime : r.Prime) (hrge7 : 7 ≤ r) (ha : 0 < a)
    (hcard : Nat.card P = r ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hoddF : Odd (Nat.card F)) (h9F : 9 ∣ Nat.card F)
    (hproper : centralizerIn P F ≠ ⊤)
    (heq : psiRatio G = 679 / 2623) :
    IsExtremal63 G := by
  classical
  let Z : Subgroup F := centralizerIn P F
  have hratio : psiRatio G =
      (1 - (Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi Z : ℚ) / psiC (Fintype.card F)) +
        ((Fintype.card P : ℚ) / psiC (Fintype.card P)) *
          ((psi F : ℚ) / psiC (Fintype.card F)) := by
    dsimp [Z]
    exact psiRatio_eq_centralizer_ratio_form (P := P) (F := F) hrprime ha hcard hcomp hcop
  have hcardPpow : Fintype.card P = r ^ a := by
    have hnat : Nat.card P = r ^ a := hcard
    simpa [Nat.card_eq_fintype_card] using hnat
  have hu0 : 0 ≤ (Fintype.card P : ℚ) / psiC (Fintype.card P) := by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hu : (Fintype.card P : ℚ) / psiC (Fintype.card P) ≤ 7 / 43 := by
    have hub := u_bound hrprime hrge7 ha
    rwa [← hcardPpow] at hub
  have hz0 : 0 ≤ (psi Z : ℚ) / psiC (Fintype.card F) := by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hdenFposNat : 0 < psiC (Fintype.card F) := psiC_pos Fintype.card_ne_zero
  have hdenFpos : (0 : ℚ) < psiC (Fintype.card F) := by
    exact_mod_cast hdenFposNat
  have hdenFnonneg : (0 : ℚ) ≤ psiC (Fintype.card F) := hdenFpos.le
  have hc : (psi F : ℚ) / psiC (Fintype.card F) ≤ 1 := by
    have hAAI : psi F ≤ psiC (Fintype.card F) := aaiStatement_proved
    have hAAIQ : (psi F : ℚ) ≤ psiC (Fintype.card F) := by
      exact_mod_cast hAAI
    exact (div_le_one hdenFpos).mpr hAAIQ
  have hzZ : (psi Z : ℚ) / psiC (Fintype.card F) ≤
      (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) := by
    have hAAI : psi Z ≤ psiC (Fintype.card Z) := aaiStatement_proved
    have hAAIQ : (psi Z : ℚ) ≤ psiC (Fintype.card Z) := by
      exact_mod_cast hAAI
    exact div_le_div_of_nonneg_right hAAIQ hdenFnonneg
  have hcardZdvd : Fintype.card Z ∣ Fintype.card F := by
    have h := Subgroup.card_subgroup_dvd_card Z
    simpa [Nat.card_eq_fintype_card] using h
  have hcardZne : Fintype.card Z ≠ Fintype.card F := by
    intro heqc
    have hnat : Nat.card Z = Nat.card F := by
      simpa [Nat.card_eq_fintype_card] using heqc
    exact hproper (Subgroup.eq_top_of_card_eq Z hnat)
  have hsodd : Odd (Fintype.card F) := by
    simpa [Nat.card_eq_fintype_card] using hoddF
  have h9s : 9 ∣ Fintype.card F := by
    simpa [Nat.card_eq_fintype_card] using h9F
  have hzb := z_bound hsodd h9s hcardZdvd hcardZne
  have hz : (psi Z : ℚ) / psiC (Fintype.card F) ≤ 7 / 61 := hzZ.trans hzb
  -- the equality forcing
  rw [hratio] at heq
  obtain ⟨hueq, hzeq, hceq⟩ := final_arith_eq hu0 hu hz0 hz hc heq
  -- `u` equality forces `r = 7` and `a = 1`
  have hueqra : ((r ^ a : ℕ) : ℚ) / psiC (r ^ a) = 7 / 43 := by
    rw [← hcardPpow]
    exact hueq
  obtain ⟨hr7, ha1⟩ := u_bound_eq hrprime hrge7 (by omega) hueqra
  subst hr7
  subst ha1
  have hcardP7 : Nat.card P = 7 := by
    rw [hcard]
    norm_num
  -- `c = 1` forces `F` cyclic
  have hpsiFeq : psi F = psiC (Fintype.card F) := by
    have hdenne : (psiC (Fintype.card F) : ℚ) ≠ 0 := hdenFpos.ne'
    have h := hceq
    field_simp at h
    have hcast : (psi F : ℚ) = psiC (Fintype.card F) := by linarith
    exact_mod_cast hcast
  have hcycF : IsCyclic F := by
    apply isCyclic_of_psiC_le_psi
    exact hpsiFeq.symm.le
  -- `z` equality sandwich
  have hzCeq : (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) = 7 / 61 :=
    le_antisymm hzb (hzeq ▸ hzZ)
  have hznat : (psiC (Fintype.card Z) : ℚ) / psiC (Fintype.card F) = 7 / 61 := hzCeq
  obtain ⟨hfact3, hZ3⟩ := z_bound_eq hsodd h9s hcardZdvd hcardZne hznat
  -- transport to `Nat.card` statements and apply the extremal assembly
  have hfact3nat : (Nat.card F).factorization 3 = 2 := by
    have h : (Fintype.card F).factorization 3 = 2 := hfact3
    rwa [Nat.card_eq_fintype_card]
  have hZ3nat : Nat.card (centralizerIn P F) * 3 = Nat.card F := by
    have h : Fintype.card Z * 3 = Fintype.card F := hZ3
    have h2 : Nat.card Z * 3 = Nat.card F := by
      simpa [Nat.card_eq_fintype_card] using h
    dsimp [Z] at h2
    exact h2
  exact step4b_extremal hcomp hcop hcardP7 hcycF hZ3nat hfact3nat h9F

end Step4Extremal

section EqualityMain

variable {G : Type u} [Group G] [Fintype G]

/-- The backward direction: extremal groups attain the bound. -/
theorem psiRatio_eq_of_isExtremal63 (G : Type u) [Group G] [Fintype G]
    (hext : IsExtremal63 G) :
    psiRatio G = 679 / 2623 := by
  obtain ⟨m, hmpos, hmcop, ⟨e⟩⟩ := hext
  haveI : NeZero m := ⟨hmpos.ne'⟩
  have hpsi : psi G = psi (G63 × Multiplicative (ZMod m)) := psi_mulEquiv e
  have hcardG : Fintype.card G = Fintype.card (G63 × Multiplicative (ZMod m)) :=
    Fintype.card_congr e.toEquiv
  rw [psiRatio, hpsi, hcardG]
  exact psiRatio_G63_prod m hmcop

/-- Case-(iii) exclusion with the weak inequality: the ratio in that case is
strictly below `121/521`, contradicting `679/2623 ≤ psiRatio G`. -/
theorem false_of_primeIndexCase3_of_ge
    (H_Lemma24 : Lemma24Statement.{u})
    {r : ℕ} (hrprime : r.Prime) (hrge5 : 5 ≤ r)
    (P : Sylow r G) (F : Subgroup G)
    (hcase : PrimeIndexCase3 r (P : Subgroup G) F)
    (hge : (679 / 2623 : ℚ) ≤ psiRatio G) :
    False := by
  classical
  have hrne2 : r ≠ 2 := by omega
  have hcase0 := hcase
  rcases hcase with ⟨_hPnorm, hcomp, a, b, y, α, k, hsup, hyF, hα, hoa, hob,
    hoycop, hcomm, hinter, hya, hyb, hknot⟩
  have hcycF : IsCyclic F := by
    exact (Subgroup.isCyclic_iff_exists_zpowers_eq F).mpr ⟨y, hyF⟩
  letI : IsCyclic F := hcycF
  have hpsiF : psi F = psiC (Fintype.card F) := psi_of_cyclic F
  have hcardG : Fintype.card G = Fintype.card P * Fintype.card F := by
    have hnat := hcomp.card_mul_card
    repeat rw [Nat.card_eq_fintype_card] at hnat
    exact hnat.symm
  have hcardFidx : Nat.card F = (P : Subgroup G).index := hcomp.card_right
  have hcopidx : (Nat.card P).Coprime (P : Subgroup G).index := by
    haveI : Fact r.Prime := ⟨hrprime⟩
    exact P.card_coprime_index
  have hcop : (Fintype.card P).Coprime (Fintype.card F) := by
    have hcopNat : (Nat.card P).Coprime (Nat.card F) := by
      rw [hcardFidx]
      exact hcopidx
    simpa [Nat.card_eq_fintype_card] using hcopNat
  have hl24nat : psi G < psi P * psi F := H_Lemma24 hrprime hrne2 hcase0
  have hl24q : (psi G : ℚ) < (psi P : ℚ) * psi F := by
    exact_mod_cast hl24nat
  have hdenFposNat : 0 < psiC (Fintype.card F) := psiC_pos Fintype.card_ne_zero
  have hdenFpos : (0 : ℚ) < psiC (Fintype.card F) := by
    exact_mod_cast hdenFposNat
  have hdenFne : (psiC (Fintype.card F) : ℚ) ≠ 0 := hdenFpos.ne'
  have hdenprodpos : (0 : ℚ) < (psiC (Fintype.card P) : ℚ) * psiC (Fintype.card F) := by
    have hpposNat : 0 < psiC (Fintype.card P) := psiC_pos Fintype.card_ne_zero
    have hppos : (0 : ℚ) < psiC (Fintype.card P) := by
      exact_mod_cast hpposNat
    exact mul_pos hppos hdenFpos
  have hratio_lt : psiRatio G < psiRatio P := by
    rw [psiRatio, hcardG, psiC_mul_coprime hcop, Nat.cast_mul]
    calc
      (psi G : ℚ) / ((psiC (Fintype.card P) : ℚ) * psiC (Fintype.card F)) <
          ((psi P : ℚ) * psi F) /
            ((psiC (Fintype.card P) : ℚ) * psiC (Fintype.card F)) :=
        div_lt_div_of_pos_right hl24q hdenprodpos
      _ = (psi P : ℚ) / psiC (Fintype.card P) := by
        rw [hpsiF]
        exact mul_div_mul_right _ _ hdenFne
      _ = psiRatio P := rfl
  have hcardP : Fintype.card P = r^α :=
    card_zpower_pair_case3 hα hsup hoa hob hcomm hinter
  have hdirect : (psi P : ℚ) / psiC (r^α) ≤ 121 / 521 :=
    psiRatio_case3_sylow_le hrprime hrge5 hα hsup hoa hob hcomm hinter
  have hPbound : psiRatio P ≤ 121 / 521 := by
    rw [psiRatio, hcardP]
    exact hdirect
  have hlt121 : psiRatio G < 121 / 521 := lt_of_lt_of_le hratio_lt hPbound
  have hnum : (121 / 521 : ℚ) < 679 / 2623 := by norm_num
  linarith


/-- The shared Step 4 branch in the equality case: a cyclic normal Sylow
`r`-subgroup, its complement, and the centralising/noncentralising dichotomy,
now producing the extremal structure instead of a contradiction. -/
theorem step4_eq
    {r : ℕ} (hrprime : r.Prime) (hrge5 : 5 ≤ r)
    (hodd : ¬ 2 ∣ Fintype.card G)
    (h3 : (Fintype.card G).minFac = 3)
    (h9 : 9 ∣ Fintype.card G)
    (hnonnil : ¬ Group.IsNilpotent G)
    (hrdvd : r ∣ Nat.card G)
    (P : Sylow r G) [P.Normal] [IsCyclic P]
    (heq : psiRatio G = 679 / 2623)
    (hrec : ∀ {K : Type u} [Group K] [Fintype K],
      Fintype.card K < Fintype.card G →
      ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = 3 → 9 ∣ Fintype.card K →
      ¬ Group.IsNilpotent K → psiRatio K = 679 / 2623 → IsExtremal63 K) :
    IsExtremal63 G := by
  classical
  obtain ⟨F, hcomp, hexp, hcardG, hcop, hoddF, h9F, hminF⟩ :=
    step4_setup (G := G) hrprime hrge5 hodd h3 h9 hrdvd P
  obtain ⟨a, ha, hcard⟩ := hexp
  by_cases hcentral : ∀ f : F, f ∈ centralizerIn (P : Subgroup G) F
  · -- Step 4a: the complement centralises `P`; use the recursion on `F`
    have hFnil : ¬ Group.IsNilpotent F :=
      not_nilpotent_of_centralising_complement (G := G) hcomp hcentral hnonnil
    have hoddFf : ¬ 2 ∣ Fintype.card F := by
      intro h2
      have h2nat : 2 ∣ Nat.card F := by
        simpa [Nat.card_eq_fintype_card] using h2
      exact hoddF.not_two_dvd_nat h2nat
    have h9Ff : 9 ∣ Fintype.card F := by
      simpa [Nat.card_eq_fintype_card] using h9F
    have hminFf : (Fintype.card F).minFac = 3 := by
      simpa [Nat.card_eq_fintype_card] using hminF
    have hcardPpow : Fintype.card P = r ^ a := by
      have hnat : Nat.card P = r ^ a := hcard
      simpa [Nat.card_eq_fintype_card] using hnat
    have hcardPgt1 : 1 < Fintype.card P := by
      rw [hcardPpow]
      exact Nat.one_lt_pow ha.ne' hrprime.one_lt
    have hcardlt : Fintype.card F < Fintype.card G := by
      have hcardGft : Fintype.card G = Fintype.card P * Fintype.card F := by
        have h := hcardG
        repeat rw [Nat.card_eq_fintype_card] at h
        exact h
      rw [hcardGft]
      exact lt_mul_of_one_lt_left Fintype.card_pos hcardPgt1
    have hratioeq : psiRatio G = psiRatio F :=
      psiRatio_eq_of_centralising_complement (P := (P : Subgroup G)) (F := F) hrprime ha hcard hcomp hcop hcentral
    have heqF : psiRatio F = 679 / 2623 := by
      rw [hratioeq] at heq
      exact heq
    have hFext : IsExtremal63 F := hrec hcardlt hoddFf hminFf h9Ff hFnil heqF
    exact step4a_eq hrprime ha hcard hcomp hcop hcentral hFext
  · -- Step 4b: the noncentralising case
    push_neg at hcentral
    obtain ⟨f, hf⟩ := hcentral
    have hrge7 : 7 ≤ r :=
      r_ge_seven_of_not_centralised (G := G) (P := (P : Subgroup G)) (F := F) hrprime ha hcard hcop hoddF hf
    have hproper : centralizerIn (P : Subgroup G) F ≠ ⊤ := by
      intro htop
      have hfmem : f ∈ centralizerIn (P : Subgroup G) F := by
        rw [htop]
        trivial
      exact hf hfmem
    exact step4b_eq hrprime hrge7 ha hcard hcomp hcop hoddF h9F hproper heq

/-- **The equality characterisation.** -/
theorem equality_iff (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (h3 : (Fintype.card G).minFac = 3)
    (h9 : 9 ∣ Fintype.card G) (hnn : ¬ Group.IsNilpotent G) :
    psiRatio G = 679 / 2623 ↔ IsExtremal63 G := by
  constructor
  · intro heqG
    have key : ∀ n : ℕ, ∀ {H : Type u} [Group H] [Fintype H],
        Fintype.card H = n →
        ¬ 2 ∣ Fintype.card H → (Fintype.card H).minFac = 3 → 9 ∣ Fintype.card H →
        ¬ Group.IsNilpotent H → psiRatio H = 679 / 2623 → IsExtremal63 H := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro H hgr hfin hcard hoddH h3H h9H hnnH heqH
        have hge : (679 / 2623 : ℚ) ≤ psiRatio H := le_of_eq heqH.symm
        have hrec : ∀ {K : Type u} [Group K] [Fintype K],
            Fintype.card K < Fintype.card H →
            ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = 3 → 9 ∣ Fintype.card K →
            ¬ Group.IsNilpotent K → psiRatio K = 679 / 2623 → IsExtremal63 K := by
          intro K hgrK hfinK hlt hoddK h3K h9K hnnK heqK
          have hltn : Fintype.card K < n := by
            rw [← hcard]
            exact hlt
          exact ih (Fintype.card K) hltn rfl hoddK h3K h9K hnnK heqK
        let r : ℕ := (Fintype.card H).maxPrimeFac
        have hrdef : (Fintype.card H).maxPrimeFac = r := rfl
        obtain ⟨hrprime, hrge5⟩ := r_ge_five (G := H) hoddH h3H h9H hnnH hrdef
        have hrdvd : r ∣ Nat.card H := by
          have h0 : r ∣ Fintype.card H := by
            rw [← hrdef]
            exact Nat.maxPrimeFac_dvd
          simpa [Nat.card_eq_fintype_card] using h0
        have hoddNat : ¬ 2 ∣ Nat.card H := by
          intro h2
          exact hoddH (by simpa [Nat.card_eq_fintype_card] using h2)
        obtain ⟨x, hxlt⟩ :=
          exists_zpowers_index_lt_two_of_large_ratio_of_ge h3H hrdef hge
        by_cases hdiv : r ∣ (Subgroup.zpowers x).index
        · have hidxpos : 0 < (Subgroup.zpowers x).index := Subgroup.index_pos
          have hidxeq : (Subgroup.zpowers x).index = r :=
            zpowers_index_eq_of_dvd_of_lt_two_mul hrprime hidxpos hdiv hxlt
          obtain ⟨P, F, hPnormal, hcomp, hcycF, htri⟩ :=
            thm31Statement_proved hrdef x hidxeq
          rcases htri with hPcyclic | hnil | hcase3
          · letI := hPnormal
            letI := hPcyclic
            exact step4_eq (G := H) hrprime hrge5 hoddH h3H h9H hnnH hrdvd
              P heqH hrec
          · exact absurd hnil hnnH
          · exact (false_of_primeIndexCase3_of_ge (G := H) lemma24Statement_proved
              hrprime hrge5 P F hcase3 hge).elim
        · obtain ⟨P, hPnormal, hPcyclic⟩ :=
            exists_normal_cyclic_sylow_of_small_index (G := H) hrprime hrdvd hoddNat
              x hxlt hdiv
          letI := hPnormal
          letI := hPcyclic
          exact step4_eq (G := H) hrprime hrge5 hoddH h3H h9H hnnH hrdvd
            P heqH hrec
    exact key (Fintype.card G) rfl hodd h3 h9 hnn heqG
  · exact psiRatio_eq_of_isExtremal63 G

/-- The packaged sharp theorem: the bound together with the equality
characterisation. -/
theorem main_sharp (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (h3 : (Fintype.card G).minFac = 3)
    (h9 : 9 ∣ Fintype.card G) (hnn : ¬ Group.IsNilpotent G) :
    psiRatio G ≤ 679 / 2623 ∧ (psiRatio G = 679 / 2623 ↔ IsExtremal63 G) :=
  ⟨main G hodd h3 h9 hnn, equality_iff G hodd h3 h9 hnn⟩

end EqualityMain

end PsiQ2
