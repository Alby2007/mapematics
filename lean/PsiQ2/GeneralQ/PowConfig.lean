import PsiQ2.General.NonNormalSylowCube
import PsiQ2.GeneralQ.MaximalHypotheses
import PsiQ2.Parametric.PowExtremal

/-!
# The configuration maximum for `qᵏ` (GT Brief 15, P2 and P4)

For an odd prime `q` and `k ≥ 1` this module defines the value of the two
configuration families, proves that a largest value `c` exists, and derives
the two numerical facts used by the assembly: `1/q² < c` (with
`tauCube q < 1/q²`), and `hlmF r < c` for every admissible prime `r`.
Unconditional: no numerical hypothesis on `c` beyond `IsPowConfigMax`.  Which
family attains the maximum is not addressed here.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

/-- The value `(1 - u(p)) R(ℓ, b) + u(p)` of the configuration
`C_p ⋊ C_{ℓᵇ}` with action of order `ℓ`. -/
def powConfigValue (ℓ b p : ℕ) : ℚ := (1 - u p 1) * dropRatio ℓ b + u p 1

/-- A value of either configuration family relevant to `q` and `k`. -/
def IsPowConfigurationValue (q k : ℕ) (v : ℚ) : Prop :=
  (∃ p : ℕ, p.Prime ∧ q ∣ p - 1 ∧ v = powConfigValue q k p) ∨ IsSGConfigurationValue q v

/-- `c` is the largest configuration value for `q` and `k`. -/
def IsPowConfigMax (q k : ℕ) (c : ℚ) : Prop :=
  IsPowConfigurationValue q k c ∧ ∀ v, IsPowConfigurationValue q k v → v ≤ c

/-- The extremal shapes whose configuration value is `c`. -/
def IsPowExtremal (q k : ℕ) (c : ℚ) (G : Type u) [Group G] : Prop :=
  (∃ p : ℕ, p.Prime ∧ q ∣ p - 1 ∧ c = powConfigValue q k p ∧ IsPowExtremalAt q k p G) ∨
    (∃ ℓ p : ℕ, ℓ.Prime ∧ q < ℓ ∧ p.Prime ∧ ℓ ∣ p - 1 ∧
      c = sgConfigValue ℓ p ∧ IsPrimePrimeExtremalAt ℓ p G)

/-! ## Links to the existing configuration values -/

/-- At exponent `2` the value is `qConfigValue`. -/
lemma powConfigValue_two (q p : ℕ) : powConfigValue q 2 p = qConfigValue q p := by
  simp [powConfigValue, qConfigValue, dropRatio]

/-- At exponent `1` the value is `sgConfigValue`. -/
lemma powConfigValue_one (ℓ p : ℕ) : powConfigValue ℓ 1 p = sgConfigValue ℓ p := by
  simp [powConfigValue, sgConfigValue, dropRatio, psiC_one, div_eq_mul_inv]

/-- Groups of the first extremal shape have ratio `powConfigValue q k p`. -/
theorem psiRatio_eq_powConfigValue {q k p : ℕ} (hp : p.Prime) (hq : q.Prime) (hdiv : q ∣ p - 1)
    (G : Type u) [Group G] [Fintype G] (hext : IsPowExtremalAt q k p G) :
    psiRatio G = powConfigValue q k p :=
  psiRatio_eq_of_isPowExtremalAt hp hq hdiv G hext

/-! ## Elementary bounds on the first family -/

lemma dropRatio_lt_powConfigValue {q k p : ℕ} (hq : q.Prime) (hk : 1 ≤ k) (hp : p.Prime) :
    dropRatio q k < powConfigValue q k p := by
  have hu := sg_u_prime_one_pos hp
  have hz := dropRatio_lt_one hq hk
  have h : powConfigValue q k p - dropRatio q k = u p 1 * (1 - dropRatio q k) := by
    rw [powConfigValue]
    ring
  have := mul_pos hu (sub_pos.mpr hz)
  linarith

lemma u_lt_powConfigValue {q k p : ℕ} (hq : q.Prime) (hp : p.Prime) :
    u p 1 < powConfigValue q k p := by
  have := mul_pos (sub_pos.mpr (sg_u_prime_one_lt_one hp)) (dropRatio_pos hq k)
  rw [powConfigValue]
  linarith

lemma powConfigValue_antitone_in_prime {q k x y : ℕ} (hq : q.Prime) (hk : 1 ≤ k)
    (hx : x.Prime) (hy : y.Prime) (hxy : x ≤ y) :
    powConfigValue q k y ≤ powConfigValue q k x := by
  have hu : u y 1 ≤ u x 1 := u_prime_one_antitone hx hy hxy
  have h : powConfigValue q k x - powConfigValue q k y =
      (u x 1 - u y 1) * (1 - dropRatio q k) := by
    rw [powConfigValue, powConfigValue]
    ring
  have := mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (dropRatio_lt_one hq hk).le)
  linarith

/-! ## P2: the numerical input -/

/-- `1/q² < R(q, k)`. -/
lemma inv_sq_lt_dropRatio {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) :
    1 / (q : ℚ) ^ 2 < dropRatio q k := by
  have hq1 : (1 : ℚ) < q := by exact_mod_cast hq.one_lt
  rw [dropRatio_eq hq hk, div_lt_div_iff₀ (by positivity) (by positivity)]
  have h : (q : ℚ) ^ (2 * k + 1) = (q : ℚ) ^ (2 * k - 1) * (q : ℚ) ^ 2 := by
    rw [← pow_add]
    congr 1
    omega
  rw [h]
  nlinarith

/-- `tauCube q < 1/q²` for `q ≥ 3`. -/
lemma tauCube_lt_inv_sq {q : ℕ} (h3 : 3 ≤ q) : tauCube q < 1 / (q : ℚ) ^ 2 := by
  obtain ⟨v, hv⟩ : ∃ v, q = v + 3 := ⟨q - 3, by omega⟩
  have hqQ : (q : ℚ) = v + 3 := by exact_mod_cast hv
  have hv0 : (0 : ℚ) ≤ v := Nat.cast_nonneg v
  have hq0 : (0 : ℚ) < q := by linarith
  have hid : 1 / (q : ℚ) ^ 2 - tauCube q =
      ((q : ℚ) + 1) * (4 * (q : ℚ) ^ 2 - 7 * q - 6) /
        (2 * (q : ℚ) ^ 4 * ((q : ℚ) ^ 2 + 3 * q + 3)) := by
    rw [tauCube]
    field_simp
    ring
  have hfac : 4 * (q : ℚ) ^ 2 - 7 * q - 6 = 4 * (v : ℚ) ^ 2 + 17 * v + 9 := by
    rw [hqQ]
    ring
  have hpos : 0 < 1 / (q : ℚ) ^ 2 - tauCube q := by
    rw [hid, hfac]
    positivity
  linarith

/-! ## Existence and basic properties of the maximum -/

/-- The maximum of the two configuration families exists. -/
theorem exists_powConfigMax {q k : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) (hk : 1 ≤ k) :
    ∃ c : ℚ, IsPowConfigMax q k c := by
  classical
  have hqodd : q ≠ 2 := by omega
  let v0 : ℚ := powConfigValue q k (leastPC1 q)
  have hp0prime : (leastPC1 q).Prime := leastPC1_prime hq.ne_zero
  have hv0pos : 0 < v0 := (sg_u_prime_one_pos hp0prime).trans (u_lt_powConfigValue hq hp0prime)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℚ) (half_pos hv0pos)
  let C : Finset ℚ := insert v0
    (((Finset.range (n + 1)).filter fun ℓ => ℓ.Prime ∧ q < ℓ).image
      fun ℓ => sgConfigValue ℓ (leastPC1 ℓ))
  have hbasemem : v0 ∈ C := Finset.mem_insert_self _ _
  have hCne : C.Nonempty := ⟨v0, hbasemem⟩
  have hbaseleM : v0 ≤ C.max' hCne := Finset.le_max' C v0 hbasemem
  refine ⟨C.max' hCne, ?_, ?_⟩
  · rcases Finset.mem_insert.mp (Finset.max'_mem C hCne) with h | h
    · exact Or.inl ⟨leastPC1 q, hp0prime, leastPC1_dvd_pred hq.ne_zero, h⟩
    · obtain ⟨ℓ, hℓmem, hv⟩ := Finset.mem_image.mp h
      obtain ⟨-, hℓ, hqℓ⟩ := Finset.mem_filter.mp hℓmem
      exact Or.inr ⟨ℓ, leastPC1 ℓ, hℓ, hqℓ, leastPC1_prime hℓ.ne_zero,
        leastPC1_dvd_pred hℓ.ne_zero, hv.symm⟩
  · rintro v (⟨p, hp, hdvd, rfl⟩ | ⟨ℓ, p, hℓ, hqℓ, hp, hdvd, rfl⟩)
    · exact (powConfigValue_antitone_in_prime hq hk hp0prime hp
        (leastPC1_le_of_dvd_pred hq.ne_zero hp hdvd)).trans hbaseleM
    · by_cases hsmall : ℓ < n + 1
      · refine (sgConfigValue_antitone_in_prime hℓ (leastPC1_prime hℓ.ne_zero) hp
          (leastPC1_le_of_dvd_pred hℓ.ne_zero hp hdvd)).trans (Finset.le_max' C _ ?_)
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
          ⟨ℓ, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsmall, hℓ, hqℓ⟩, rfl⟩)
      · exact ((sgConfigValue_lt_of_large hq hqodd hℓ hqℓ hp hdvd hn
          (Nat.le_of_not_lt hsmall)).trans_le hbaseleM).le

/-- The maximum is unique. -/
theorem powConfigMax_unique {q k : ℕ} {c d : ℚ}
    (hc : IsPowConfigMax q k c) (hd : IsPowConfigMax q k d) : c = d :=
  le_antisymm (hd.2 c hc.1) (hc.2 d hd.1)

/-- The maximum exceeds `R(q, k)`. -/
theorem dropRatio_lt_powConfigMax {q k : ℕ} (hq : q.Prime) (hk : 1 ≤ k) {c : ℚ}
    (hc : IsPowConfigMax q k c) : dropRatio q k < c :=
  (dropRatio_lt_powConfigValue hq hk (leastPC1_prime hq.ne_zero)).trans_le
    (hc.2 _ (Or.inl ⟨leastPC1 q, leastPC1_prime hq.ne_zero, leastPC1_dvd_pred hq.ne_zero, rfl⟩))

/-- **P2.**  `tauCube q < 1/q² < R(q, k) < c`. -/
theorem powConfigMax_chain {q k : ℕ} (hq : q.Prime) (h3 : 3 ≤ q) (hk : 1 ≤ k) {c : ℚ}
    (hc : IsPowConfigMax q k c) :
    tauCube q < 1 / (q : ℚ) ^ 2 ∧ 1 / (q : ℚ) ^ 2 < dropRatio q k ∧ dropRatio q k < c :=
  ⟨tauCube_lt_inv_sq h3, inv_sq_lt_dropRatio hq hk, dropRatio_lt_powConfigMax hq hk hc⟩

/-- Every admissible pair `(ℓ, r)` has its value below the maximum, with
exponent `k` when `ℓ = q` and `1` when `ℓ > q`. -/
theorem powConfigValue_le_max {q k : ℕ} {c : ℚ} (hc : IsPowConfigMax q k c)
    {ℓ r : ℕ} (hℓ : ℓ.Prime) (hqℓ : q ≤ ℓ) (hr : r.Prime) (hdvd : ℓ ∣ r - 1) :
    powConfigValue ℓ (if ℓ = q then k else 1) r ≤ c := by
  split_ifs with h
  · subst h
    exact hc.2 _ (Or.inl ⟨r, hr, hdvd, rfl⟩)
  · rw [powConfigValue_one]
    exact hc.2 _ (Or.inr ⟨ℓ, r, hℓ, lt_of_le_of_ne hqℓ (Ne.symm h), hr, hdvd, rfl⟩)

/-- **P4.**  The exceptional value `hlmF r` lies strictly below the maximum
for every prime `r` such that some prime `ℓ ≥ q` divides `r - 1`. -/
theorem powConfigMax_case3 {q k : ℕ} {c : ℚ} (hc : IsPowConfigMax q k c)
    (r : ℕ) (hr : r.Prime) (hexp : ∃ ℓ : ℕ, ℓ.Prime ∧ q ≤ ℓ ∧ ℓ ∣ r - 1) :
    hlmF (r : ℚ) < c := by
  obtain ⟨ℓ, hℓ, hqℓ, hdvd⟩ := hexp
  exact ((hlmF_lt_u_prime_one hr).trans (u_lt_powConfigValue hℓ hr)).trans_le
    (powConfigValue_le_max hc hℓ hqℓ hr hdvd)

end PsiQ2
