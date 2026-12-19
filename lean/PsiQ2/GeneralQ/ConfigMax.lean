import PsiQ2.Parametric.SophieGermain
import PsiQ2.Parametric.PrimePrimeExtremal
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# Existence of the general-`q` configuration maximum

This module proves that the two explicit families of configuration values have
a largest element.  The proof first reduces each prime-prime family to its
least admissible prime and then uses a linear tail estimate in the acting
prime.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

/-- The least prime congruent to one modulo a positive natural number. -/
def leastPrimeModEqOne (k : ℕ) (hk : k ≠ 0) : ℕ :=
  Nat.find (show ∃ p : ℕ, p.Prime ∧ 0 < p ∧ p ≡ 1 [MOD k] from by
    classical
    obtain ⟨p, hp, hpgt, hmod⟩ := Nat.exists_prime_gt_modEq_one 0 hk
    exact ⟨p, hp, hpgt, hmod⟩)

lemma leastPrimeModEqOne_spec {k : ℕ} (hk : k ≠ 0) :
    (leastPrimeModEqOne k hk).Prime ∧ 0 < leastPrimeModEqOne k hk ∧
      leastPrimeModEqOne k hk ≡ 1 [MOD k] := by
  classical
  simpa [leastPrimeModEqOne] using Nat.find_spec
    (show ∃ p : ℕ, p.Prime ∧ 0 < p ∧ p ≡ 1 [MOD k] from by
      obtain ⟨p, hp, hpgt, hmod⟩ := Nat.exists_prime_gt_modEq_one 0 hk
      exact ⟨p, hp, hpgt, hmod⟩)

lemma leastPrimeModEqOne_prime {k : ℕ} (hk : k ≠ 0) :
    (leastPrimeModEqOne k hk).Prime :=
  (leastPrimeModEqOne_spec hk).1

lemma leastPrimeModEqOne_dvd_pred {k : ℕ} (hk : k ≠ 0) :
    k ∣ leastPrimeModEqOne k hk - 1 := by
  obtain ⟨hp, hppos, hmod⟩ := leastPrimeModEqOne_spec hk
  exact (Nat.modEq_iff_dvd' hppos).mp hmod.symm

lemma leastPrimeModEqOne_le_of_dvd_pred {k p : ℕ} (hk : k ≠ 0)
    (hp : p.Prime) (hdvd : k ∣ p - 1) : leastPrimeModEqOne k hk ≤ p := by
  classical
  apply Nat.find_min'
  refine ⟨hp, hp.pos, ?_⟩
  exact ((Nat.modEq_iff_dvd' hp.pos).mpr hdvd).symm


lemma qConfigValue_pos {q p : ℕ} (hq : q.Prime) (hp : p.Prime) :
    0 < qConfigValue q p := by
  rw [qConfigValue]
  have hu0 : 0 < u p 1 := sg_u_prime_one_pos hp
  have hu1 : u p 1 < 1 := sg_u_prime_one_lt_one hp
  set z : ℚ := (psiC q : ℚ) / psiC (q ^ 2)
  have hz0 : 0 < z := by
    dsimp [z]
    apply div_pos
    · exact_mod_cast psiC_pos hq.ne_zero
    · exact_mod_cast psiC_pos (pow_pos hq.pos 2).ne'
  change (1 - u p 1) * z + u p 1 > 0
  nlinarith

lemma sgConfigValue_pos {ℓ p : ℕ} (hl : ℓ.Prime) (hp : p.Prime) :
    0 < sgConfigValue ℓ p := by
  rw [sgConfigValue]
  have hu0 : 0 < u p 1 := sg_u_prime_one_pos hp
  have hu1 : u p 1 < 1 := sg_u_prime_one_lt_one hp
  set z : ℚ := (1 : ℚ) / psiC ℓ
  have hz0 : 0 < z := by
    dsimp [z]
    apply div_pos
    · norm_num
    · exact_mod_cast psiC_pos hl.ne_zero
  change (1 - u p 1) / (psiC ℓ : ℚ) + u p 1 > 0
  rw [show (1 - u p 1) / (psiC ℓ : ℚ) = (1 - u p 1) * z by
    dsimp [z]
    rw [div_eq_mul_inv, one_div]]
  nlinarith

lemma qConfigValue_antitone_in_prime {q x y : ℕ} (hq : q.Prime)
    (hx : x.Prime) (hy : y.Prime) (hxy : x ≤ y) :
    qConfigValue q y ≤ qConfigValue q x := by
  rw [qConfigValue, qConfigValue]
  have hu : u y 1 ≤ u x 1 := u_prime_one_antitone hx hy hxy
  have hz1 : (psiC q : ℚ) / psiC (q ^ 2) < 1 := sg_zmax_lt_one hq
  set z : ℚ := (psiC q : ℚ) / psiC (q ^ 2)
  have hz0 : 0 < z := by
    dsimp [z]
    apply div_pos
    · exact_mod_cast psiC_pos hq.ne_zero
    · exact_mod_cast psiC_pos (pow_pos hq.pos 2).ne'
  change (1 - u y 1) * z + u y 1 ≤ (1 - u x 1) * z + u x 1
  nlinarith

lemma inv_psiC_prime_lt_one {ℓ : ℕ} (hl : ℓ.Prime) : (1 : ℚ) / psiC ℓ < 1 := by
  have hgt : (1 : ℚ) < psiC ℓ := by
    rw [psiC_prime_rat hl]
    have h1 : (1 : ℚ) < ℓ := by exact_mod_cast hl.one_lt
    nlinarith
  have hpos : (0 : ℚ) < psiC ℓ := by
    exact_mod_cast psiC_pos hl.ne_zero
  exact (div_lt_one hpos).mpr hgt

lemma sgConfigValue_antitone_in_prime {ℓ x y : ℕ} (hl : ℓ.Prime)
    (hx : x.Prime) (hy : y.Prime) (hxy : x ≤ y) :
    sgConfigValue ℓ y ≤ sgConfigValue ℓ x := by
  rw [sgConfigValue, sgConfigValue]
  have hu : u y 1 ≤ u x 1 := u_prime_one_antitone hx hy hxy
  have hz1 : (1 : ℚ) / psiC ℓ < 1 := inv_psiC_prime_lt_one hl
  set z : ℚ := (1 : ℚ) / psiC ℓ
  have hz0 : 0 < z := by
    dsimp [z]
    apply div_pos
    · norm_num
    · exact_mod_cast psiC_pos hl.ne_zero
  change (1 - u y 1) / (psiC ℓ : ℚ) + u y 1 ≤
    (1 - u x 1) / (psiC ℓ : ℚ) + u x 1
  rw [show (1 - u y 1) / (psiC ℓ : ℚ) = (1 - u y 1) * z by
    dsimp [z]
    rw [div_eq_mul_inv, one_div],
    show (1 - u x 1) / (psiC ℓ : ℚ) = (1 - u x 1) * z by
    dsimp [z]
    rw [div_eq_mul_inv, one_div]]
  nlinarith


/-- The real-valued approximation to the prime inverse cyclic weight.  It is
useful for tail estimates when `2ℓ + 1` is composite. -/
def uApprox (x : ℕ) : ℚ := (x : ℚ) / ((x : ℚ) ^ 2 - x + 1)

lemma uApprox_antitone {x y : ℕ} (hx : 1 < x) (hy : 1 < y) (hxy : x ≤ y) :
    uApprox y ≤ uApprox x := by
  rw [uApprox, uApprox]
  have hxq : (1 : ℚ) < x := by exact_mod_cast hx
  have hyq : (1 : ℚ) < y := by exact_mod_cast hy
  have hxyq : (x : ℚ) ≤ y := by exact_mod_cast hxy
  have hdY : (0 : ℚ) < (y : ℚ) ^ 2 - y + 1 := by nlinarith
  have hdX : (0 : ℚ) < (x : ℚ) ^ 2 - x + 1 := by nlinarith
  rw [div_le_div_iff₀ hdY hdX]
  have hdiff : (x : ℚ) * ((y : ℚ) ^ 2 - y + 1) -
      (y : ℚ) * ((x : ℚ) ^ 2 - x + 1) =
      ((y : ℚ) - x) * ((x : ℚ) * y - 1) := by ring
  have hnonneg : 0 ≤ ((y : ℚ) - x) * ((x : ℚ) * y - 1) := by
    have h1 : 0 ≤ (y : ℚ) - x := by linarith
    have h2 : 0 < (x : ℚ) * y - 1 := by nlinarith
    exact mul_nonneg h1 h2.le
  linarith

lemma u_prime_one_eq_uApprox {p : ℕ} (hp : p.Prime) : u p 1 = uApprox p := by
  rw [u_prime_one_eq hp, uApprox]



lemma two_mul_add_one_le_of_sg_prime_dvd_pred {q ℓ p : ℕ}
    (hq : q.Prime) (hqodd : q ≠ 2) (hl : ℓ.Prime) (hqℓ : q < ℓ)
    (hp : p.Prime) (hdiv : ℓ ∣ p - 1) : 2 * ℓ + 1 ≤ p := by
  have hq3 : 3 ≤ q := by
    have h2 : 2 ≤ q := hq.two_le
    omega
  have hlne2 : ℓ ≠ 2 := by omega
  have hlp : ℓ < p := by
    have hpgt1 : 1 < p := hp.one_lt
    have hle : ℓ ≤ p - 1 := Nat.le_of_dvd (by omega) hdiv
    omega
  exact prime_ge_two_mul_add_one hl hlne2 hp hlp hl (le_refl ℓ) hdiv

lemma uApprox_le_inv_pred {x : ℕ} (hx : 1 < x) :
    uApprox x ≤ (1 : ℚ) / (x - 1 : ℚ) := by
  rw [uApprox]
  have hxq : (1 : ℚ) < x := by exact_mod_cast hx
  have hden : (0 : ℚ) < (x : ℚ) ^ 2 - x + 1 := by nlinarith
  have hpred : (0 : ℚ) < (x : ℚ) - 1 := by linarith
  rw [show (x - 1 : ℚ) = (x : ℚ) - 1 by norm_num]
  rw [div_le_div_iff₀ hden hpred]
  nlinarith

lemma inv_quad_prime_le_inv_self {ℓ : ℕ} (hl : ℓ.Prime) :
    (1 : ℚ) / ((ℓ : ℚ) ^ 2 - ℓ + 1) ≤ 1 / ℓ := by
  have hlq : (0 : ℚ) < ℓ := by exact_mod_cast hl.pos
  have h1q : (1 : ℚ) < ℓ := by exact_mod_cast hl.one_lt
  have hden : (0 : ℚ) < (ℓ : ℚ) ^ 2 - ℓ + 1 := by nlinarith
  rw [div_le_div_iff₀ hden hlq]
  nlinarith [sq_nonneg ((ℓ : ℚ) - 1)]

lemma sgConfigValue_le_tail {q ℓ p : ℕ}
    (hq : q.Prime) (hqodd : q ≠ 2) (hl : ℓ.Prime) (hqℓ : q < ℓ)
    (hp : p.Prime) (hdiv : ℓ ∣ p - 1) :
    sgConfigValue ℓ p ≤ uApprox (2 * ℓ + 1) + 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1) := by
  rw [sgConfigValue]
  have hu0 : 0 ≤ u p 1 := u_nonneg p 1
  have hu1 : u p 1 ≤ 1 := u_le_one hp (by norm_num)
  have hzpseq : (1 : ℚ) / psiC ℓ = 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1) := by
    rw [psiC_prime_rat hl]
  have hzpos : (0 : ℚ) < (1 : ℚ) / psiC ℓ := by
    apply div_pos
    · norm_num
    · exact_mod_cast psiC_pos hl.ne_zero
  have hfirst : (1 - u p 1) / (psiC ℓ : ℚ) ≤ 1 / psiC ℓ := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (by linarith) (inv_pos.mpr (by
      exact_mod_cast psiC_pos hl.ne_zero)).le
  have hge : 2 * ℓ + 1 ≤ p := two_mul_add_one_le_of_sg_prime_dvd_pred hq hqodd hl hqℓ hp hdiv
  have huapprox : u p 1 ≤ uApprox (2 * ℓ + 1) := by
    rw [u_prime_one_eq_uApprox hp]
    exact uApprox_antitone (by omega) hp.one_lt hge
  rw [← hzpseq]
  linarith

lemma sg_tail_le_two_div {ℓ : ℕ} (hl : ℓ.Prime) :
    uApprox (2 * ℓ + 1) + 1 / ((ℓ : ℚ) ^ 2 - ℓ + 1) ≤ 2 / (ℓ : ℚ) := by
  have hl1 : 1 < ℓ := hl.one_lt
  have hu : uApprox (2 * ℓ + 1) ≤ 1 / (ℓ : ℚ) := by
    have hle := uApprox_le_inv_pred (x := 2 * ℓ + 1) (by omega)
    norm_num at hle
    have hpos : (0 : ℚ) < ℓ := by exact_mod_cast hl.pos
    have hinvpos : (0 : ℚ) < (ℓ : ℚ)⁻¹ := inv_pos.mpr hpos
    have hhalf0 : (ℓ : ℚ)⁻¹ * (1 / 2) ≤ (ℓ : ℚ)⁻¹ := by
      nlinarith
    have hhalf : (ℓ : ℚ)⁻¹ * (1 / 2) ≤ 1 / ℓ := by
      simpa [one_div] using hhalf0
    exact hle.trans hhalf
  have hz := inv_quad_prime_le_inv_self hl
  have htwo : (2 : ℚ) / ℓ = 1 / (ℓ : ℚ) + 1 / ℓ := by
    have hne : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hl.ne_zero
    field_simp
    ring
  rw [htwo]
  linarith


/-- Non-dependent wrapper for the least prime congruent to one modulo `k`. -/
def leastPC1 (k : ℕ) : ℕ :=
  if hk : k = 0 then 0 else leastPrimeModEqOne k hk

lemma leastPC1_prime {k : ℕ} (hk : k ≠ 0) : (leastPC1 k).Prime := by
  unfold leastPC1
  rw [dif_neg hk]
  exact leastPrimeModEqOne_prime hk

lemma leastPC1_dvd_pred {k : ℕ} (hk : k ≠ 0) : k ∣ leastPC1 k - 1 := by
  unfold leastPC1
  rw [dif_neg hk]
  exact leastPrimeModEqOne_dvd_pred hk

lemma leastPC1_le_of_dvd_pred {k p : ℕ} (hk : k ≠ 0)
    (hp : p.Prime) (hdvd : k ∣ p - 1) : leastPC1 k ≤ p := by
  unfold leastPC1
  rw [dif_neg hk]
  exact leastPrimeModEqOne_le_of_dvd_pred hk hp hdvd

/-- The finite candidate set used in the configuration-maximum construction. -/
def configurationCandidates (q N : ℕ) : Finset ℚ :=
  insert (qConfigValue q (leastPC1 q))
    (((Finset.range N).filter fun ℓ => ℓ.Prime ∧ q < ℓ).image
      fun ℓ => sgConfigValue ℓ (leastPC1 ℓ))

lemma configurationCandidates_nonempty (q N : ℕ) :
    (configurationCandidates q N).Nonempty := by
  refine ⟨qConfigValue q (leastPC1 q), ?_⟩
  dsimp [configurationCandidates]
  exact Finset.mem_insert_self _ _


lemma isGeneralQConfigurationValue_of_mem_configurationCandidates {q N : ℕ} (hq : q.Prime)
    {v : ℚ} (hv : v ∈ configurationCandidates q N) :
    IsGeneralQConfigurationValue q v := by
  dsimp [configurationCandidates] at hv
  rw [Finset.mem_insert] at hv
  rcases hv with hvA | hvB
  · subst v
    refine Or.inl ⟨leastPC1 q, leastPC1_prime hq.ne_zero,
      leastPC1_dvd_pred hq.ne_zero, rfl⟩
  · rw [Finset.mem_image] at hvB
    obtain ⟨ℓ, hℓmem, hv⟩ := hvB
    subst v
    rw [Finset.mem_filter] at hℓmem
    obtain ⟨hℓrange, hℓprime, hqℓ⟩ := hℓmem
    exact Or.inr ⟨ℓ, leastPC1 ℓ, hℓprime, hqℓ,
      leastPC1_prime hℓprime.ne_zero, leastPC1_dvd_pred hℓprime.ne_zero, rfl⟩


lemma sgConfigValue_lt_of_large {q ℓ p n : ℕ} {v0 : ℚ}
    (hq : q.Prime) (hqodd : q ≠ 2) (hl : ℓ.Prime) (hqℓ : q < ℓ)
    (hp : p.Prime) (hdiv : ℓ ∣ p - 1)
    (hn : (1 : ℚ) / (n + 1 : ℚ) < v0 / 2) (hge : n + 1 ≤ ℓ) :
    sgConfigValue ℓ p < v0 := by
  have hconf := sgConfigValue_le_tail hq hqodd hl hqℓ hp hdiv
  have htail := sg_tail_le_two_div hl
  have hle2 : sgConfigValue ℓ p ≤ 2 / (ℓ : ℚ) := hconf.trans htail
  have hnpos : (0 : ℚ) < (n + 1 : ℚ) := by positivity
  have hgeQ : (n : ℚ) + 1 ≤ ℓ := by exact_mod_cast hge
  have hinv : (1 : ℚ) / ℓ ≤ 1 / (n + 1 : ℚ) := by
    exact one_div_le_one_div_of_le hnpos hgeQ
  have htwoell : (2 : ℚ) / ℓ = 2 * (1 / (ℓ : ℚ)) := by ring
  have htwon : (2 : ℚ) / (n + 1 : ℚ) = 2 * (1 / (n + 1 : ℚ)) := by ring
  nlinarith


/-- `c` is the largest value of a configuration allowed by `q`. -/
abbrev IsConfigMax (q : ℕ) (c : ℚ) : Prop :=
  IsGeneralQConfigurationMaximum q c

/-- The maximum of the two configuration families exists. -/
theorem exists_configMax {q : ℕ} (hq : q.Prime) (hqodd : q ≠ 2) :
    ∃ c : ℚ, IsConfigMax q c := by
  classical
  let p0 : ℕ := leastPC1 q
  let v0 : ℚ := qConfigValue q p0
  have hp0prime : p0.Prime := leastPC1_prime hq.ne_zero
  have hp0dvd : q ∣ p0 - 1 := leastPC1_dvd_pred hq.ne_zero
  have hv0pos : 0 < v0 := qConfigValue_pos hq hp0prime
  have hv0half : 0 < v0 / 2 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (K := ℚ) hv0half
  let N : ℕ := n + 1
  let C : Finset ℚ := configurationCandidates q N
  have hCnonempty : C.Nonempty := configurationCandidates_nonempty q N
  let M : ℚ := C.max' hCnonempty
  have hMmem : M ∈ C := Finset.max'_mem C hCnonempty
  have hMconfig : IsGeneralQConfigurationValue q M :=
    isGeneralQConfigurationValue_of_mem_configurationCandidates hq hMmem
  have hbasemem : v0 ∈ C := by
    dsimp [C, configurationCandidates, v0, p0]
    exact Finset.mem_insert_self _ _
  have hbaseleM : v0 ≤ M := Finset.le_max' C v0 hbasemem
  refine ⟨M, hMconfig, ?_⟩
  intro v hv
  rcases hv with hvA | hvB
  · obtain ⟨p, hp, hdvd, rfl⟩ := hvA
    have hlep : p0 ≤ p := leastPC1_le_of_dvd_pred hq.ne_zero hp hdvd
    have hmono : qConfigValue q p ≤ v0 :=
      qConfigValue_antitone_in_prime hq hp0prime hp hlep
    exact hmono.trans hbaseleM
  · obtain ⟨ℓ, p, hℓprime, hqℓ, hp, hdvd, rfl⟩ := hvB
    by_cases hsmall : ℓ < N
    · have hp0ℓprime : (leastPC1 ℓ).Prime := leastPC1_prime hℓprime.ne_zero
      have hp0ℓdvd : ℓ ∣ leastPC1 ℓ - 1 := leastPC1_dvd_pred hℓprime.ne_zero
      have hlep : leastPC1 ℓ ≤ p := leastPC1_le_of_dvd_pred hℓprime.ne_zero hp hdvd
      have hmono : sgConfigValue ℓ p ≤ sgConfigValue ℓ (leastPC1 ℓ) :=
        sgConfigValue_antitone_in_prime hℓprime hp0ℓprime hp hlep
      have hℓmemfilter : ℓ ∈ (Finset.range N).filter (fun x => x.Prime ∧ q < x) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_range.mpr hsmall, hℓprime, hqℓ⟩
      have hcandmem : sgConfigValue ℓ (leastPC1 ℓ) ∈ C := by
        dsimp [C, configurationCandidates]
        apply Finset.mem_insert_of_mem
        rw [Finset.mem_image]
        exact ⟨ℓ, hℓmemfilter, rfl⟩
      exact hmono.trans (Finset.le_max' C _ hcandmem)
    · have hge : n + 1 ≤ ℓ := by
        dsimp [N] at hsmall
        exact Nat.le_of_not_lt hsmall
      have hltbase : sgConfigValue ℓ p < v0 :=
        sgConfigValue_lt_of_large hq hqodd hℓprime hqℓ hp hdvd hn hge
      exact (hltbase.trans_le hbaseleM).le

/-- The configuration maximum is unique. -/
theorem configMax_unique {q : ℕ} {c d : ℚ}
    (hc : IsConfigMax q c) (hd : IsConfigMax q d) : c = d := by
  apply le_antisymm
  · exact hd.2 c hc.1
  · exact hc.2 d hd.1

/-- The configuration maximum is positive. -/
theorem configMax_pos {q : ℕ} (hq : q.Prime) {c : ℚ} (hc : IsConfigMax q c) :
    0 < c := by
  rcases hc.1 with hvA | hvB
  · obtain ⟨p, hp, hdvd, rfl⟩ := hvA
    exact qConfigValue_pos hq hp
  · obtain ⟨ℓ, p, hℓ, hqℓ, hp, hdvd, rfl⟩ := hvB
    exact sgConfigValue_pos hℓ hp


lemma minFac_mul_prime_prime_sq_eq_of_lt {q ℓ p : ℕ}
    (hq : q.Prime) (hℓ : ℓ.Prime) (hp : p.Prime)
    (hqℓ : q < ℓ) (hℓp : ℓ < p) :
    (p * ℓ * q ^ 2).minFac = q := by
  have hqdvd : q ∣ p * ℓ * q ^ 2 := by
    have hq2dvd : q ^ 2 ∣ p * ℓ * q ^ 2 := dvd_mul_left (q ^ 2) (p * ℓ)
    exact (dvd_pow_self q (by norm_num : 2 ≠ 0)).trans (dvd_mul_left (q ^ 2) (p * ℓ))
  have hn1 : p * ℓ * q ^ 2 ≠ 1 := by
    intro hn1
    rw [hn1] at hqdvd
    exact hq.not_dvd_one hqdvd
  have hmfprime : ((p * ℓ * q ^ 2).minFac).Prime := Nat.minFac_prime hn1
  have hmfdvd : (p * ℓ * q ^ 2).minFac ∣ p * ℓ * q ^ 2 := Nat.minFac_dvd _
  have hle : (p * ℓ * q ^ 2).minFac ≤ q := Nat.minFac_le_of_dvd hq.two_le hqdvd
  rcases (hmfprime.dvd_mul).mp hmfdvd with hpe | hq2div
  · rcases (hmfprime.dvd_mul).mp hpe with hpdiv | hℓdiv
    · have hmf_eq_p : (p * ℓ * q ^ 2).minFac = p :=
        (Nat.prime_dvd_prime_iff_eq hmfprime hp).mp hpdiv
      have hp_le_q : p ≤ q := by
        rw [hmf_eq_p] at hle
        exact hle
      exact False.elim ((not_lt_of_ge hp_le_q) (hqℓ.trans hℓp))
    · have hmf_eq_ell : (p * ℓ * q ^ 2).minFac = ℓ :=
        (Nat.prime_dvd_prime_iff_eq hmfprime hℓ).mp hℓdiv
      have hell_le_q : ℓ ≤ q := by
        rw [hmf_eq_ell] at hle
        exact hle
      exact False.elim ((not_lt_of_ge hell_le_q) hqℓ)
  · have hqdiv : (p * ℓ * q ^ 2).minFac ∣ q := hmfprime.dvd_of_dvd_pow hq2div
    exact (Nat.prime_dvd_prime_iff_eq hmfprime hq).mp hqdiv

lemma coprime_primePrime_card_q_sq {q ℓ p : ℕ}
    (hq : q.Prime) (hℓ : ℓ.Prime) (hp : p.Prime)
    (hqℓ : q < ℓ) (hℓp : ℓ < p) :
    (p * ℓ).Coprime (q ^ 2) := by
  have hpqne : p ≠ q := by omega
  have hℓqne : ℓ ≠ q := by omega
  have hpq : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpqne
  have hℓq : ℓ.Coprime q := (Nat.coprime_primes hℓ hq).mpr hℓqne
  have hpq2 : p.Coprime (q ^ 2) := hpq.pow_right 2
  have hℓq2 : ℓ.Coprime (q ^ 2) := hℓq.pow_right 2
  exact Nat.coprime_mul_iff_left.mpr ⟨hpq2, hℓq2⟩

/-- The scoped `C_p ⋊ C_ℓ` configuration times the required cyclic `C_{q²}`
factor is in the general-`q` scope. -/
theorem primePrime_product_in_scope {q ℓ p : ℕ} [NeZero q] [NeZero ℓ] [NeZero p]
    (hq : q.Prime) (hqodd : q ≠ 2) (hℓ : ℓ.Prime) (hqℓ : q < ℓ)
    (hp : p.Prime) (hdiv : ℓ ∣ p - 1)
    (E : PrimePrimeConfig ℓ p) :
    GeneralQScope q (E.group × cyclicZMod (q ^ 2)) := by
  classical
  have hℓp : ℓ < p := by
    have hpgt1 : 1 < p := hp.one_lt
    have hle : ℓ ≤ p - 1 := Nat.le_of_dvd (by omega) hdiv
    omega
  have hmcard : Fintype.card (cyclicZMod (q ^ 2)) = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_cyclicZMod (q ^ 2)
  have hcard : Fintype.card (E.group × cyclicZMod (q ^ 2)) = p * ℓ * q ^ 2 := by
    rw [Fintype.card_prod, E.card_group, hmcard]
  have hmin : (Fintype.card (E.group × cyclicZMod (q ^ 2))).minFac = q := by
    rw [hcard]
    exact minFac_mul_prime_prime_sq_eq_of_lt hq hℓ hp hqℓ hℓp
  have hodd : ¬ 2 ∣ Fintype.card (E.group × cyclicZMod (q ^ 2)) := by
    intro h2
    have hle : (Fintype.card (E.group × cyclicZMod (q ^ 2))).minFac ≤ 2 :=
      Nat.minFac_le_of_dvd (by norm_num) h2
    rw [hmin] at hle
    have hq3 : 3 ≤ q := by
      have h2q : 2 ≤ q := hq.two_le
      omega
    omega
  have hq2dvd : q ^ 2 ∣ Fintype.card (E.group × cyclicZMod (q ^ 2)) := by
    rw [hcard]
    exact dvd_mul_left (q ^ 2) (p * ℓ)
  have hnnbase : ¬ Group.IsNilpotent E.group := E.not_nilpotent_group hp hℓ hdiv
  have hnn : ¬ Group.IsNilpotent (E.group × cyclicZMod (q ^ 2)) := by
    intro hnil
    have hproj : Function.Surjective (MonoidHom.fst E.group (cyclicZMod (q ^ 2))) := by
      intro x
      exact ⟨(x, 1), rfl⟩
    exact hnnbase (Group.nilpotent_of_surjective _ hproj)
  exact ⟨hodd, hmin, hq2dvd, hnn⟩

/-- The `psiRatio` of the scoped prime-prime configuration product is the
shape-B configuration value. -/
theorem psiRatio_primePrime_product {q ℓ p : ℕ} [NeZero q] [NeZero ℓ] [NeZero p]
    (hq : q.Prime) (hℓ : ℓ.Prime) (hqℓ : q < ℓ)
    (hp : p.Prime) (hdiv : ℓ ∣ p - 1)
    (E : PrimePrimeConfig ℓ p) :
    psiRatio (E.group × cyclicZMod (q ^ 2)) = sgConfigValue ℓ p := by
  classical
  have hℓp : ℓ < p := by
    have hpgt1 : 1 < p := hp.one_lt
    have hle : ℓ ≤ p - 1 := Nat.le_of_dvd (by omega) hdiv
    omega
  have hmcard : Fintype.card (cyclicZMod (q ^ 2)) = q ^ 2 := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_cyclicZMod (q ^ 2)
  have hcopnat : (p * ℓ).Coprime (q ^ 2) :=
    coprime_primePrime_card_q_sq hq hℓ hp hqℓ hℓp
  have hcoptype : (Fintype.card E.group).Coprime (Fintype.card (cyclicZMod (q ^ 2))) := by
    rw [E.card_group, hmcard]
    exact hcopnat
  rw [psiRatio_prod_of_coprime _ _ hcoptype,
    E.psiRatio_group_formula hp hℓ hdiv, psiRatio_of_cyclic, mul_one]
  rw [sgConfigValue]
  ring


/-- Some group in the general-`q` scope attains the configuration maximum. -/
theorem configMax_attained {q : ℕ} (hq : q.Prime) (hqodd : q ≠ 2)
    {c : ℚ} (hc : IsConfigMax q c) :
    ∃ (G : Type) (gi : Group G) (fi : Fintype G),
      @GeneralQScope q G gi fi ∧ @psiRatio G gi fi = c := by
  rcases hc.1 with hvA | hvB
  · obtain ⟨p, hp, hdvd, hcval⟩ := hvA
    obtain ⟨E⟩ := exists_cyclicPrimePowerConfig hp hq hdvd
    haveI : NeZero p := ⟨hp.ne_zero⟩
    haveI : NeZero q := ⟨hq.ne_zero⟩
    obtain ⟨hodd, hmin, hq2, hnn⟩ := E.group_in_scope hp hq hqodd hdvd
    refine ⟨E.group, inferInstance, inferInstance, ⟨hodd, hmin, hq2, hnn⟩, ?_⟩
    rw [E.psiRatio_group_formula hp hq hdvd, hcval]
    rfl
  · obtain ⟨ℓ, p, hℓ, hqℓ, hp, hdvd, hcval⟩ := hvB
    obtain ⟨E⟩ := exists_primePrimeConfig hp hℓ hdvd
    haveI : NeZero p := ⟨hp.ne_zero⟩
    haveI : NeZero q := ⟨hq.ne_zero⟩
    haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
    refine ⟨E.group × cyclicZMod (q ^ 2), inferInstance, inferInstance,
      primePrime_product_in_scope hq hqodd hℓ hqℓ hp hdvd E, ?_⟩
    rw [psiRatio_primePrime_product hq hℓ hqℓ hp hdvd E, hcval]

end PsiQ2
