import PsiQ2.General.CoprimeActions
import PsiQ2.General.CyclicArithmetic
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-!
# Elementary structural steps for the residual q² proof
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

variable {G : Type*} [Group G] [Fintype G]

lemma exists_cyclic_sylow_le_zpowers {r : ℕ} (hr : r.Prime) (x : G)
    (hnot : ¬ r ∣ (Subgroup.zpowers x).index) :
    ∃ P : Sylow r G, (P : Subgroup G) ≤ Subgroup.zpowers x ∧ IsCyclic P := by
  classical
  haveI : Fact r.Prime := ⟨hr⟩
  let C : Subgroup G := Subgroup.zpowers x
  have hdvd : r ^ (Nat.card G).factorization r ∣ Nat.card C := by
    have hfactdvd : r ^ (Nat.card G).factorization r ∣ Nat.card G :=
      Nat.ordProj_dvd (Nat.card G) r
    have hcop : (r ^ (Nat.card G).factorization r).Coprime C.index := by
      exact (Nat.Prime.coprime_pow_of_not_dvd hr hnot).symm
    have hcardmul : Nat.card C * C.index = Nat.card G := Subgroup.card_mul_index C
    have hfactdvdprod : r ^ (Nat.card G).factorization r ∣ Nat.card C * C.index := by
      exact hcardmul ▸ hfactdvd
    exact Nat.Coprime.dvd_of_dvd_mul_right hcop hfactdvdprod
  obtain ⟨K, hKcard, hKC⟩ := Sylow.exists_subgroup_card_pow_prime_le hr C hdvd
  let P : Sylow r G := Sylow.ofCard K hKcard
  refine ⟨P, ?_, ?_⟩
  · change K ≤ C
    exact hKC
  · change IsCyclic K
    exact Subgroup.isCyclic_of_le hKC

end PsiQ2

namespace PsiQ2

variable {G : Type*} [Group G] [Fintype G]

lemma le_normalizer_of_le_of_isCyclic {C P : Subgroup G} [IsCyclic C] (hPC : P ≤ C) :
    C ≤ Subgroup.normalizer (P : Set G) := by
  rw [Subgroup.le_set_normalizer_iff]
  intro c hc y hy
  letI : CommGroup C := IsCyclic.commGroup (α := C)
  have hyC : y ∈ C := hPC hy
  have hcommC : (⟨c, hc⟩ : C) * (⟨y, hyC⟩ : C) = (⟨y, hyC⟩ : C) * (⟨c, hc⟩ : C) :=
    mul_comm _ _
  have hcommG : c * y = y * c := congrArg Subtype.val hcommC
  have heq : c * y * c⁻¹ = y := by
    calc
      c * y * c⁻¹ = (y * c) * c⁻¹ := by rw [hcommG]
      _ = y := by group
  rwa [heq]

end PsiQ2

namespace PsiQ2

variable {G : Type*} [Group G] [Fintype G]

lemma sylow_normal_of_le_zpowers_small_index {r : ℕ} (hr : r.Prime)
    (hrG : r ∣ Nat.card G) (hodd : ¬ 2 ∣ Nat.card G) (x : G)
    (hlt : (Subgroup.zpowers x).index < 2 * r)
    (hnot : ¬ r ∣ (Subgroup.zpowers x).index)
    (P : Sylow r G) (hPC : (P : Subgroup G) ≤ Subgroup.zpowers x) :
    P.Normal := by
  classical
  haveI : Fact r.Prime := ⟨hr⟩
  let C : Subgroup G := Subgroup.zpowers x
  let N : Subgroup G := Subgroup.normalizer ((P : Subgroup G) : Set G)
  have hCN : C ≤ N := by
    dsimp [C, N]
    exact le_normalizer_of_le_of_isCyclic hPC
  have hdividx : N.index ∣ C.index := Subgroup.index_dvd_of_le hCN
  have hle : N.index ≤ C.index := Nat.le_of_dvd (Subgroup.index_pos) hdividx
  have hNlt : N.index < 2 * r := lt_of_le_of_lt hle hlt
  have hcardEq : Nat.card (Sylow r G) = N.index := by
    dsimp [N]
    exact Sylow.card_eq_index_normalizer P
  have hmod : N.index ≡ 1 [MOD r] := by
    rw [← hcardEq]
    exact card_sylow_modEq_one r G
  have hmoddef : N.index % r = 1 % r := hmod
  have h1r : 1 < r := hr.one_lt
  have hmodm : N.index % r = 1 := by
    rw [Nat.mod_eq_of_lt h1r] at hmoddef
    exact hmoddef
  have hq : N.index / r < 2 := by
    rw [Nat.div_lt_iff_lt_mul hr.pos]
    exact hNlt
  have hdecomp : r * (N.index / r) + 1 = N.index := by
    simpa [hmodm] using Nat.div_add_mod N.index r
  have hsmall : ∀ q : ℕ, q < 2 → q = 0 ∨ q = 1 := by
    intro q hq'
    omega
  have hqcases : N.index / r = 0 ∨ N.index / r = 1 := hsmall (N.index / r) hq
  have hcases : N.index = 1 ∨ N.index = r + 1 := by
    cases hqcases with
    | inl hq0 =>
        left
        rw [hq0, mul_zero, zero_add] at hdecomp
        exact hdecomp.symm
    | inr hq1 =>
        right
        rw [hq1, mul_one] at hdecomp
        exact hdecomp.symm
  cases hcases with
  | inl hN1 =>
      have hNtop : N = ⊤ := Subgroup.index_eq_one.mp hN1
      dsimp [N] at hNtop
      exact Subgroup.normalizer_eq_top_iff.mp hNtop
  | inr hNr1 =>
      exfalso
      have hrne2 : r ≠ 2 := by
        intro h2
        subst r
        exact hodd hrG
      have hrodd : Odd r := hr.odd_of_ne_two hrne2
      have h2dvdNr : 2 ∣ N.index := by
        rw [hNr1]
        obtain ⟨k, hk⟩ := hrodd
        use k + 1
        omega
      exact hodd (h2dvdNr.trans (Subgroup.index_dvd_card N))

end PsiQ2

namespace PsiQ2

variable {G : Type*} [Group G] [Fintype G]

/-- **T-Step2.** A cyclic subgroup of index `< 2r` whose index is not divisible
by the odd prime divisor `r` contains a normal cyclic Sylow `r`-subgroup. -/
theorem exists_normal_cyclic_sylow_of_small_index {r : ℕ} (hr : r.Prime)
    (hrG : r ∣ Nat.card G) (hodd : ¬ 2 ∣ Nat.card G) (x : G)
    (hlt : (Subgroup.zpowers x).index < 2 * r)
    (hnot : ¬ r ∣ (Subgroup.zpowers x).index) :
    ∃ P : Sylow r G, P.Normal ∧ IsCyclic P := by
  obtain ⟨P, hle, hcyc⟩ := exists_cyclic_sylow_le_zpowers hr x hnot
  exact ⟨P, sylow_normal_of_le_zpowers_small_index hr hrG hodd x hlt hnot P hle, hcyc⟩

end PsiQ2

namespace PsiQ2

variable {G : Type*} [Group G] [Fintype G]

/-- **T-Step4a.** If the coprime prime-power normal cyclic subgroup is centralised
by its complement, the normalised sum of element orders descends unchanged. -/
theorem psiRatio_eq_of_centralising_complement {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hcard : Nat.card P = p ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hcentral : ∀ f : F, f ∈ centralizerIn P F) :
    psiRatio G = psiRatio F := by
  have hpsiG : psi G = psi P * psi F := by
    have hid := psi_eq_of_prime_power_complement
      (P := P) (F := F) hp ha hcard hcomp hcop
    have hZ : centralizerIn P F = ⊤ := by
      ext f
      exact ⟨fun _ => trivial, fun _ => hcentral f⟩
    rw [hZ] at hid
    have hzero :
        (∑ f ∈ (Finset.univ : Finset F) with f ∉ (⊤ : Subgroup F), orderOf f) = 0 := by
      simp
    rw [hzero, mul_zero, add_zero] at hid
    have hpsiTop : psi (⊤ : Subgroup F) = psi F := by
      exact psi_mulEquiv (Subgroup.topEquiv (G := F))
    rwa [hpsiTop] at hid
  have hcardG : Fintype.card G = Fintype.card P * Fintype.card F := by
    have hnat := hcomp.card_mul_card
    repeat rw [Nat.card_eq_fintype_card] at hnat
    exact hnat.symm
  have hcopFT : (Fintype.card P).Coprime (Fintype.card F) := by
    simpa [Nat.card_eq_fintype_card] using hcop
  have hpsiP : psi P = psiC (Fintype.card P) := psi_of_cyclic P
  rw [psiRatio, psiRatio, hpsiG, hpsiP, hcardG, psiC_mul_coprime hcopFT]
  rw [Nat.cast_mul, Nat.cast_mul]
  have hp0nat : 0 < psiC (Fintype.card P) := psiC_pos Fintype.card_ne_zero
  have hp0 : (psiC (Fintype.card P) : ℚ) ≠ 0 := by
    exact_mod_cast hp0nat.ne'
  exact mul_div_mul_left _ _ hp0


end PsiQ2
