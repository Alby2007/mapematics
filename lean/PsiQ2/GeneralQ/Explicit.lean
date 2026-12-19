import PsiQ2.GeneralQ.TiesComplete
import PsiQ2.GeneralQ.Conditional
import PsiQ2.GeneralQ.SGStrictCertificates

/-!
# Explicit extremal shapes under the strict Sophie Germain condition

This module combines the numerical uniqueness theorem with the group-theoretic
equality classification.  In the faithful prime-prime case it also records the
forced divisibility `q² ∣ m` of the complementary cyclic factor.  This is the
correct general form: the `q`-primary part of an extremal group may have
exponent larger than two, so it cannot in general be split off as a single
`C_{q²}` factor coprime to the remaining cyclic factor.
-/

namespace PsiQ2

universe u

lemma qsq_dvd_primePrimeExtremal_factor {q ℓ p : ℕ}
    (hq : q.Prime) (hℓ : ℓ.Prime) (hqℓ : q < ℓ)
    (hp : p.Prime) (hdvd : ℓ ∣ p - 1)
    {G : Type u} [Group G] [Fintype G]
    (hq2G : q^2 ∣ Fintype.card G)
    (hext : IsPrimePrimeExtremalAt ℓ p G) :
    ∃ m : ℕ, 0 < m ∧ q^2 ∣ m ∧ m.Coprime (ℓ*p) ∧
      ∃ E : PrimePrimeConfig ℓ p, Nonempty (G ≃* E.group × cyclicZMod m) := by
  classical
  obtain ⟨m, hmpos, hmcop, E, ⟨e⟩⟩ := hext
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  haveI : NeZero m := ⟨hmpos.ne'⟩
  have hℓp : ℓ < p := by
    have hp2 : 2 ≤ p := hp.two_le
    have hpredpos : 0 < p - 1 := by omega
    have hle : ℓ ≤ p - 1 := Nat.le_of_dvd hpredpos hdvd
    omega
  have hqneℓ : q ≠ ℓ := ne_of_lt hqℓ
  have hqnelp : q ≠ p := by omega
  have hcopqℓ : q.Coprime ℓ := (Nat.coprime_primes hq hℓ).mpr hqneℓ
  have hcopqp : q.Coprime p := (Nat.coprime_primes hq hp).mpr hqnelp
  have hcopq2prod : (q^2).Coprime (p*ℓ) := by
    rw [Nat.coprime_mul_iff_right]
    exact ⟨(hcopqp).pow_left 2, (hcopqℓ).pow_left 2⟩
  have hmcard : Fintype.card (cyclicZMod m) = m := by
    rw [← Nat.card_eq_fintype_card]
    exact natCard_cyclicZMod m
  have hcardprod : Fintype.card (E.group × cyclicZMod m) = (p*ℓ)*m := by
    rw [Fintype.card_prod, E.card_group, hmcard]
  have hcardG : Fintype.card G = (p*ℓ)*m := by
    calc
      Fintype.card G = Fintype.card (E.group × cyclicZMod m) :=
        Fintype.card_congr e.toEquiv
      _ = (p*ℓ)*m := hcardprod
  have hq2div : q^2 ∣ (p*ℓ)*m := by
    rw [← hcardG]
    exact hq2G
  have hq2m : q^2 ∣ m := hcopq2prod.dvd_of_dvd_mul_left hq2div
  exact ⟨m, hmpos, hq2m, hmcop, E, ⟨e⟩⟩


/-- The faithful prime-prime extremal shape, refined by the fact that the
coprime cyclic factor contains the full `q²` part of the group order. -/
def IsPrimePrimeQExtremalAt (q ℓ p : ℕ) (G : Type u) [Group G] : Prop :=
  ∃ m : ℕ, 0 < m ∧ q^2 ∣ m ∧ m.Coprime (ℓ*p) ∧
    ∃ E : PrimePrimeConfig ℓ p, Nonempty (G ≃* E.group × cyclicZMod m)

/-- Explicit extremal shapes under the strict Sophie Germain condition.  The
family-A prime is the least progression prime, and the family-B configuration
is displayed as a Sophie Germain pair.  In the family-B case the usual coprime
cyclic factor is refined by the necessary divisibility `q² ∣ m`. -/
def IsGeneralQExplicitExtremal (q : ℕ) (c : ℚ) (G : Type u) [Group G] : Prop :=
  (c = qConfigValue q (familyAPrime q) ∧
      IsCyclicPrimePowerExtremalAt q (familyAPrime q) G) ∨
    (∃ ℓ : ℕ, IsSGPrimeAbove q ℓ ∧
      c = sgConfigValue ℓ (2 * ℓ + 1) ∧
      IsPrimePrimeQExtremalAt q ℓ (2 * ℓ + 1) G)

/-- Every explicit extremal group attains the corresponding maximal value. -/
theorem psiRatio_eq_of_isGeneralQExplicitExtremal {q : ℕ} {c : ℚ}
    (hq : q.Prime) (G : Type u) [Group G] [Fintype G]
    (hext : IsGeneralQExplicitExtremal q c G) :
    psiRatio G = c := by
  classical
  rcases hext with hA | hB
  · obtain ⟨hcval, hshape⟩ := hA
    have hq0 : q ≠ 0 := hq.ne_zero
    have hpA : (familyAPrime q).Prime := familyAPrime_prime hq0
    have hdvdA : q ∣ familyAPrime q - 1 := familyAPrime_dvd_pred hq0
    have h := psiRatio_eq_qConfigValue_of_extremal hpA hq hdvdA G hshape
    rw [hcval]
    exact h
  · obtain ⟨ℓ, hsg, hcval, hshape⟩ := hB
    obtain ⟨hℓ, hpℓ, hqℓ⟩ := hsg
    obtain ⟨m, hmpos, hq2m, hmcop, E, hnonempty⟩ := hshape
    have horig : IsPrimePrimeExtremalAt ℓ (2*ℓ+1) G :=
      ⟨m, hmpos, hmcop, E, hnonempty⟩
    have hdvd : ℓ ∣ 2*ℓ+1 - 1 := by
      use 2
      omega
    have h := psiRatio_eq_sgConfigValue_of_extremal hpℓ hℓ hdvd G horig
    rw [hcval]
    exact h

/-- Forward explicit equality classification under the strict Sophie Germain
condition. -/
theorem equality_imp_isGeneralQExplicitExtremal {q : ℕ} {c : ℚ}
    (hq : q.Prime) (h5 : 5 ≤ q) (hstrict : SGConditionStrict q)
    (hc : IsConfigMax q c) (Hnum : Q2HypothesesV3 q c)
    (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hqmin : (Fintype.card G).minFac = q)
    (hq2 : q^2 ∣ Fintype.card G) (hnn : ¬ Group.IsNilpotent G)
    (heqG : psiRatio G = c) :
    IsGeneralQExplicitExtremal q c G := by
  classical
  have hext0 : IsGeneralQExtremal q c G :=
    equality_imp_isGeneralQExtremal hc Hnum G hodd hqmin hq2 hnn heqG
  have huniq := unique_maximiser_of_sgConditionStrict hq h5 hstrict hc
  rcases huniq with hAunique | hBunique
  · obtain ⟨hcA, hxuniq, hBne⟩ := hAunique
    rcases hext0 with hEA | hEB
    · obtain ⟨p, hp, hdvd, hcval, hshape⟩ := hEA
      have hp_eq : p = familyAPrime q := hxuniq p hp hdvd hcval.symm
      left
      refine ⟨hcA, ?_⟩
      rwa [hp_eq] at hshape
    · obtain ⟨ℓ, p, hℓ, hqℓ, hp, hdvd, hcval, hshape⟩ := hEB
      exact False.elim (hBne ℓ p hℓ hqℓ hp hdvd hcval.symm)
  · obtain ⟨e, heSG, hcB, hBuniq, hAne⟩ := hBunique
    rcases hext0 with hEA | hEB
    · obtain ⟨p, hp, hdvd, hcval, hshape⟩ := hEA
      exact False.elim (hAne p hp hdvd hcval.symm)
    · obtain ⟨ℓ, p, hℓ, hqℓ, hp, hdvd, hcval, hshape⟩ := hEB
      obtain ⟨hℓeq, hpeq⟩ := hBuniq ℓ p hℓ hqℓ hp hdvd hcval.symm
      subst ℓ
      subst p
      have hshape_refined_raw :=
        qsq_dvd_primePrimeExtremal_factor hq heSG.1 heSG.2.2 hp hdvd hq2 hshape
      obtain ⟨m, hmpos, hq2m, hmcop, E, hnonempty⟩ := hshape_refined_raw
      exact Or.inr ⟨e, heSG, hcB, ⟨m, hmpos, hq2m, hmcop, E, hnonempty⟩⟩



/-- The explicit sharp theorem under the strict Sophie Germain condition:
the maximising cyclic prime is the least family-A progression prime, or the
maximising faithful configuration is the displayed Sophie Germain pair.  In
the family-B case the coprime cyclic factor is refined by `q² ∣ m`. -/
theorem generalQ_sharp_explicit (q : ℕ) (hq : q.Prime) (h11 : 11 ≤ q)
    (hstrict : SGConditionStrict q) (c : ℚ) (hc : IsConfigMax q c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q^2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsGeneralQExplicitExtremal q c G) := by
  intro hodd hqmin hq2 hnn
  have hcond : SGCondition q := SGConditionStrict.imp_sgCondition hstrict
  have hstep : (q : ℚ) + 3 < 4 * q * (q + 2) * c :=
    step1_of_sgCondition hq (by omega) hcond hc
  have Hnum : Q2HypothesesV3 q c := configMax_hypotheses hq h11 hc hstep
  constructor
  · exact parametric_bound_v3 Hnum G hodd hqmin hq2 hnn
  · constructor
    · intro heqG
      exact equality_imp_isGeneralQExplicitExtremal hq (by omega) hstrict hc Hnum
        G hodd hqmin hq2 hnn heqG
    · intro hext
      exact psiRatio_eq_of_isGeneralQExplicitExtremal hq G hext

/-- The unconditional finite-range form of the explicit sharp theorem. -/
theorem generalQ_sharp_explicit_of_le_1000 (q : ℕ) (hq : q.Prime)
    (h11 : 11 ≤ q) (h1000 : q ≤ 1000) (c : ℚ) (hc : IsConfigMax q c)
    (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q^2 ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsGeneralQExplicitExtremal q c G) := by
  have hstrict : SGConditionStrict q := sgConditionStrict_of_le q hq (by omega) h1000
  exact generalQ_sharp_explicit q hq h11 hstrict c hc G

end PsiQ2
