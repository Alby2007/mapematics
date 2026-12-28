import PsiQ2.General.Statements
import PsiQ2.GeneralQ.PowFrontier

/-!
# The odd-order nilpotency criterion from the case `k = 1` (GT Brief 15, P6)

At `q = 3`, `k = 1` the configuration maximum is `85/301`, and for a smallest
prime `q ≥ 5` every configuration value is below `85/301`.  With
`generalQ_sharp_pow` at `k = 1` this proves `HlmCorollary2Statement`.  It is a
second proof of the statement of `hlmCorollary2Statement_proved`, and this
module imports no `HLM` module, directly or indirectly.  Unconditional.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

/-- The value of the configuration at `(3, 7)`. -/
lemma sgConfigValue_three_seven : sgConfigValue 3 7 = 85 / 301 := by
  norm_num [sgConfigValue, u, psiC_three, psiC_seven]

/-- For acting primes `ℓ ≥ 5` every configuration value is below `85/301`. -/
lemma sgConfigValue_lt_of_five_le {ℓ p : ℕ} (hℓ : ℓ.Prime) (h5 : 5 ≤ ℓ) (hp : p.Prime)
    (hdiv : ℓ ∣ p - 1) : sgConfigValue ℓ p < 85 / 301 := by
  have htail := sgConfigValue_le_tail Nat.prime_three (by norm_num) hℓ (by omega) hp hdiv
  have h1 : uApprox (2 * ℓ + 1) ≤ uApprox 11 := uApprox_antitone (by norm_num) (by omega) (by omega)
  have h11 : uApprox 11 = 11 / 111 := by norm_num [uApprox]
  have hℓQ : (5 : ℚ) ≤ ℓ := by exact_mod_cast h5
  have h2 : (1 : ℚ) / ((ℓ : ℚ) ^ 2 - ℓ + 1) ≤ 1 / 21 :=
    one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  calc sgConfigValue ℓ p ≤ 11 / 111 + 1 / 21 := by linarith
    _ < 85 / 301 := by norm_num

lemma seven_le_of_three_dvd_pred {p : ℕ} (hp : p.Prime) (hdiv : 3 ∣ p - 1) : 7 ≤ p := by
  have h2 := hp.two_le
  by_contra hlt
  have h4 : p = 4 := by omega
  subst h4
  exact absurd hp (by norm_num)

/-- At `q = 3` the value `85/301` is attained only at `p = 7`. -/
lemma sgConfigValue_three_lt {p : ℕ} (hp : p.Prime) (h7 : 7 < p) :
    sgConfigValue 3 p < 85 / 301 := by
  have hu : u p 1 < u 7 1 := u_prime_one_strict_anti Nat.prime_seven hp h7
  have hu7 : u 7 1 = 7 / 43 := by norm_num [u, psiC_seven]
  rw [hu7] at hu
  have h : sgConfigValue 3 p = (1 - u p 1) / 7 + u p 1 := by
    rw [sgConfigValue, psiC_three]
    norm_num
  rw [h]
  linarith

/-- **P6.**  The configuration maximum at `q = 3`, `k = 1` is `85/301`. -/
theorem isPowConfigMax_three_one : IsPowConfigMax 3 1 (85 / 301) := by
  refine ⟨Or.inl ⟨7, Nat.prime_seven, by norm_num, ?_⟩, ?_⟩
  · rw [powConfigValue_one, sgConfigValue_three_seven]
  · rintro v (⟨p, hp, hdiv, rfl⟩ | ⟨ℓ, p, hℓ, h3ℓ, hp, hdiv, rfl⟩)
    · rw [powConfigValue_one]
      rcases eq_or_lt_of_le (seven_le_of_three_dvd_pred hp hdiv) with h | h
      · rw [← h, sgConfigValue_three_seven]
      · exact (sgConfigValue_three_lt hp h).le
    · exact (sgConfigValue_lt_of_five_le hℓ
        (add_two_le_of_odd_primes_lt_of_three_le Nat.prime_three le_rfl hℓ h3ℓ) hp hdiv).le

/-- For `q ≥ 5` and `k = 1` the configuration maximum is below `85/301`. -/
theorem powConfigMax_one_lt_of_five_le {q : ℕ} {c : ℚ} (hq : q.Prime) (h5 : 5 ≤ q)
    (hc : IsPowConfigMax q 1 c) : c < 85 / 301 := by
  rcases hc.1 with ⟨p, hp, hdiv, rfl⟩ | ⟨ℓ, p, hℓ, hqℓ, hp, hdiv, rfl⟩
  · rw [powConfigValue_one]
    exact sgConfigValue_lt_of_five_le hq h5 hp hdiv
  · exact sgConfigValue_lt_of_five_le hℓ (h5.trans hqℓ.le) hp hdiv

/-- The actions of `C_n` and `C_q` with the same generator image give
isomorphic semidirect products when `n = q`. -/
lemma nonempty_cyclicAutAction_mulEquiv {p q n : ℕ} (h : n = q)
    (alpha : MulAut (cyclicZMod p)) (hn : alpha ^ n = 1) (hq : alpha ^ q = 1) :
    Nonempty ((cyclicZMod p ⋊[cyclicAutAction alpha hn] cyclicZMod n) ≃*
      (cyclicZMod p ⋊[cyclicAutAction alpha hq] cyclicZMod q)) := by
  subst h
  exact ⟨MulEquiv.refl _⟩

/-- At `k = 1` the first extremal shape is the prime-prime shape. -/
theorem isPowExtremalAt_one_iff {q p : ℕ} (G : Type u) [Group G] :
    IsPowExtremalAt q 1 p G ↔ IsPrimePrimeExtremalAt q p G := by
  constructor
  · rintro ⟨hk, m, hm, hcop, E, ⟨e⟩⟩
    let E' : PrimePrimeConfig q p := ⟨E.alpha, E.alpha_order⟩
    obtain ⟨f⟩ := nonempty_cyclicAutAction_mulEquiv (pow_one q) E.alpha
      (E.alpha_pow_prime_pow hk) E'.alpha_pow_ell
    exact ⟨m, hm, by rwa [mul_comm], E', ⟨e.trans (MulEquiv.prodCongr f (MulEquiv.refl _))⟩⟩
  · rintro ⟨m, hm, hcop, E, ⟨e⟩⟩
    let E' : CyclicPrimePowerConfig p q := ⟨E.alpha, E.alpha_order⟩
    obtain ⟨f⟩ := nonempty_cyclicAutAction_mulEquiv (pow_one q) E.alpha
      (E'.alpha_pow_prime_pow le_rfl) E.alpha_pow_ell
    exact ⟨le_rfl, m, hm, by rwa [mul_comm], E',
      ⟨e.trans (MulEquiv.prodCongr f.symm (MulEquiv.refl _))⟩⟩

/-- Every non-nilpotent group of odd order has `ψ′ ≤ 85/301`, and equality
forces the `(3, 7)` configuration. -/
theorem psiRatio_le_of_odd_of_not_nilpotent {H : Type u} [Group H] [Fintype H]
    (hodd : ¬ 2 ∣ Fintype.card H) (hnn : ¬ Group.IsNilpotent H) :
    psiRatio H ≤ 85 / 301 ∧ (psiRatio H = 85 / 301 → IsPrimePrimeExtremalAt 3 7 H) := by
  classical
  have hne1 : Fintype.card H ≠ 1 := by
    intro h1
    have : Subsingleton H := Fintype.card_le_one_iff_subsingleton.mp h1.le
    exact hnn inferInstance
  obtain ⟨q, hqdef⟩ : ∃ q, (Fintype.card H).minFac = q := ⟨_, rfl⟩
  have hq : q.Prime := hqdef ▸ Nat.minFac_prime hne1
  have hqdvd : q ∣ Fintype.card H := hqdef ▸ Nat.minFac_dvd _
  have hq2 : q ≠ 2 := fun h => hodd (h ▸ hqdvd)
  have h3 : 3 ≤ q := by
    have := hq.two_le
    omega
  obtain ⟨c, hc⟩ := exists_powConfigMax hq h3 le_rfl
  obtain ⟨hle, hiff⟩ := generalQ_sharp_pow q 1 hq h3 le_rfl c hc H hodd hqdef
    (by rwa [pow_one]) hnn
  rcases eq_or_lt_of_le h3 with h | h
  · subst h
    obtain rfl := powConfigMax_unique hc isPowConfigMax_three_one
    refine ⟨hle, fun heq => ?_⟩
    rcases hiff.mp heq with ⟨p, hp, hdiv, hcval, hG⟩ | ⟨ℓ, p, hℓ, h3ℓ, hp, hdiv, hcval, -⟩
    · rw [powConfigValue_one] at hcval
      rcases eq_or_lt_of_le (seven_le_of_three_dvd_pred hp hdiv) with h7 | h7
      · subst h7
        exact (isPowExtremalAt_one_iff H).mp hG
      · exact absurd hcval (sgConfigValue_three_lt hp h7).ne'
    · exact absurd hcval (sgConfigValue_lt_of_five_le hℓ
        (add_two_le_of_odd_primes_lt_of_three_le Nat.prime_three le_rfl hℓ h3ℓ) hp hdiv).ne'
  · have hlt := hle.trans_lt (powConfigMax_one_lt_of_five_le hq
      (add_two_le_of_odd_primes_lt_of_three_le Nat.prime_three le_rfl hq h) hc)
    exact ⟨hlt.le, fun heq => absurd heq hlt.ne⟩

/-- **The odd-order nilpotency criterion**, from `generalQ_sharp_pow` at
`k = 1`: for `H` of odd order, `ψ′(H) > 85/301` forces nilpotence, and a
non-nilpotent `H` with `ψ′(H) = 85/301` is the `(3, 7)` configuration.
Unconditional. -/
theorem oddNilpotencyCriterion_of_pow : HlmCorollary2Statement := by
  intro H _ _ hodd
  refine ⟨fun hlt => ?_, fun hnn heq => (psiRatio_le_of_odd_of_not_nilpotent hodd hnn).2 heq⟩
  by_contra hnn
  exact absurd hlt (not_lt_of_ge (psiRatio_le_of_odd_of_not_nilpotent hodd hnn).1)

end PsiQ2
