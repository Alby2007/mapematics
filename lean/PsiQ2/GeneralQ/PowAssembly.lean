import PsiQ2.General.SylowIndexInvSq
import PsiQ2.GeneralQ.Equality
import PsiQ2.GeneralQ.PowConfig
import PsiQ2.Parametric.HypothesesV5
import PsiQ2.Parametric.PowClassification

/-!
# The assembly for `qᵏ` (GT Brief 15, P5)

One strong induction on `|G|` proves: if `G` has odd order, smallest prime
divisor `q`, order divisible by `qᵏ` and is not nilpotent, and if
`c ≤ ψ′(G)` for the configuration maximum `c`, then `G` has one of the
extremal shapes.  Unconditional: the only hypothesis on `c` is
`IsPowConfigMax q k c`.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

/-- The largest prime divisor of a non-nilpotent group exceeds its smallest
prime divisor. -/
theorem largest_prime_factor_prime_and_gt_minFac_pow {G : Type u} [Group G] [Fintype G]
    {q r : ℕ} (hqprime : q.Prime) (hq : (Fintype.card G).minFac = q)
    (hnonnil : ¬ Group.IsNilpotent G) (hr : (Fintype.card G).maxPrimeFac = r) :
    r.Prime ∧ q < r := by
  have hn0 : Fintype.card G ≠ 0 := Fintype.card_ne_zero
  have hqdvd : q ∣ Fintype.card G := hq ▸ Nat.minFac_dvd _
  have hn1 : 1 < Fintype.card G :=
    lt_of_lt_of_le hqprime.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqdvd)
  have hrprime : r.Prime := hr ▸ Nat.prime_maxPrimeFac_of_one_lt hn1
  have hrdvd : r ∣ Fintype.card G := hr ▸ Nat.maxPrimeFac_dvd
  have hqle : q ≤ r := hq ▸ Nat.minFac_le_of_dvd hrprime.two_le hrdvd
  refine ⟨hrprime, lt_of_le_of_ne hqle fun hqr => hnonnil ?_⟩
  have : Fact q.Prime := ⟨hqprime⟩
  have hpg : IsPGroup q G := by
    rw [isPGroup_iff_primeFactors_card_subset hqprime.ne_zero]
    intro p hp
    rw [Nat.Prime.primeFactors hqprime, Finset.mem_singleton]
    have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpdvd : p ∣ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.dvd_of_mem_primeFactors hp
    have h1 : (Fintype.card G).minFac ≤ p := Nat.minFac_le_of_dvd hpprime.two_le hpdvd
    have h2 : p ≤ (Fintype.card G).maxPrimeFac := Nat.le_maxPrimeFac hn0 hpprime hpdvd
    omega
  exact IsPGroup.isNilpotent hpg

/-- A normal Sylow `r`-subgroup with `r > q` has a complement that inherits
odd order, the smallest prime divisor `q` and divisibility by `qᵏ`. -/
theorem step4_setup_pow {G : Type u} [Group G] [Fintype G] {q k r : ℕ}
    (hqprime : q.Prime) (hqr : q < r) (hrprime : r.Prime)
    (hodd : ¬ 2 ∣ Fintype.card G) (hqmin : (Fintype.card G).minFac = q)
    (hqk : q ^ k ∣ Fintype.card G) (hrdvd : r ∣ Fintype.card G)
    (P : Sylow r G) [P.Normal] :
    ∃ F : Subgroup G, Subgroup.IsComplement' (P : Subgroup G) F ∧
      (∃ a : ℕ, 0 < a ∧ Nat.card P = r ^ a) ∧
      Fintype.card G = Nat.card P * Nat.card F ∧
      (Nat.card P).Coprime (Nat.card F) ∧
      ¬ 2 ∣ Nat.card F ∧ q ^ k ∣ Nat.card F ∧ (Nat.card F).minFac = q := by
  classical
  have : Fact r.Prime := ⟨hrprime⟩
  obtain ⟨F, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime (P.card_coprime_index)
  have hrdvd' : r ∣ Nat.card G := by rwa [Nat.card_eq_fintype_card]
  have hPcard : Nat.card P = r ^ (Nat.card G).factorization r := P.card_eq_multiplicity
  have hcardG : Fintype.card G = Nat.card P * Nat.card F := by
    rw [← Nat.card_eq_fintype_card]
    exact hcomp.card_mul_card.symm
  have hcop : (Nat.card P).Coprime (Nat.card F) := by
    have hidx : Nat.card F = (P : Subgroup G).index := hcomp.card_right
    rw [hidx]
    exact P.card_coprime_index
  have hFdvd : Nat.card F ∣ Fintype.card G := hcardG ▸ dvd_mul_left _ _
  have hqP : q.Coprime (Nat.card P) := by
    rw [hPcard]
    exact ((Nat.coprime_primes hqprime hrprime).mpr hqr.ne).pow_right _
  have hqF : q ∣ Nat.card F := by
    have h : q ∣ Nat.card P * Nat.card F := by
      rw [← hcardG, ← hqmin]
      exact Nat.minFac_dvd _
    exact hqP.dvd_of_dvd_mul_left h
  refine ⟨F, hcomp, ⟨_, hrprime.factorization_pos_of_dvd Nat.card_pos.ne' hrdvd', hPcard⟩,
    hcardG, hcop, fun h => hodd (h.trans hFdvd), ?_, ?_⟩
  · exact (hqP.pow_left k).dvd_of_dvd_mul_left (hcardG ▸ hqk)
  · refine le_antisymm (Nat.minFac_le_of_dvd hqprime.two_le hqF) ?_
    have hne1 : Nat.card F ≠ 1 := fun h1 => hqprime.not_dvd_one (h1 ▸ hqF)
    have h := Nat.minFac_le_of_dvd (Nat.minFac_prime hne1).two_le
      ((Nat.minFac_dvd (Nat.card F)).trans hFdvd)
    rwa [hqmin] at h

/-- **The Step 4b squeeze for a drop prime `ℓ` and exponent `b`.**  If `ℓ`
divides the index of the centraliser and `ℓᵇ ∣ |F|`, then
`ψ′(G) ≤ powConfigValue ℓ b r`; if moreover that value is at most `c` and
`c ≤ ψ′(G)`, all the equality conditions hold. -/
theorem step4b_squeeze_pow {G : Type u} [Group G] [Fintype G]
    {P F : Subgroup G} [P.Normal] [IsCyclic P] {r a ℓ b : ℕ} {c : ℚ}
    (hrprime : r.Prime) (ha : 0 < a) (hcard : Nat.card P = r ^ a)
    (hcomp : Subgroup.IsComplement' P F) (hcop : (Nat.card P).Coprime (Nat.card F))
    (hℓprime : ℓ.Prime) (hℓidx : ℓ ∣ (centralizerIn P F).index)
    (hb : 1 ≤ b) (hℓb : ℓ ^ b ∣ Nat.card F)
    (hmax : powConfigValue ℓ b r ≤ c) (hge : c ≤ psiRatio G) :
    c = powConfigValue ℓ b r ∧ Nat.card P = r ∧ IsCyclic F ∧
      Nat.card (centralizerIn P F) * ℓ = Nat.card F ∧ (Nat.card F).factorization ℓ = b := by
  classical
  have hratio := psiRatio_eq_centralizer_ratio_form (P := P) (F := F) hrprime ha hcard hcomp hcop
  have hucard : (Fintype.card P : ℚ) / psiC (Fintype.card P) = u r a := by
    have h : Fintype.card P = r ^ a := by rw [← hcard, Nat.card_eq_fintype_card]
    rw [u, h]
  rw [hucard] at hratio
  have hs0 : Nat.card F ≠ 0 := Nat.card_pos.ne'
  have hZdvd : Nat.card (centralizerIn P F) ∣ Nat.card F :=
    Subgroup.card_subgroup_dvd_card _
  have hℓquot : ℓ ∣ Nat.card F / Nat.card (centralizerIn P F) := by
    rwa [← Subgroup.index_eq_card_div]
  have hzb := psiC_div_le_dropRatio hs0 hZdvd hℓprime hℓquot hb hℓb
  have hdenpos : (0 : ℚ) < psiC (Nat.card F) := by exact_mod_cast psiC_pos hs0
  rw [← Nat.card_eq_fintype_card (α := F)] at hratio
  have hzZ : (psi (centralizerIn P F) : ℚ) / psiC (Nat.card F) ≤
      (psiC (Nat.card (centralizerIn P F)) : ℚ) / psiC (Nat.card F) := by
    refine div_le_div_of_nonneg_right ?_ hdenpos.le
    have hAAI : psi (centralizerIn P F) ≤ psiC (Fintype.card (centralizerIn P F)) :=
      aaiStatement_proved
    rw [← Nat.card_eq_fintype_card] at hAAI
    exact_mod_cast hAAI
  have hFle : (psi F : ℚ) / psiC (Nat.card F) ≤ 1 := by
    have hAAI : psi F ≤ psiC (Fintype.card F) := aaiStatement_proved
    rw [← Nat.card_eq_fintype_card] at hAAI
    exact (div_le_one hdenpos).mpr (by exact_mod_cast hAAI)
  have hz0 : 0 ≤ (psi (centralizerIn P F) : ℚ) / psiC (Nat.card F) := by positivity
  have hu0 : 0 ≤ u r a := u_nonneg r a
  have hu1 : u r a ≤ 1 := u_le_one hrprime ha
  have hule : u r a ≤ u r 1 := u_prime_pow_le_one hrprime ha
  have hRlt : dropRatio ℓ b < 1 := dropRatio_lt_one hℓprime hb
  have hupper : psiRatio G ≤ powConfigValue ℓ b r := by
    rw [hratio, powConfigValue]
    calc _ ≤ (1 - u r a) * ((psi (centralizerIn P F) : ℚ) / psiC (Nat.card F)) + u r a := by
          have := mul_le_mul_of_nonneg_left hFle hu0
          linarith
      _ ≤ _ := linear_combination_le_corner hule hu1 (hzZ.trans hzb) hRlt.le
  have hval : psiRatio G = powConfigValue ℓ b r := le_antisymm hupper (hmax.trans hge)
  have hcval : c = powConfigValue ℓ b r := le_antisymm (hge.trans hupper) hmax
  obtain ⟨hueq, hzeq, hFeq⟩ := linear_combination_eq_corner hu0 hule hz0 (hzZ.trans hzb) hFle
    (sg_u_prime_one_pos hrprime) (sg_u_prime_one_lt_one hrprime) hRlt
    (hratio.symm.trans hval)
  have ha1 : a = 1 := eq_one_of_u_prime_pow_eq_u_prime_one hrprime ha hueq
  have hcycF : IsCyclic F := by
    apply isCyclic_of_psiC_le_psi
    rw [← Nat.card_eq_fintype_card]
    have h := (div_eq_one_iff_eq hdenpos.ne').mp hFeq
    exact (by exact_mod_cast h.symm : psiC (Nat.card F) = psi F).le
  have hzCeq := le_antisymm hzb (hzeq ▸ hzZ)
  obtain ⟨hfact, hZℓ⟩ :=
    (psiC_div_eq_dropRatio_iff hs0 hZdvd hℓprime hℓquot hb hℓb).mp hzCeq
  exact ⟨hcval, by rw [hcard, ha1, pow_one], hcycF, hZℓ, hfact⟩

/-- **Step 4 for `qᵏ`.**  With a normal cyclic Sylow `r`-subgroup, the
centralising case uses the induction hypothesis on the complement and the
noncentralising case is the squeeze. -/
theorem step4_pow {q k : ℕ} {c : ℚ} (hqprime : q.Prime) (hk : 1 ≤ k)
    (hc : IsPowConfigMax q k c) {G : Type u} [Group G] [Fintype G]
    {r : ℕ} (hrprime : r.Prime) (hqr : q < r)
    (hodd : ¬ 2 ∣ Fintype.card G) (hqmin : (Fintype.card G).minFac = q)
    (hqk : q ^ k ∣ Fintype.card G) (hnonnil : ¬ Group.IsNilpotent G)
    (hrdvd : r ∣ Fintype.card G) (P : Sylow r G) [P.Normal] [IsCyclic P]
    (hge : c ≤ psiRatio G)
    (hrec : ∀ {K : Type u} [Group K] [Fintype K],
      Fintype.card K < Fintype.card G →
      ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = q → q ^ k ∣ Fintype.card K →
      ¬ Group.IsNilpotent K → c ≤ psiRatio K → IsPowExtremal q k c K) :
    IsPowExtremal q k c G := by
  classical
  obtain ⟨F, hcomp, ⟨a, ha, hcard⟩, hcardG, hcop, hoddF, hqkF, hminF⟩ :=
    step4_setup_pow hqprime hqr hrprime hodd hqmin hqk hrdvd P
  by_cases hcentral : ∀ f : F, f ∈ centralizerIn (P : Subgroup G) F
  · have hratio : psiRatio G = psiRatio F :=
      psiRatio_eq_of_centralising_complement (P := (P : Subgroup G)) (F := F)
        hrprime ha hcard hcomp hcop hcentral
    have hlt : Fintype.card F < Fintype.card G := by
      rw [hcardG, ← Nat.card_eq_fintype_card, hcard]
      exact lt_mul_of_one_lt_left Nat.card_pos (Nat.one_lt_pow ha.ne' hrprime.one_lt)
    have hFext : IsPowExtremal q k c F :=
      hrec hlt (by rwa [← Nat.card_eq_fintype_card]) (by rwa [← Nat.card_eq_fintype_card])
        (by rwa [← Nat.card_eq_fintype_card])
        (not_nilpotent_of_centralising_complement hcomp hcentral hnonnil) (hratio ▸ hge)
    rcases hFext with ⟨p, hp, hdiv, hcval, hF⟩ | ⟨ℓ, p, hℓ, hqℓ, hp, hdiv, hcval, hF⟩
    · exact Or.inl ⟨p, hp, hdiv, hcval,
        step4a_eq_pow hp hqprime hrprime hcard hcomp hcop hcentral hF⟩
    · exact Or.inr ⟨ℓ, p, hℓ, hqℓ, hp, hdiv, hcval,
        step4a_eq_primePrime hp hℓ hrprime ha hcard hcomp hcop hcentral hF⟩
  · have hproper : centralizerIn (P : Subgroup G) F ≠ ⊤ :=
      fun htop => hcentral fun f => htop ▸ Subgroup.mem_top f
    obtain ⟨ℓ, hℓ, hℓidx, hℓpred⟩ := exists_prime_dvd_index_centralizerIn_and_dvd_pred
      (P := (P : Subgroup G)) (F := F) hrprime ha hcard hcop hproper
    have hℓF : ℓ ∣ Nat.card F := hℓidx.trans (Subgroup.index_dvd_card _)
    have hqℓ : q ≤ ℓ := hminF ▸ Nat.minFac_le_of_dvd hℓ.two_le hℓF
    have hmax := powConfigValue_le_max hc hℓ hqℓ hrprime hℓpred
    by_cases hℓq : ℓ = q
    · subst hℓq
      rw [ite_eq_left rfl] at hmax
      obtain ⟨hcval, hPr, hcycF, hZ, hfact⟩ := step4b_squeeze_pow hrprime ha hcard hcomp hcop
        hℓ hℓidx hk hqkF hmax hge
      exact Or.inl ⟨r, hrprime, hℓpred, hcval,
        step4b_extremal_pow hrprime hℓ hℓpred hk hcomp hcop hPr hcycF hZ hfact⟩
    · rw [ite_eq_right hℓq] at hmax
      obtain ⟨hcval, hPr, hcycF, hZ, hfact⟩ := step4b_squeeze_pow hrprime ha hcard hcomp hcop
        hℓ hℓidx le_rfl (by rwa [pow_one]) hmax hge
      rw [powConfigValue_one] at hcval
      exact Or.inr ⟨ℓ, r, hℓ, lt_of_le_of_ne hqℓ (Ne.symm hℓq), hrprime, hℓpred, hcval,
        step4b_extremal_primePrime hrprime hℓ hℓpred hcomp hcop hPr hcycF hZ hfact⟩

/-- **P5.**  A group in the `qᵏ` scope with `c ≤ ψ′(G)`, where `c` is the
configuration maximum, has one of the extremal shapes. -/
theorem isPowExtremal_of_le_psiRatio {q k : ℕ} {c : ℚ} (hq : q.Prime) (h3 : 3 ≤ q)
    (hk : 1 ≤ k) (hc : IsPowConfigMax q k c) (G : Type u) [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G) (hqmin : (Fintype.card G).minFac = q)
    (hqk : q ^ k ∣ Fintype.card G) (hnn : ¬ Group.IsNilpotent G)
    (hge : c ≤ psiRatio G) : IsPowExtremal q k c G := by
  classical
  obtain ⟨htau, hinv, hR⟩ := powConfigMax_chain hq h3 hk hc
  have key : ∀ n : ℕ, ∀ {H : Type u} [Group H] [Fintype H], Fintype.card H = n →
      ¬ 2 ∣ Fintype.card H → (Fintype.card H).minFac = q → q ^ k ∣ Fintype.card H →
      ¬ Group.IsNilpotent H → c ≤ psiRatio H → IsPowExtremal q k c H := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H _ _ hcard hoddH hqminH hqkH hnnH hgeH
      have hrec : ∀ {K : Type u} [Group K] [Fintype K],
          Fintype.card K < Fintype.card H →
          ¬ 2 ∣ Fintype.card K → (Fintype.card K).minFac = q → q ^ k ∣ Fintype.card K →
          ¬ Group.IsNilpotent K → c ≤ psiRatio K → IsPowExtremal q k c K := by
        intro K _ _ hlt h1 h2 h4 h5 h6
        exact ih (Fintype.card K) (hcard ▸ hlt) rfl h1 h2 h4 h5 h6
      obtain ⟨r, hrdef⟩ : ∃ r, (Fintype.card H).maxPrimeFac = r := ⟨_, rfl⟩
      obtain ⟨hrprime, hqr⟩ := largest_prime_factor_prime_and_gt_minFac_pow
        (G := H) hq hqminH hnnH hrdef
      have hradd2 : q + 2 ≤ r := add_two_le_of_odd_primes_lt_of_three_le hq h3 hrprime hqr
      have hrdvdF : r ∣ Fintype.card H := hrdef ▸ Nat.maxPrimeFac_dvd
      have hrdvd : r ∣ Nat.card H := by rwa [Nat.card_eq_fintype_card]
      have hoddNat : ¬ 2 ∣ Nat.card H := by rwa [Nat.card_eq_fintype_card]
      obtain ⟨x, hxlt⟩ := exists_zpowers_index_lt_q_mul_of_inv_sq (G := H)
        hq hoddH hqminH hrdef hqr (hinv.trans hR) hgeH
      rcases step1_index_lt_q_mul_r hq h3 hrprime (G := H) hoddNat hqminH hrdvd x hxlt with
        hidxeq | ⟨P, hPnormal, hPcyclic⟩ | ⟨P, hPcyclic, hcountge, hcountlt, hNC⟩
      · obtain ⟨P, F, hPnormal, hcomp, hcycF, hPcyclic | hnil | hcase3⟩ :=
          thm31Statement_proved hrdef x hidxeq
        · exact step4_pow hq hk hc hrprime hqr hoddH hqminH hqkH hnnH hrdvdF P hgeH hrec
        · exact absurd hnil hnnH
        · exact (false_of_primeIndexCase3_of_ge_with_dvd (G := H)
            (fun r' hr' _ hexp => (powConfigMax_case3 hc r' hr' hexp).le) hqminH
            hrprime hqr (by omega) P F hcase3 hgeH).elim
      · exact step4_pow hq hk hc hrprime hqr hoddH hqminH hqkH hnnH hrdvdF P hgeH hrec
      · have hminmax : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ Fintype.card H → q ≤ ℓ ∧ ℓ ≤ r :=
          fun ℓ hℓ hdvd => ⟨hqminH ▸ Nat.minFac_le_of_dvd hℓ.two_le hdvd,
            hrdef ▸ Nat.le_maxPrimeFac Fintype.card_ne_zero hℓ hdvd⟩
        have hbound := psiRatio_le_tauCube (G := H) hq hrprime hoddH hminmax hrdvdF P
          hPcyclic hNC (by omega) (by exact_mod_cast hcountlt) hradd2
        exact absurd hgeH (not_le_of_gt (hbound.trans_lt (htau.trans (hinv.trans hR))))
  exact key (Fintype.card G) rfl hodd hqmin hqk hnn hge

end PsiQ2
