import PsiQ2.General.SylowIndexSharp

/-!
# A cyclic subgroup of index below `qr` from `1/q² < c` (GT Brief 15, P3)

In an odd-order group with smallest prime divisor `q` and largest prime divisor
`r > q`, a ratio `ψ′(G) ≥ c` with `c > 1/q²` forces a cyclic subgroup of index
below `qr`.  Unconditional: the only numerical input is `1/q² < c`, which is
weaker than the input `z₀(q) < c` of `General/SylowIndexSharp.lean`.
-/

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

namespace PsiQ2

universe u

/-- **P3.**  `ψ′(G) ≥ c > 1/q²` forces a cyclic subgroup of index below `qr`. -/
theorem exists_zpowers_index_lt_q_mul_of_inv_sq {q r : ℕ} {c : ℚ} (hq : q.Prime)
    {G : Type u} [Group G] [Fintype G]
    (hodd : ¬ 2 ∣ Fintype.card G)
    (hmin : (Fintype.card G).minFac = q)
    (hmax : (Fintype.card G).maxPrimeFac = r)
    (hqr : q < r) (hz : 1 / (q : ℚ) ^ 2 < c) (hge : c ≤ psiRatio G) :
    ∃ x : G, (Subgroup.zpowers x).index < q * r := by
  classical
  let n : ℕ := Fintype.card G
  have hn0 : n ≠ 0 := Fintype.card_ne_zero
  have hodd' : ∀ p, p ∣ n → Odd p := by
    intro p hp
    rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
    exact fun h2 => hodd (h2.trans hp)
  have hqn : q ∣ n := by
    dsimp [n]
    rw [← hmin]
    exact Nat.minFac_dvd _
  have hn1 : 1 < n :=
    lt_of_lt_of_le hq.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hqn)
  have hrn : r ∣ n := by
    dsimp [n]
    rw [← hmax]
    exact Nat.maxPrimeFac_dvd
  have hS : ∀ p ∈ n.primeFactors, Odd p ∧ q ≤ p ∧ p ≤ r := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    refine ⟨hodd' p hpn, ?_, ?_⟩
    · have h : n.minFac ≤ p := Nat.minFac_le_of_dvd hpp.two_le hpn
      dsimp [n] at h
      rwa [hmin] at h
    · have h := Nat.le_maxPrimeFac hn0 hpp hpn
      dsimp [n] at h
      rwa [hmax] at h
  let Pr : ℚ := ∏ p ∈ n.primeFactors, ((p : ℚ) + 1) / (p : ℚ)
  have hPr : Pr ≤ (r : ℚ) / q :=
    prod_succ_div_le_div hq.one_lt (hodd' q hqn) (hodd' r hrn) hqr hS
  have hqQ : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hrQ : (0 : ℚ) < r := by exact_mod_cast (hq.pos.trans hqr)
  have hcpos : 0 < c := lt_trans (by positivity) hz
  have hPrc : Pr < c * ((q : ℚ) * r) := by
    refine lt_of_le_of_lt hPr ?_
    have hqr0 : (0 : ℚ) < (q : ℚ) * r := mul_pos hqQ hrQ
    calc (r : ℚ) / q = 1 / (q : ℚ) ^ 2 * ((q : ℚ) * r) := by
          field_simp
      _ < c * ((q : ℚ) * r) := mul_lt_mul_of_pos_right hz hqr0
  -- an element of maximal order
  obtain ⟨x, -, hxmax⟩ := Finset.exists_max_image (Finset.univ : Finset G)
    (fun g => orderOf g) Finset.univ_nonempty
  refine ⟨x, ?_⟩
  have hpsi : psi G ≤ n * orderOf x := by
    dsimp [psi]
    have h := Finset.sum_le_card_nsmul (Finset.univ : Finset G) (fun g => orderOf g)
      (orderOf x) (fun g hg => hxmax g hg)
    simpa [n] using h
  have hcard : orderOf x * (Subgroup.zpowers x).index = n := by
    have hnat := Subgroup.card_mul_index (Subgroup.zpowers x)
    rw [Nat.card_zpowers, Nat.card_eq_fintype_card] at hnat
    exact hnat
  have hpsiC : (0 : ℚ) < psiC n := by exact_mod_cast psiC_pos hn0
  have hbig : c * psiC n ≤ psi G := by
    have h := hge
    dsimp [psiRatio, n] at h
    exact (le_div_iff₀ hpsiC).mp h
  have hbound : c * psiC n ≤ (n : ℚ) * orderOf x :=
    hbig.trans (by exact_mod_cast hpsi)
  set i : ℕ := (Subgroup.zpowers x).index with hi
  have hipos : (0 : ℚ) < i := by
    have h : i ≠ 0 := Subgroup.index_ne_zero_of_finite
    exact_mod_cast Nat.pos_of_ne_zero h
  have hnio : (i : ℚ) * ((n : ℚ) * orderOf x) = (n : ℚ) ^ 2 := by
    have h : (orderOf x : ℚ) * i = n := by exact_mod_cast hcard
    rw [← h]
    ring
  have hchain : ((i : ℚ) * c) * psiC n ≤ Pr * psiC n := by
    calc ((i : ℚ) * c) * psiC n = (i : ℚ) * (c * psiC n) := by ring
      _ ≤ (i : ℚ) * ((n : ℚ) * orderOf x) := mul_le_mul_of_nonneg_left hbound hipos.le
      _ = (n : ℚ) ^ 2 := hnio
      _ ≤ Pr * psiC n := sq_le_prod_succ_div_mul_psiC hn0
  have hic : (i : ℚ) * c ≤ Pr := le_of_mul_le_mul_right hchain hpsiC
  have hfinal : (i : ℚ) * c < ((q : ℚ) * r) * c := by
    rw [mul_comm ((q : ℚ) * r)]
    exact hic.trans_lt hPrc
  exact_mod_cast lt_of_mul_lt_mul_right hfinal hcpos.le

end PsiQ2
