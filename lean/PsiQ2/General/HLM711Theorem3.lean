import PsiQ2.General.EqualityTools
import PsiQ2.General.HLM711Arithmetic
import PsiQ2.General.HLM711Structural
import PsiQ2.General.CyclicMaximality
import PsiQ2.General.Statements

/-!
# Theorem 3 of Herzog-Longobardi-Maj (gt-brief-07, WS4)

The strict `1/(q-1)` bound: a non-cyclic finite group `H` satisfies
`psiRatio H < 1/(minFac - 1)` where the minimum is over prime divisors of
`|H|`. Proved in contrapositive form by strong induction on the
cardinality, following the paper's induction on the number of distinct
prime divisors (the quotient descent strictly decreases the cardinality,
so cardinality induction subsumes it).

The piece correspondence of the extraction (docs/gt_711_extraction.md,
section 3.1):

* the opening averaging `hlm711_thm3_opening` — strict `psiC n > n phi(n)`
  chained through Lemma 2.1 and averaged;
* the prime-power base case
  `isCyclic_of_prime_power_card_of_exists_orderOf_gt_div`;
* the descent cancellation `psiC_le_psi_mul_complement_descent`;
* the endgame ratio pieces: the cyclic-subgroup ratio bound
  `psiC_ratio_lt_inv_minFac_pred` and the `|P|/psi(P)` chain
  `cardP_div_psiP_lt_inv_pred`;
* the endgame assembly `hlm711_psiRatio_lt_of_proper_centralizer` and the
  centralizer dichotomy `isCyclic_of_centralizerIn_eq_top`;
* the main induction `hlm711_thm3_aux`.
-/

open PsiQ2

namespace PsiQ2

universe u

attribute [local instance] Fintype.ofFinite
attribute [local instance] Classical.propDecidable

variable {G : Type*} [Group G] [Fintype G]

/-- Pure averaging: if every element order is at most `B` then
`ψ(G) ≤ |G|·B` in the naturals. -/
lemma psi_le_card_mul_of_forall_orderOf_le (B : ℕ)
    (h : ∀ x : G, orderOf x ≤ B) :
    psi G ≤ Fintype.card G * B := by
  have hsum : psi G ≤ ∑ _x : G, B := by
    apply Finset.sum_le_sum
    intro x _
    exact h x
  rw [Finset.sum_const, Finset.card_univ] at hsum
  calc psi G ≤ Fintype.card G • B := hsum
    _ = Fintype.card G * B := by rw [smul_eq_mul]

/-- The contrapositive averaging step, in rationals. -/
lemma exists_orderOf_gt_div_of_psi_gt {n p : ℕ} (_hp : 0 < p)
    (hn : Fintype.card G = n)
    (hgt : ((n : ℚ) ^ 2) / p < psi G) :
    ∃ x : G, (n : ℚ) / p < orderOf x := by
  by_contra hnot
  have hallq : ∀ x : G, (orderOf x : ℚ) ≤ (n : ℚ) / p :=
    fun x => le_of_not_gt (fun h => hnot ⟨x, h⟩)
  have hpsiGsum : (psi G : ℚ) = ∑ x : G, (orderOf x : ℚ) := by
    unfold psi
    rw [Nat.cast_sum]
  have hsumq : (psi G : ℚ) ≤ ∑ _x : G, ((n : ℚ) / p) := by
    rw [hpsiGsum]
    apply Finset.sum_le_sum
    intro x _
    exact hallq x
  have hsumval : ∑ _x : G, ((n : ℚ) / p) = (n : ℚ) ^ 2 / p := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : ((Fintype.card G : ℕ) : ℚ) = n := by exact_mod_cast hn
    rw [hc]
    ring
  rw [hsumval] at hsumq
  linarith

/-- `psiC` is monotone under divisibility. -/
lemma psiC_le_of_dvd {d m : ℕ} (hdm : d ∣ m) (hm : m ≠ 0) :
    psiC d ≤ psiC m := by
  rw [psiC_apply, psiC_apply]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx
    rw [Nat.mem_divisors] at hx ⊢
    exact ⟨hx.1.trans hdm, hm⟩
  · intro x _ _
    exact Nat.zero_le _

/-- The evaluation of the single-exponent-drop ratio. -/
lemma psiC_prime_pow_ratio_eval {r : ℕ} (hr : r.Prime) (s : ℕ) :
    (psiC (r ^ s) : ℚ) / (psiC (r ^ (s + 1)) : ℚ)
      = (r ^ (2 * s + 1) + 1 : ℚ) / (r ^ (2 * s + 3) + 1 : ℚ) := by
  have hs : ((r : ℚ) + 1) * (psiC (r ^ s) : ℚ) = r ^ (2 * s + 1) + 1 := by
    have h := psiC_prime_pow hr s
    exact_mod_cast h
  have hs1 : ((r : ℚ) + 1) * (psiC (r ^ (s + 1)) : ℚ) = r ^ (2 * (s + 1) + 1) + 1 := by
    have h := psiC_prime_pow hr (s + 1)
    exact_mod_cast h
  have h1 : (2 * (s + 1) + 1 : ℕ) = 2 * s + 3 := by ring
  rw [h1] at hs1
  have hr1 : ((r : ℚ) + 1) ≠ 0 := by positivity
  have hB : (psiC (r ^ (s + 1)) : ℚ) ≠ 0 := by
    have hp : (0 : ℚ) < (psiC (r ^ (s + 1)) : ℚ) := by
      exact_mod_cast psiC_pos (pow_ne_zero _ hr.pos.ne')
    exact ne_of_gt hp
  have hexp : (r ^ (2 * s + 3) + 1 : ℚ) ≠ 0 := by positivity
  rw [div_eq_div_iff hB hexp]
  have hA : (psiC (r ^ s) : ℚ) = (r ^ (2 * s + 1) + 1) / (r + 1) := by
    rw [mul_comm] at hs
    exact eq_div_of_mul_eq hr1 hs
  have hBv : (psiC (r ^ (s + 1)) : ℚ) = (r ^ (2 * s + 3) + 1) / (r + 1) := by
    rw [mul_comm] at hs1
    exact eq_div_of_mul_eq hr1 hs1
  rw [hA, hBv, div_mul_eq_mul_div, mul_div_assoc]

/-- The coprime-split ratio cancellation: for `m = r^s * M` with `r` prime,
`1 ≤ s`, and `r` coprime to `M`, the single-step ratio factors through the
`r`-part: `ψ(C_{m/r})/ψ(C_m) = ψ(C_{r^{s-1}})/ψ(C_{r^s})`. -/
lemma psiC_div_prime_ratio_eq {m r s M : ℕ} (hr : r.Prime) (hs : 1 ≤ s)
    (hm : m = r ^ s * M) (hcop : (r : ℕ).Coprime M) (hmpos : m ≠ 0) :
    (psiC (m / r) : ℚ) / psiC m = (psiC (r ^ (s - 1)) : ℚ) / psiC (r ^ s) := by
  have hrpos : 0 < r := hr.pos
  -- exponent arithmetic: `s = (s-1)+1`
  have hsexp : s = (s - 1) + 1 := by omega
  -- `m/r = r^{s-1} * M`
  have hmr : m / r = r ^ (s - 1) * M := by
    have hrw : r ^ s * M = r * (r ^ (s - 1) * M) := by
      conv_lhs => rw [hsexp, pow_succ]
      ring
    calc m / r = (r * (r ^ (s - 1) * M)) / r := by rw [hm, hrw]
      _ = r ^ (s - 1) * M := Nat.mul_div_cancel_left _ hrpos
  -- coprimality of the reduced power with `M`
  have hcop1 : (r ^ (s - 1)).Coprime M := by
    apply Nat.Coprime.pow_left (s - 1) hcop
  have hcops : (r ^ s).Coprime M := Nat.Coprime.pow_left s hcop
  -- psiC splits on both sides
  have hspl : psiC m = psiC (r ^ s) * psiC M := by
    conv_lhs => rw [hm]
    exact psiC_mul_coprime hcops
  have hsplr : psiC (m / r) = psiC (r ^ (s - 1)) * psiC M := by
    conv_lhs => rw [hmr]
    exact psiC_mul_coprime hcop1
  -- positivity for the cancellation
  have hXM : (0 : ℚ) < psiC M := by
    have hMne : M ≠ 0 := by
      intro hM0
      apply hmpos
      rw [hm, hM0, mul_zero]
    exact_mod_cast psiC_pos hMne
  have hps : (0 : ℚ) < psiC (r ^ s) := by
    exact_mod_cast psiC_pos (pow_ne_zero _ hrpos.ne')
  -- cancel
  rw [hsplr, hspl]
  push_cast
  have hXMne : (psiC M : ℚ) ≠ 0 := ne_of_gt hXM
  rw [mul_div_mul_right _ _ hXMne]

/-- The full cyclic-subgroup ratio bound: for `d ∣ m`, `1 ≤ d < m`, with
`q = minFac m`, the ratio `ψ(C_d)/ψ(C_m)` is strictly below
`1/(q(q-1))` in the rationals. -/
lemma psiC_ratio_lt_inv_minFac_pred {d m : ℕ} (hd : 1 ≤ d) (hdm : d ∣ m)
    (hlt : d < m) :
    (psiC d : ℚ) / psiC m < 1 / ((m.minFac : ℚ) * ((m.minFac : ℚ) - 1)) := by
  have hmpos : 0 < m := by omega
  have hmne : m ≠ 0 := by omega
  have hm2 : 2 ≤ m := by omega
  have hqprime : m.minFac.Prime := Nat.minFac_prime (by omega)
  -- step 1: `k := m/d > 1`, pick `r` prime dividing `k`
  have hdpos : 0 < d := by omega
  have hkpos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hmpos hdm) hdpos
  have hkm : m = d * (m / d) := (Nat.mul_div_cancel' hdm).symm
  have hk1 : 1 < m / d := by
    have h1ne : m / d ≠ 1 := by
      intro h1
      rw [h1, mul_one] at hkm
      omega
    omega
  set r := (m / d).minFac with hrdef
  have hrr : r.Prime := Nat.minFac_prime (by omega)
  have hrk : r ∣ m / d := Nat.minFac_dvd _
  -- `r ∣ m` and `d ∣ m/r`
  have hkdm : (m / d) ∣ m := ⟨d, by rw [mul_comm]; exact hkm⟩
  have hrm : r ∣ m := dvd_trans hrk hkdm
  have hdvdmr : d ∣ m / r := by
    obtain ⟨c, hc⟩ := hrk
    use c
    have hm2eq : m = r * (d * c) := by
      calc m = d * (m / d) := hkm
        _ = d * (r * c) := by rw [hc]
        _ = r * (d * c) := by ring
    have hrdiv : m / r = d * c := by
      conv_lhs => rw [hm2eq]
      exact Nat.mul_div_cancel_left _ hrr.pos
    rw [hrdiv]
  -- step 2: ratio reduction `psiC d / psiC m ≤ psiC(m/r)/psiC m`
  have hpm : (0 : ℚ) < psiC m := by exact_mod_cast psiC_pos hmne
  have hred : (psiC d : ℚ) / psiC m ≤ (psiC (m / r) : ℚ) / psiC m := by
    apply div_le_div_of_nonneg_right _ hpm.le
    have hmrne : m / r ≠ 0 := by
      have : 0 < m / r := Nat.div_pos (Nat.le_of_dvd hmpos hrm) hrr.pos
      omega
    have hle : psiC d ≤ psiC (m / r) := psiC_le_of_dvd hdvdmr hmrne
    exact_mod_cast hle
  -- step 3: the exact-power split at `r`
  set s := m.factorization r with hsdef
  set M := ordCompl[r] m with hMdef
  have hs1 : 1 ≤ s := by
    have := Nat.Prime.factorization_pos_of_dvd hrr hmne hrm
    omega
  have hmsplit : m = r ^ s * M := (Nat.ordProj_mul_ordCompl_eq_self m r).symm
  have hcoprM : (r : ℕ).Coprime M := Nat.coprime_ordCompl hrr hmne
  -- step 4: the evaluation chain
  have heval : (psiC (m / r) : ℚ) / psiC m
      = (psiC (r ^ (s - 1)) : ℚ) / psiC (r ^ s) :=
    psiC_div_prime_ratio_eq hrr hs1 hmsplit hcoprM hmne
  have heval2 : (psiC (r ^ (s - 1)) : ℚ) / psiC (r ^ s)
      = (r ^ (2 * (s - 1) + 1) + 1 : ℚ) / (r ^ (2 * (s - 1) + 3) + 1) := by
    have hsub : s = (s - 1) + 1 := by omega
    rw [show r ^ s = r ^ ((s - 1) + 1) from by rw [← hsub]]
    exact psiC_prime_pow_ratio_eval hrr (s - 1)
  -- step 5: the certificate `< 1/(r(r-1))`
  have hcert : (r ^ (2 * (s - 1) + 1) + 1 : ℚ) / (r ^ (2 * (s - 1) + 3) + 1)
      < 1 / ((r : ℚ) * ((r : ℚ) - 1)) :=
    pow_ratio_lt_inv_mul_pred hrr.two_le (s - 1)
  -- step 6: `r ≥ minFac m` and antitonicity
  have hqr : m.minFac ≤ r := by
    exact Nat.minFac_le_of_dvd hrr.two_le hrm
  have hanti : 1 / ((r : ℚ) * ((r : ℚ) - 1))
      ≤ 1 / ((m.minFac : ℚ) * ((m.minFac : ℚ) - 1)) :=
    inv_mul_pred_antitone (by exact_mod_cast hqprime.two_le) (by exact_mod_cast hqr)
  -- assemble
  calc (psiC d : ℚ) / psiC m ≤ (psiC (m / r) : ℚ) / psiC m := hred
    _ = (psiC (r ^ (s - 1)) : ℚ) / psiC (r ^ s) := heval
    _ = (r ^ (2 * (s - 1) + 1) + 1 : ℚ) / (r ^ (2 * (s - 1) + 3) + 1) := heval2
    _ < 1 / ((r : ℚ) * ((r : ℚ) - 1)) := hcert
    _ ≤ 1 / ((m.minFac : ℚ) * ((m.minFac : ℚ) - 1)) := hanti

/-- The extraction's chain in opaque form. -/
lemma powRatio_chain_lt_inv_pred {p M : ℚ} (hp : 2 ≤ p) (hM : p ≤ M) :
    M * (p + 1) / (p * M ^ 2 + 1) < 1 / (p - 1) := by
  have hppos : 0 < p := by linarith
  have hMpos : 0 < M := by linarith
  have hnumpos : 0 < M * (p + 1) := by positivity
  have hden2 : 0 < p * M ^ 2 := by positivity
  have step1 : M * (p + 1) / (p * M ^ 2 + 1) < M * (p + 1) / (p * M ^ 2) :=
    div_lt_div_of_pos_left hnumpos hden2 (lt_add_of_pos_right _ (by norm_num))
  have step2 : M * (p + 1) / (p * M ^ 2) = (p + 1) / (p * M) := by
    have hm : p * M ^ 2 = M * (p * M) := by ring
    rw [hm]
    exact mul_div_mul_left _ _ hMpos.ne'
  have hpM : p * p ≤ p * M := mul_le_mul_of_nonneg_left hM hppos.le
  have step3 : (p + 1) / (p * M) ≤ (p + 1) / (p * p) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity) hpM
  have hsqpm1 : 0 < p * p - 1 := by
    have h4 : 2 * 2 ≤ p * p := mul_le_mul hp hp (by linarith) (by linarith)
    linarith
  have step4 : (p + 1) / (p * p) < (p + 1) / (p * p - 1) := by
    apply div_lt_div_of_pos_left (by positivity) hsqpm1
    linarith
  have step5 : (p + 1) / (p * p - 1) = 1 / (p - 1) := by
    have hfact : p * p - 1 = (p - 1) * (p + 1) := by ring
    rw [hfact]
    rw [mul_comm (p - 1) (p + 1)]
    field_simp
  calc M * (p + 1) / (p * M ^ 2 + 1)
      < M * (p + 1) / (p * M ^ 2) := step1
    _ = (p + 1) / (p * M) := step2
    _ ≤ (p + 1) / (p * p) := step3
    _ < (p + 1) / (p * p - 1) := step4
    _ = 1 / (p - 1) := step5

/-- The endpoint transport: for primes `q < p`, `1/(p−1) ≤ 1/q` in ℚ. -/
lemma inv_pred_le_inv_of_lt {q p : ℕ} (hq : q.Prime) (hqp : q < p) :
    1 / ((p : ℚ) - 1) ≤ 1 / (q : ℚ) := by
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hq.pos
  have hle : (q : ℚ) ≤ (p : ℚ) - 1 := by
    have h1 : ((q : ℚ) + 1) ≤ p := by exact_mod_cast (Nat.succ_le_of_lt hqp)
    linarith
  have hpm1pos : (0 : ℚ) < (p : ℚ) - 1 := by linarith [hqpos]
  exact one_div_le_one_div_of_le hqpos hle

/-- The `|P|/ψ(P)` conversion and chain: for `P` cyclic of order `p^a`,
`a ≥ 1`, the ratio `|P|/ψ(P)` in ℚ equals `|P|(p+1)/(p|P|²+1)` and is
strictly below `1/(p−1)`. -/
lemma cardP_div_psiP_lt_inv_pred {P : Type*} [Group P] [Fintype P] [IsCyclic P]
    {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hcardP : Fintype.card P = p ^ a) :
    (Fintype.card P : ℚ) / psi P < 1 / ((p : ℚ) - 1) := by
  have hppos : (0 : ℚ) < p := by exact_mod_cast hp.pos
  have hp2 : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
  -- `ψ(P) = psiC(p^a)` and the prime-power formula
  have hpsiP : psi P = psiC (p ^ a) := by
    have h := psi_of_cyclic P
    rw [hcardP] at h
    exact h
  have hform : (p + 1 : ℚ) * psiC (p ^ a) = p ^ (2 * a + 1) + 1 := by
    have h := psiC_prime_pow hp a
    exact_mod_cast h
  have hexp : (p : ℚ) ^ (2 * a + 1) = p * (p ^ a) ^ 2 := by
    have h1 : (2 * a + 1 : ℕ) = 1 + 2 * a := by ring
    rw [h1, pow_add, pow_one, pow_mul]
    ring
  have hform2 : (p + 1 : ℚ) * psi P = p * (Fintype.card P : ℚ) ^ 2 + 1 := by
    rw [hpsiP, hform, hexp]
    have hcast : (p : ℚ) ^ a = (Fintype.card P : ℚ) := by
      have h1 : ((p ^ a : ℕ) : ℚ) = (Fintype.card P : ℚ) := by exact_mod_cast hcardP.symm
      rw [Nat.cast_pow] at h1
      exact h1
    rw [hcast]
  -- the division conversion: `|P|/ψ(P) = |P|(p+1)/(p|P|²+1)`
  have hMpos : (0 : ℚ) < Fintype.card P := by exact_mod_cast Fintype.card_pos
  have hpsiPpos : (0 : ℚ) < psi P := by
    rw [hpsiP]
    exact_mod_cast psiC_pos (pow_ne_zero _ hp.pos.ne')
  have hconv : (Fintype.card P : ℚ) / psi P
      = (Fintype.card P : ℚ) * (p + 1) / (p * (Fintype.card P : ℚ) ^ 2 + 1) := by
    rw [div_eq_div_iff (ne_of_gt hpsiPpos) (by positivity)]
    have hscaled : (Fintype.card P : ℚ) * ((p + 1) * psi P)
        = (Fintype.card P : ℚ) * (p * (Fintype.card P : ℚ) ^ 2 + 1) := by
      rw [hform2]
    nlinarith [hscaled]
  rw [hconv]
  -- the opaque chain with `M = |P| ≥ p`
  have hMp : (p : ℚ) ≤ Fintype.card P := by
    rw [hcardP]
    have : (p : ℚ) ^ 1 ≤ p ^ a := by
      apply pow_le_pow_right₀ (by linarith) (by omega)
    simpa using this
  exact powRatio_chain_lt_inv_pred hp2 hMp

/-- The index of a Sylow `p`-subgroup of exact order `p^a` is coprime to
`p^a` — the Schur–Zassenhaus input. -/
lemma coprime_card_pow_index_of_sylow {G : Type*} [Group G] [Fintype G]
    {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    {P : Subgroup G} [P.Normal] (hcardP : Nat.card P = p ^ a)
    (hexact : a = (Nat.card G).factorization p) :
    (Nat.card P).Coprime P.index := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  -- `P.index = ordCompl[p] n`
  have hcardmul : Nat.card P * P.index = Nat.card G := Subgroup.card_mul_index P
  have hordcompl : P.index = ordCompl[p] (Nat.card G) := by
    have h1 : p ^ a * P.index = Nat.card G := by
      rw [← hcardP]
      exact hcardmul
    have h2 : ordProj[p] (Nat.card G) * ordCompl[p] (Nat.card G) = Nat.card G :=
      Nat.ordProj_mul_ordCompl_eq_self _ _
    rw [hexact] at h1
    exact Nat.mul_left_cancel (pow_pos hp.pos _) (by
      calc p ^ (Nat.card G).factorization p * P.index = Nat.card G := h1
        _ = p ^ (Nat.card G).factorization p * ordCompl[p] (Nat.card G) := h2.symm)
  rw [hcardP, hordcompl]
  exact (Nat.coprime_ordCompl hp (by
    have : 0 < Nat.card G := Nat.card_pos
    omega)).pow_left a

/-- If `q` and `p` are distinct primes, `q ∣ n`, and `n = p^a * m`, then
`q ∣ m`. -/
lemma dvd_of_dvd_mul_prime_pow_ne {n q p a m : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hqdvd : q ∣ n) (hne : q ≠ p) (hn : n = p ^ a * m) :
    q ∣ m := by
  rw [hn] at hqdvd
  rcases (hq.dvd_mul).mp hqdvd with h1 | h2
  · exfalso
    have hpq : q ∣ p := hq.dvd_of_dvd_pow h1
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp hpq)
  · exact h2

/-- The exponent conversion for the base case: `(p^a : ℚ)/p = p^(a-1)` for
`1 ≤ a`. -/
lemma pow_div_eq_pow_pred {p : ℕ} (hp : 0 < p) {a : ℕ} (ha : 1 ≤ a) :
    ((p : ℚ) ^ a) / p = (p : ℚ) ^ (a - 1) := by
  have hpp : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hexp : a = (a - 1) + 1 := by omega
  conv_lhs => rw [hexp, pow_succ]
  field_simp

/-- **Base case.** In a group of prime-power order `p^r`, an element of
order strictly above `n/p = p^{r-1}` has order exactly `n` — so the group
is cyclic. -/
theorem isCyclic_of_prime_power_card_of_exists_orderOf_gt_div
    {p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hcard : Fintype.card G = p ^ r)
    (hx : ∃ x : G, (p : ℚ) ^ (r - 1) < orderOf x) :
    IsCyclic G := by
  classical
  obtain ⟨x, hxo⟩ := hx
  have hordvd : orderOf x ∣ p ^ r := by
    rw [← hcard]
    exact orderOf_dvd_card
  obtain ⟨j, hjle, hij⟩ := (Nat.dvd_prime_pow hp).mp hordvd
  -- `orderOf x = p^j` with `j ≤ r`; strictness forces `j = r`
  have hcast : (orderOf x : ℚ) = (p : ℚ) ^ j := by exact_mod_cast hij
  rw [hcast] at hxo
  have hjp : (p : ℚ) ^ (r - 1) < p ^ j := hxo
  have hp2 : 2 ≤ p := hp.two_le
  have hjr : j = r := by
    rcases lt_or_ge j r with hlt | hge
    · -- `j ≤ r - 1` contradicts the strict power comparison
      have hjle2 : j ≤ r - 1 := by omega
      have h1p : (1 : ℚ) ≤ p := by exact_mod_cast hp.one_lt.le
      have hpowle : (p : ℚ) ^ j ≤ p ^ (r - 1) := pow_le_pow_right₀ h1p hjle2
      linarith
    · omega
  have hgencard : orderOf x = Nat.card G := by
    rw [hjr] at hij
    rw [hij, Nat.card_eq_fintype_card, hcard]
  exact isCyclic_of_orderOf_eq_card x hgencard

/-- The smallest prime divisor is inherited by the coprime complement:
if `m ∣ n`, `1 < m`, and `q = minFac n` divides `m`, then `minFac m = q`. -/
lemma minFac_eq_of_dvd_of_dvd {m n : ℕ} (hn : 1 < n) (hm : 1 < m) (hdm : m ∣ n)
    (hqdvd : n.minFac ∣ m) : m.minFac = n.minFac := by
  have hqprime : n.minFac.Prime := Nat.minFac_prime (by omega)
  apply le_antisymm
  · exact Nat.minFac_le_of_dvd hqprime.two_le hqdvd
  · have hmfprime : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hmfdvdn : m.minFac ∣ n := dvd_trans (Nat.minFac_dvd m) hdm
    exact Nat.minFac_le_of_dvd hmfprime.two_le hmfdvdn

/-- The multiplied form of the ratio hypothesis, transferably: for positive
`q`, `1/(q-1) ≤ psiRatio H` is equivalent to `ψ(C_|H|) ≤ ψ(H)·(q-1)`. -/
lemma psiC_le_psi_mul_of_ratio_le (H : Type*) [Group H] [Fintype H] {c : ℚ}
    (hc : 0 < c) (h : 1 / c ≤ psiRatio H) :
    (psiC (Fintype.card H) : ℚ) ≤ psi H * c := by
  have hn : Fintype.card H ≠ 0 := Fintype.card_ne_zero
  have hpsiCpos : (0 : ℚ) < psiC (Fintype.card H) := by
    exact_mod_cast psiC_pos hn
  have hratio : psiRatio H = (psi H : ℚ) / psiC (Fintype.card H) := rfl
  rw [hratio] at h
  have hm := (div_le_div_iff₀ hc hpsiCpos).mp h
  simp at hm
  exact hm

/-- The descent cancellation: for `P` a cyclic normal Sylow `p`-subgroup of
order `p^a` with coprime complement `F`, the multiplied-form ratio hypothesis
at level `c` descends from `G` to `F`. -/
theorem psiC_le_psi_mul_complement_descent {P F : Subgroup G} [P.Normal] [IsCyclic P]
    {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hcardP : Nat.card P = p ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    {c : ℚ} (hc : 0 < c)
    (h : (psiC (Fintype.card G) : ℚ) ≤ psi G * c) :
    (psiC (Fintype.card F) : ℚ) ≤ psi F * c := by
  classical
  -- cardinality data
  have hcardmul : Nat.card P * Nat.card F = Nat.card G := hcomp.card_mul_card
  have hfincardF : Fintype.card F = Nat.card F := by
    rw [Nat.card_eq_fintype_card]
  have hfincardG : Fintype.card G = Nat.card G := by
    rw [Nat.card_eq_fintype_card]
  -- `psiC` splits coprimely at the `P`-part
  have hcoppow : (p ^ a).Coprime (Nat.card F) := by
    rw [← hcardP]
    exact hcop
  have hpsiCsplit : psiC (Fintype.card G) = psiC (p ^ a) * psiC (Fintype.card F) := by
    rw [hfincardG, ← hcardmul, hfincardF, hcardP]
    exact psiC_mul_coprime hcoppow
  -- `ψ(P) = psiC(p^a)` since `P` cyclic of order `p^a`
  have hpsiP : psi P = psiC (p ^ a) := by
    have h := psi_of_cyclic P
    rw [← hcardP]
    convert h using 2
    rw [Nat.card_eq_fintype_card]
  -- the master inequality, in ℚ
  have hp10 := (psi_le_mul_complement_and_eq_iff_centralizer hp ha hcardP hcomp hcop).1
  -- positivity of `psiC(p^a)`
  have hpsipos : (0 : ℚ) < psiC (p ^ a) := by
    exact_mod_cast psiC_pos (pow_ne_zero _ hp.pos.ne')
  -- cast everything to ℚ and cancel
  have h1 : (psi G : ℚ) ≤ psi P * psi F := by exact_mod_cast hp10
  have h2 : (psiC (Fintype.card G) : ℚ)
      = psiC (p ^ a) * psiC (Fintype.card F) := by exact_mod_cast hpsiCsplit
  have h3 : (psi P : ℚ) = psiC (p ^ a) := by exact_mod_cast hpsiP
  have h4 : psiC (p ^ a) * (psi F : ℚ) * c ≥ psiC (p ^ a) * psiC (Fintype.card F) := by
    calc psiC (p ^ a) * (psi F : ℚ) * c
        = ((psi P : ℚ) * psi F) * c := by rw [h3]
      _ ≥ (psi G : ℚ) * c := by
          apply mul_le_mul_of_nonneg_right h1 hc.le
      _ ≥ (psiC (Fintype.card G) : ℚ) := h
      _ = psiC (p ^ a) * psiC (Fintype.card F) := h2
  -- cancel positive `psiC(p^a)`
  have h5 : (psi F : ℚ) * c ≥ psiC (Fintype.card F) := by
    have heq : psiC (p ^ a) * (psi F : ℚ) * c = psiC (p ^ a) * ((psi F : ℚ) * c) := by ring
    rw [heq] at h4
    exact le_of_mul_le_mul_left h4 hpsipos
  exact h5

/-- A proper subgroup of a finite group has strictly smaller cardinality. -/
lemma card_lt_of_ne_top {H : Type*} [Group H] [Fintype H] {Z : Subgroup H}
    (hproper : Z ≠ ⊤) :
    Fintype.card Z < Fintype.card H := by
  have hidx1 : Z.index ≠ 1 := by
    intro h1
    exact hproper (Subgroup.index_eq_one.mp h1)
  have hidx2 : 2 ≤ Z.index := by
    have hpos : 0 < Z.index := Subgroup.index_pos
    omega
  have hmul : Nat.card Z * Z.index = Nat.card H := Subgroup.card_mul_index Z
  have hzpos : 0 < Nat.card Z := Nat.card_pos
  have hcardZf : Fintype.card Z = Nat.card Z := by rw [Nat.card_eq_fintype_card]
  have hcardHf : Fintype.card H = Nat.card H := by rw [Nat.card_eq_fintype_card]
  rw [hcardZf, hcardHf]
  have hle2 : Nat.card Z * 2 ≤ Nat.card Z * Z.index :=
    Nat.mul_le_mul_left (Nat.card Z) hidx2
  nlinarith [hle2, hmul, hzpos]

/-- The centralizing case of the endgame: if the complement centralizes
`P`, then `G ≅ P × F` is a coprime cyclic direct product, hence cyclic. -/
theorem isCyclic_of_centralizerIn_eq_top {P F : Subgroup G} [P.Normal]
    [IsCyclic P] [IsCyclic F]
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (htop : centralizerIn P F = ⊤) :
    IsCyclic G := by
  classical
  have hcentral : ∀ f : F, f ∈ centralizerIn P F := by
    intro f
    rw [htop]
    exact Subgroup.mem_top f
  let e := mulEquivProdOfCentralisingComplement (G := G) hcomp hcentral
  have hcycprod : IsCyclic (P × F) := by
    rw [Group.isCyclic_prod_iff]
    exact ⟨inferInstance, inferInstance, hcop⟩
  exact (MulEquiv.isCyclic e).mp hcycprod

/-- The reverse conversion: the multiplied form implies the ratio form. -/
lemma ratio_le_of_psiC_le_psi_mul (H : Type*) [Group H] [Fintype H] {c : ℚ}
    (hc : 0 < c) (h : (psiC (Fintype.card H) : ℚ) ≤ psi H * c) :
    1 / c ≤ psiRatio H := by
  have hn : Fintype.card H ≠ 0 := Fintype.card_ne_zero
  have hpsiCpos : (0 : ℚ) < psiC (Fintype.card H) := by
    exact_mod_cast psiC_pos hn
  have hratio : psiRatio H = (psi H : ℚ) / psiC (Fintype.card H) := rfl
  rw [hratio]
  rw [div_le_div_iff₀ hc hpsiCpos]
  simp [h]

/-- From `orderOf x > n/p` in the rationals to the index bound. -/
lemma index_lt_of_orderOf_gt_div {n p : ℕ} (hp : 0 < p) (x : G)
    (hn : Fintype.card G = n) (h : (n : ℚ) / p < orderOf x) :
    (Subgroup.zpowers x).index < p := by
  classical
  have hcardz : Nat.card (Subgroup.zpowers x) = orderOf x := Nat.card_zpowers x
  have hidxmul : Nat.card (Subgroup.zpowers x) * (Subgroup.zpowers x).index = Nat.card G :=
    Subgroup.card_mul_index (Subgroup.zpowers x)
  have hfn : Nat.card G = n := by rw [Nat.card_eq_fintype_card]; exact hn
  have hmul : (n : ℚ) < orderOf x * p := by
    have hppos : (0 : ℚ) < p := by exact_mod_cast hp
    have h2 := (div_lt_iff₀ hppos).mp h
    exact h2
  have hmultN : n < orderOf x * p := by exact_mod_cast hmul
  have hidxn : orderOf x * (Subgroup.zpowers x).index = n := by
    rw [hcardz, hfn] at hidxmul
    exact hidxmul
  have hidxpos : 0 < (Subgroup.zpowers x).index := Subgroup.index_pos
  by_contra hnot
  push Not at hnot
  have hge : orderOf x * p ≤ orderOf x * (Subgroup.zpowers x).index :=
    Nat.mul_le_mul_left _ hnot
  omega

/-- The full Sylow packaging: from the small-index element, produce a
normal cyclic Sylow `p`-subgroup contained in `⟨x⟩` with exact cardinality
data. -/
theorem exists_normal_cyclic_sylow_of_orderOf_gt {p : ℕ} (hp : p.Prime) (x : G)
    (hnnontriv : 1 < Fintype.card G)
    (hpdvd : p ∣ Fintype.card G)
    (hidx : (Subgroup.zpowers x).index < p) :
    ∃ P : Sylow p G, P.Normal ∧ (P : Subgroup G) ≤ Subgroup.zpowers x ∧
      IsCyclic (P : Subgroup G) ∧ 0 < (Nat.card G).factorization p ∧
      Nat.card (P : Subgroup G) = p ^ (Nat.card G).factorization p := by
  classical
  haveI : Fact p.Prime := ⟨hp⟩
  -- `¬ p ∣ index` since positive and `< p`
  have hnot : ¬ p ∣ (Subgroup.zpowers x).index := by
    have hpos : 0 < (Subgroup.zpowers x).index := Subgroup.index_pos
    intro hdiv
    have hle : p ≤ (Subgroup.zpowers x).index := Nat.le_of_dvd hpos hdiv
    omega
  obtain ⟨P, hPC, hPcyc⟩ := exists_cyclic_sylow_le_zpowers hp x hnot
  have hPnorm : P.Normal := sylow_normal_of_index_lt_prime hp x hidx P hPC
  -- the exact cardinality
  have hfactpos : 0 < (Nat.card G).factorization p := by
    have hpdvdN : p ∣ Nat.card G := by
      rw [Nat.card_eq_fintype_card]
      exact hpdvd
    exact Nat.Prime.factorization_pos_of_dvd hp (by
      have : 0 < Nat.card G := Nat.card_pos
      omega) hpdvdN
  have hcardP : Nat.card (P : Subgroup G) = p ^ (Nat.card G).factorization p :=
    P.card_eq_multiplicity
  exact ⟨P, hPnorm, hPC, hPcyc, hfactpos, hcardP⟩

/-- **The opening chain of Theorem 3.**  Under the hypothesis
`1/(q-1) ≤ psiRatio G` with `q` the smallest prime divisor of `n = |G|`,
some element has order strictly above `n/p` with `p` the largest prime
divisor. -/
theorem hlm711_thm3_opening (hn1 : 1 < Fintype.card G)
    (hhyp : 1 / ((Fintype.card G).minFac - 1 : ℚ) ≤ psiRatio G) :
    ∃ x : G, ((Fintype.card G : ℚ) / (Fintype.card G).maxPrimeFac) < orderOf x := by
  classical
  set n := Fintype.card G with hndef
  set q := n.minFac with hqdef
  set p := n.maxPrimeFac with hpdef
  have hqprime : q.Prime := Nat.minFac_prime (by omega)
  have hpprime : p.Prime := Nat.prime_maxPrimeFac_of_one_lt hn1
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hqprime.pos
  have hppos : (0 : ℚ) < p := by exact_mod_cast hpprime.pos
  have hqm1 : (0 : ℚ) < (q : ℚ) - 1 := by
    have : (2 : ℚ) ≤ q := by exact_mod_cast hqprime.two_le
    linarith
  have hnpos : (0 : ℚ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpsiCpos : (0 : ℚ) < psiC n := by
    exact_mod_cast psiC_pos (by omega : n ≠ 0)
  -- step 1: the multiplied form of the hypothesis
  have hratio : psiRatio G = (psi G : ℚ) / psiC n := rfl
  rw [hratio] at hhyp
  have hmul : (psiC n : ℚ) ≤ psi G * ((q : ℚ) - 1) := by
    have h := (div_le_div_iff₀ hqm1 hpsiCpos).mp hhyp
    simp at h
    exact h
  -- step 2: `psiC n > n·φ(n)` strictly, cast to ℚ
  have hstep2 : ((n : ℚ) * (n.totient : ℚ)) < psiC n := by
    have h := psiC_gt_card_mul_totient hn1
    exact_mod_cast h
  -- step 3: Lemma 2.1 — `((q-1)/p)·n ≤ φ(n)`
  have hstep3 := totient_ge_minFac_sub_one_div_maxPrimeFac_mul n hn1
  rw [← hqdef, ← hpdef] at hstep3
  -- step 4: composite — `psi G·(q-1) > (q-1)·n²/p`
  have hn2p : (0 : ℚ) ≤ (n : ℚ) ^ 2 / p := by positivity
  have hcomp : ((q : ℚ) - 1) * ((n : ℚ) ^ 2 / p) < psi G * ((q : ℚ) - 1) := by
    have htot : ((q : ℚ) - 1) * ((n : ℚ) ^ 2 / p) ≤ (n : ℚ) * n.totient := by
      have h1 : ((q : ℚ) - 1) / p * n ≤ n.totient := hstep3
      have h2 : ((q : ℚ) - 1) * ((n : ℚ) ^ 2 / p) = (((q : ℚ) - 1) / p * n) * n := by
        field_simp
      rw [h2]
      have hmuln := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℚ) ≤ n)
      linarith [hmuln]
    calc ((q : ℚ) - 1) * ((n : ℚ) ^ 2 / p)
        ≤ (n : ℚ) * n.totient := htot
      _ < psiC n := hstep2
      _ ≤ psi G * ((q : ℚ) - 1) := hmul
  -- step 5: cancel the positive factor
  have hstrict : (n : ℚ) ^ 2 / p < psi G := by
    have hcomp2 : ((n : ℚ) ^ 2 / p) * ((q : ℚ) - 1) < psi G * ((q : ℚ) - 1) := by
      rw [← mul_comm ((q : ℚ) - 1) ((n : ℚ) ^ 2 / p)]
      exact hcomp
    exact lt_of_mul_lt_mul_right hcomp2 hqm1.le
  -- step 6: averaging
  exact exists_orderOf_gt_div_of_psi_gt hpprime.pos rfl hstrict

/-- **The endgame assembly.** For `P` a cyclic normal Sylow `p`-subgroup
with coprime cyclic complement `F` whose centralizer is proper, the ratio
is strictly below `1/(q-1)` with `q` the smallest prime divisor of
`|F|`. -/
theorem hlm711_psiRatio_lt_of_proper_centralizer {P F : Subgroup G} [P.Normal]
    [IsCyclic P] [IsCyclic F]
    {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (hcardP : Nat.card P = p ^ a)
    (hcomp : Subgroup.IsComplement' P F)
    (hcop : (Nat.card P).Coprime (Nat.card F))
    (hproper : centralizerIn P F ≠ ⊤)
    (hF1 : 1 < Fintype.card F)
    (hqp : (Fintype.card F).minFac < p) :
    psiRatio G < 1 / (((Fintype.card F).minFac : ℚ) - 1) := by
  classical
  set Z := centralizerIn P F with hZdef
  set q := (Fintype.card F).minFac with hqdef
  have hqprime : q.Prime := Nat.minFac_prime (by omega)
  -- the strict Lemma 2.2(5), in ℕ
  have hstrict := psi_lt_prime_power_complement_strict hp ha hcardP hcomp hcop
  -- cardinality and coprimality data
  have hcardmul : Nat.card P * Nat.card F = Nat.card G := hcomp.card_mul_card
  have hcF : Fintype.card F = Nat.card F := by rw [Nat.card_eq_fintype_card]
  have hcP : Fintype.card P = Nat.card P := by rw [Nat.card_eq_fintype_card]
  have hcG : Fintype.card G = Nat.card G := by rw [Nat.card_eq_fintype_card]
  -- the psiC splitting of `|G|` and the cyclic conversions
  have hpsiCGsplit : psiC (Fintype.card G) = psiC (Nat.card P) * psiC (Nat.card F) := by
    rw [hcG, ← hcardmul]
    exact psiC_mul_coprime hcop
  have hpsiPcyc : psi P = psiC (Fintype.card P) := psi_of_cyclic P
  have hpsiFcyc : psi F = psiC (Fintype.card F) := psi_of_cyclic F
  -- `Z` is cyclic as a subgroup of cyclic `F` (mathlib instance)
  haveI hZcyc : IsCyclic Z := Subgroup.isCyclic Z
  have hpsiZcyc : psi Z = psiC (Fintype.card Z) := psi_of_cyclic Z
  -- positivity data in ℚ
  have hpsiPpos : (0 : ℚ) < psi P := by
    rw [hpsiPcyc]
    exact_mod_cast psiC_pos Fintype.card_ne_zero
  have hpsiFpos : (0 : ℚ) < psi F := by
    rw [hpsiFcyc]
    exact_mod_cast psiC_pos Fintype.card_ne_zero
  -- the denominator identity: `psiC |G| = psiP · psiF` in ℚ
  have hpsiCGQ : (psiC (Fintype.card G) : ℚ) = (psi P : ℚ) * psi F := by
    have h1 : (psiC (Fintype.card G) : ℚ) = psiC (Nat.card P) * psiC (Nat.card F) := by
      exact_mod_cast hpsiCGsplit
    rw [h1, ← hcP, ← hcF, ← hpsiPcyc, ← hpsiFcyc]
  -- the strict inequality in ℚ, divided through
  have hstrictQ : (psi G : ℚ) < psi P * psi Z + Fintype.card P * psi F := by
    exact_mod_cast hstrict
  -- the ratio decomposition
  have hratio : psiRatio G = (psi G : ℚ) / psiC (Fintype.card G) := rfl
  rw [hratio, hpsiCGQ]
  have hstep : (psi G : ℚ) / ((psi P : ℚ) * psi F)
      < (psi P * psi Z + Fintype.card P * psi F) / ((psi P : ℚ) * psi F) := by
    apply div_lt_div_of_pos_right hstrictQ
    exact mul_pos hpsiPpos hpsiFpos
  have hsplit : ((psi P : ℚ) * psi Z + Fintype.card P * psi F) / ((psi P : ℚ) * psi F)
      = (psi Z : ℚ) / psi F + (Fintype.card P : ℚ) / psi P := by
    field_simp
  rw [hsplit] at hstep
  -- the first summand: the cyclic-subgroup ratio bound
  have hdvdN : Nat.card Z ∣ Nat.card F := Subgroup.card_subgroup_dvd_card Z
  have hZcardlt : Fintype.card Z < Fintype.card F := card_lt_of_ne_top hproper
  have hZ1 : 1 ≤ Nat.card Z := Nat.card_pos
  have hltN : Nat.card Z < Nat.card F := by
    have h1 : Fintype.card Z = Nat.card Z := by rw [Nat.card_eq_fintype_card]
    rw [h1, hcF] at hZcardlt
    exact hZcardlt
  have hratioZ : (psi Z : ℚ) / psi F = (psiC (Nat.card Z) : ℚ) / psiC (Nat.card F) := by
    rw [hpsiZcyc, hpsiFcyc]
    have h1 : Fintype.card Z = Nat.card Z := by rw [Nat.card_eq_fintype_card]
    rw [h1, hcF]
  have hratio1 : (psi Z : ℚ) / psi F < 1 / ((q : ℚ) * ((q : ℚ) - 1)) := by
    rw [hratioZ]
    have hqeq : (Nat.card F).minFac = q := by
      rw [← hcF]
    rw [← hqeq]
    exact psiC_ratio_lt_inv_minFac_pred hZ1 hdvdN hltN
  -- the second summand: the `|P|/ψ(P)` chain
  have hratio2 : (Fintype.card P : ℚ) / psi P < 1 / (q : ℚ) := by
    have hcardPeq : Fintype.card P = p ^ a := by
      rw [hcP]
      exact hcardP
    have hlt := cardP_div_psiP_lt_inv_pred hp ha hcardPeq
    have hle := inv_pred_le_inv_of_lt hqprime hqp
    linarith [hlt, hle]
  -- the exact arithmetic closing
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hqprime.pos
  have hq1pos : (0 : ℚ) < (q : ℚ) - 1 := by
    have h2 : (2 : ℚ) ≤ q := by exact_mod_cast hqprime.two_le
    linarith
  have harith : 1 / ((q : ℚ) * ((q : ℚ) - 1)) + 1 / q = 1 / ((q : ℚ) - 1) := by
    field_simp
    ring
  exact lt_trans hstep (by
    calc (psi Z : ℚ) / psi F + (Fintype.card P : ℚ) / psi P
        < 1 / ((q : ℚ) * ((q : ℚ) - 1)) + 1 / q := add_lt_add hratio1 hratio2
      _ = 1 / ((q : ℚ) - 1) := harith)

/-- **Theorem 3, contrapositive form, by strong induction on the
cardinality.**  If `ψ(G)/ψ(C_n) ≥ 1/(q-1)` with `q` the smallest prime
divisor of `n = |G|`, then `G` is cyclic. -/
theorem hlm711_thm3_aux :
    ∀ bound : ℕ, ∀ {H : Type u} [Group H] [Fintype H], Fintype.card H ≤ bound →
      1 / ((Fintype.card H).minFac - 1 : ℚ) ≤ psiRatio H → IsCyclic H := by
  intro bound
  induction bound using Nat.strong_induction_on with
  | _ bound ihstrong =>
    intro H hGrp hFin hcardle hhyp
    have ih : ∀ {K : Type u} [Group K] [Fintype K], Fintype.card K < Fintype.card H →
        1 / ((Fintype.card K).minFac - 1 : ℚ) ≤ psiRatio K → IsCyclic K := by
      intro K hKGrp hKFin hKlt hKhyp
      exact ihstrong (Fintype.card K) (by omega) (le_refl _) hKhyp
    classical
    by_cases hn1 : Fintype.card H = 1
    · obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp hn1
      haveI : Subsingleton H := ⟨fun a b => by rw [hu a, hu b]⟩
      exact isCyclic_of_subsingleton
    · have hn1' : 1 < Fintype.card H := by
        have hpos : 0 < Fintype.card H := Fintype.card_pos
        omega
      set q : ℕ := (Fintype.card H).minFac with ← hqdef
      set p : ℕ := (Fintype.card H).maxPrimeFac with ← hpdef
      have hqprime : q.Prime := Nat.minFac_prime (by omega)
      have hpprime : p.Prime := Nat.prime_maxPrimeFac_of_one_lt hn1'
      have hpdvd : p ∣ Fintype.card H := by
        have h : (Fintype.card H).maxPrimeFac ∣ Fintype.card H := Nat.maxPrimeFac_dvd
        rwa [hpdef] at h
      -- step 1: the opening element
      obtain ⟨x, hx⟩ := hlm711_thm3_opening hn1' hhyp
      -- step 2: the index bound and the Sylow packaging
      have hidx : (Subgroup.zpowers x).index < p :=
        index_lt_of_orderOf_gt_div hpprime.pos x rfl hx
      obtain ⟨P, hPnorm, hPCsub, hPcyc, hapos0, hcardP⟩ :=
        exists_normal_cyclic_sylow_of_orderOf_gt hpprime x hn1' hpdvd hidx
      haveI hPnormI : (P : Subgroup H).Normal := hPnorm
      haveI hPcycI : IsCyclic (P : Subgroup H) := hPcyc
      set a := (Nat.card H).factorization p with hadef
      -- step 3: Schur–Zassenhaus complement
      have hexact : a = (Nat.card H).factorization p := rfl
      have hcopPF : (Nat.card (P : Subgroup H)).Coprime (P : Subgroup H).index :=
        coprime_card_pow_index_of_sylow hpprime hapos0 hcardP hexact
      obtain ⟨F, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcopPF
      have hcardmul : Nat.card (P : Subgroup H) * Nat.card F = Nat.card H := hcomp.card_mul_card
      have hcardFpos : 0 < Nat.card F := Nat.card_pos
      have hPpos : 0 < Nat.card (P : Subgroup H) := Nat.card_pos
      have hcop : (Nat.card (P : Subgroup H)).Coprime (Nat.card F) := by
        have hFidx : Nat.card F = (P : Subgroup H).index := by
          have h2 : (Nat.card (P : Subgroup H)) * (P : Subgroup H).index = Nat.card H :=
            Subgroup.card_mul_index _
          exact Nat.mul_left_cancel hPpos (by rw [hcardmul, h2])
        rw [hFidx]
        exact hcopPF
      have hqpos2 : (0 : ℚ) < (q : ℚ) - 1 := by
        have h2 : (2 : ℚ) ≤ q := by exact_mod_cast hqprime.two_le
        linarith
      have hcardHpos : 0 < Nat.card H := Nat.card_pos
      have hcardH1 : 1 < Nat.card H := by
        rw [Nat.card_eq_fintype_card]
        exact hn1'
      have hminN : (Nat.card H).minFac = q := by
        rw [Nat.card_eq_fintype_card]
      have hmaxN : (Nat.card H).maxPrimeFac = p := by
        rw [Nat.card_eq_fintype_card]
      -- case split: is `F` trivial?
      by_cases hF1 : Nat.card F = 1
      · -- base case: `n = p^a` exactly
        have hna : Nat.card H = p ^ a := by
          rw [← hcardmul, hcardP, hF1, mul_one]
        have hcardHp : Fintype.card H = p ^ a := by
          have h1 : Nat.card H = Fintype.card H := Nat.card_eq_fintype_card
          rw [h1] at hna
          exact hna
        have hnQ : ((Fintype.card H : ℚ) / (Fintype.card H).maxPrimeFac)
            = (p : ℚ) ^ (a - 1) := by
          have h1 : ((Fintype.card H : ℕ) : ℚ) = (p : ℚ) ^ a := by
            have h2 : ((Fintype.card H : ℕ) : ℚ) = ((p ^ a : ℕ) : ℚ) := by
              exact_mod_cast hcardHp
            rw [h2]
            push_cast
            ring
          rw [hpdef, h1]
          exact pow_div_eq_pow_pred hpprime.pos hapos0
        exact isCyclic_of_prime_power_card_of_exists_orderOf_gt_div hpprime hapos0 hcardHp
          ⟨x, by rwa [hnQ] at hx⟩
      · -- descent case: `1 < |F|`
        have hF1' : 1 < Nat.card F := by omega
        have hmulG : (psiC (Fintype.card H) : ℚ) ≤ psi H * ((q : ℚ) - 1) :=
          psiC_le_psi_mul_of_ratio_le H hqpos2 hhyp
        have hdesc : (psiC (Fintype.card F) : ℚ) ≤ psi F * ((q : ℚ) - 1) :=
          psiC_le_psi_mul_complement_descent hpprime hapos0 hcardP hcomp hcop hqpos2 hmulG
        have hratioF : 1 / ((q : ℚ) - 1) ≤ psiRatio F :=
          ratio_le_of_psiC_le_psi_mul F hqpos2 hdesc
        -- `q ≠ p`: else every prime of `|F|` is forced to `p`, contradicting coprimality
        have hqne : q ≠ p := by
          intro heq
          obtain ⟨r, hrr, hrdvd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.card F ≠ 1)
          have hFdvdn : Nat.card F ∣ Nat.card H := ⟨Nat.card (P : Subgroup H), by
            have hcm := hcardmul.symm
            rw [mul_comm] at hcm
            exact hcm⟩
          have hrdvdn : r ∣ Nat.card H := dvd_trans hrdvd hFdvdn
          have hrle : r ≤ p := by
            have h := Nat.le_maxPrimeFac (by omega) hrr hrdvdn
            rwa [hmaxN] at h
          have hrge : p ≤ r := by
            have hmin := Nat.minFac_le_of_dvd hrr.two_le hrdvdn
            rw [hminN, heq] at hmin
            exact hmin
          have heq2 : r = p := le_antisymm hrle hrge
          have hpF : p ∣ Nat.card F := heq2 ▸ hrdvd
          have hcopred : (p : ℕ).Coprime (Nat.card F) := by
            have hpa : (p ^ a : ℕ).Coprime (Nat.card F) := by
              rw [← hcardP]
              exact hcop
            exact hpa.coprime_dvd_left (dvd_pow_self p (by omega))
          exact (hpprime.coprime_iff_not_dvd.mp hcopred) hpF
        -- `q ∣ |F|` since coprime to the `p`-part
        have hqdvdn : q ∣ Nat.card H := by
          have h : (Nat.card H).minFac ∣ Nat.card H := Nat.minFac_dvd _
          rwa [hminN] at h
        have hqdvdF : q ∣ Nat.card F := by
          have hnexp : Nat.card H = p ^ a * Nat.card F := by
            rw [← hcardP]; exact hcardmul.symm
          exact dvd_of_dvd_mul_prime_pow_ne hqprime hpprime hqdvdn hqne hnexp
        -- the minFac inheritance
        have hFdvdn : Nat.card F ∣ Nat.card H := ⟨Nat.card (P : Subgroup H), by
          have hcm := hcardmul.symm
          rw [mul_comm] at hcm
          exact hcm⟩
        have hqdvdF2 : (Nat.card H).minFac ∣ Nat.card F := by
          rw [hminN]
          exact hqdvdF
        have hminF : (Nat.card F).minFac = q := by
          have hm := minFac_eq_of_dvd_of_dvd (m := Nat.card F) (n := Nat.card H)
            hcardH1 hF1' hFdvdn hqdvdF2
          rwa [hminN] at hm
        have hcardFfin : Fintype.card F = Nat.card F := by rw [Nat.card_eq_fintype_card]
        have hminFfin : (Fintype.card F).minFac = q := by
          rw [hcardFfin]; exact hminF
        have hratioF2 : 1 / (((Fintype.card F).minFac : ℚ) - 1) ≤ psiRatio F := by
          rw [hminFfin]; exact hratioF
        -- induction on `F` — strictly smaller cardinality
        have hcardFlt : Fintype.card F < Fintype.card H := by
          have hP1 : 1 < Nat.card (P : Subgroup H) := by
            rw [hcardP]
            exact one_lt_pow₀ hpprime.one_lt hapos0.ne'
          have hfin1 : Fintype.card F = Nat.card F := by rw [Nat.card_eq_fintype_card]
          have hfin2 : Fintype.card H = Nat.card H := by rw [Nat.card_eq_fintype_card]
          rw [hfin1, hfin2]
          nlinarith [hcardmul, hP1, hcardFpos]
        haveI hFcyc : IsCyclic F := ih hcardFlt hratioF2
        -- the centralizer dichotomy
        by_cases htop : centralizerIn (P : Subgroup H) F = ⊤
        · exact isCyclic_of_centralizerIn_eq_top hcomp hcop htop
        · exfalso
          have hpqn : q ≤ p := by
            have hmin := Nat.minFac_le_of_dvd hpprime.two_le hpdvd
            rwa [hqdef] at hmin
          have hqp2 : (Fintype.card F).minFac < p := by
            rw [hminFfin]
            rcases eq_or_lt_of_le hpqn with heq | hlt
            · exact absurd heq hqne
            · exact hlt
          have hF1fin : 1 < Fintype.card F := by
            rw [hcardFfin]; exact hF1'
          have hend := hlm711_psiRatio_lt_of_proper_centralizer hpprime hapos0 hcardP hcomp
            hcop htop hF1fin hqp2
          rw [hminFfin] at hend
          have hhyp2 : 1 / ((q : ℚ) - 1) ≤ psiRatio H := hhyp
          linarith [hend, hhyp2]


/-- **Theorem 3 of Herzog–Longobardi–Maj**: a non-cyclic finite group `H`
satisfies `psiRatio H < 1/(minFac − 1)`.  The direct form, from the
contrapositive induction `hlm711_thm3_aux`. -/
theorem hlm711_theorem3 : Hlm711Theorem3Statement := by
  intro H hGrp hFin hnc
  rcases lt_or_ge (psiRatio H) (1 / ((Fintype.card H).minFac - 1 : ℚ)) with h | h
  · exact h
  · exact absurd (hlm711_thm3_aux (Fintype.card H) (le_refl _) h) hnc

/-- **Corollary 4 of Herzog–Longobardi–Maj** (remark level): a non-cyclic
group of odd order satisfies `psiRatio < 1/2` — Theorem 3 at `q ≥ 3`, since
`1/(q−1) ≤ 1/2`. -/
theorem hlm711_corollary4 {H : Type u} [Group H] [Fintype H] (hnc : ¬ IsCyclic H)
    (hodd : ¬ 2 ∣ Fintype.card H) : psiRatio H < 1 / 2 := by
  have h3 := hlm711_theorem3 (H := H) hnc
  have hn1 : 1 < Fintype.card H := by
    have hpos : 0 < Fintype.card H := Fintype.card_pos
    rcases eq_or_ne (Fintype.card H) 1 with h1 | hne
    · exfalso
      obtain ⟨u, hu⟩ := Fintype.card_eq_one_iff.mp h1
      haveI : Subsingleton H := ⟨fun a b => by rw [hu a, hu b]⟩
      exact hnc isCyclic_of_subsingleton
    · omega
  have hprime := Nat.prime_maxPrimeFac_of_one_lt hn1
  have hmf2 : (Fintype.card H).minFac ≠ 2 := by
    intro h2
    have hdvd : 2 ∣ Fintype.card H := h2 ▸ Nat.minFac_dvd _
    exact hodd hdvd
  have hmfge : 3 ≤ (Fintype.card H).minFac := by
    have h2 := (Nat.minFac_prime (by omega : Fintype.card H ≠ 1)).two_le
    omega
  have hbound : 1 / (((Fintype.card H).minFac : ℚ) - 1) ≤ 1 / 2 := by
    have hmfq : (3 : ℚ) ≤ (Fintype.card H).minFac := by exact_mod_cast hmfge
    have hpos2 : (0 : ℚ) < 2 := by norm_num
    have hposmf : (0 : ℚ) < ((Fintype.card H).minFac : ℚ) - 1 := by linarith
    have : (2 : ℚ) ≤ ((Fintype.card H).minFac : ℚ) - 1 := by linarith
    exact one_div_le_one_div_of_le hpos2 this
  linarith


end PsiQ2
