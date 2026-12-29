import PsiQ2.Fitting.PermFour
import PsiQ2.General.CyclicMaximality
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Data.ZMod.Basic

/-!
# The equality case `ψ′(G) = 67/301` (GT Brief 19)

`mulEquiv_perm_four_prod_of_psi` is **conditional** on the named hypothesis `Classification`,
like `metanilpotent_of_psi`: a finite group with `ψ′(G) = 67/301` that is not metanilpotent
is `S₄ × C_m` with `m` prime to 6. The proof divides out normal cyclic Sylow subgroups one at
a time; equality forces each of them to be a direct factor.
-/

namespace PsiQ2

open Finset

namespace Fitting

/-- The conclusion of the equality case. -/
def IsPermFourProd (G : Type*) [Group G] : Prop :=
  ∃ m : ℕ, m.Coprime 6 ∧ Nonempty (G ≃* Equiv.Perm (Fin 4) × Multiplicative (ZMod m))

/-- A normal cyclic Sylow subgroup centralised by a complement is a direct factor. -/
lemma nonempty_mulEquiv_prod_of_centralizer {G : Type*} [Group G] [Fintype G] {K F : Subgroup G}
    (hcomp : K.IsComplement' F) (hcent : centralizerIn K F = ⊤) : Nonempty (G ≃* F × K) := by
  have hcomm : ∀ (x : K) (f : F), Commute (K.subtype x) (F.subtype f) := fun x f =>
    mem_centralizerIn.1 (hcent ▸ Subgroup.mem_top f) x
  let f : K × F →* G := K.subtype.noncommCoprod F.subtype hcomm
  have hf : Function.Bijective f := hcomp
  exact ⟨(MulEquiv.ofBijective f hf).symm.trans MulEquiv.prodComm⟩

/-- Coprime cyclic factors combine. -/
lemma nonempty_mulEquiv_zmod_prod {K : Type*} [Group K] [IsCyclic K] {m k : ℕ}
    (hK : Nat.card K = k) (h : m.Coprime k) :
    Nonempty (Multiplicative (ZMod m) × K ≃* Multiplicative (ZMod (m * k))) := by
  subst hK
  exact ⟨(((ZMod.chineseRemainder h).toAddEquiv.toMultiplicative.trans
    (MulEquiv.prodMultiplicative _ _)).trans
      (MulEquiv.prodCongr (MulEquiv.refl _) (zmodCyclicMulEquiv inferInstance))).symm⟩

/-- The induction step: if `G` has a non-trivial normal cyclic Sylow subgroup `K` and the
equality case holds for `G ⧸ K`, then it holds for `G`. -/
theorem isPermFourProd_of_sylow (hC : Classification) (G : Type) [Group G] [Fintype G]
    (hG : 301 * psi G = 67 * psiC (Fintype.card G)) (hn : ¬ Metanilpotent G)
    (ih : ∀ (H : Type) [Group H] [Fintype H], Fintype.card H < Fintype.card G →
      301 * psi H = 67 * psiC (Fintype.card H) → ¬ Metanilpotent H → IsPermFourProd H)
    {P a : ℕ} (K : Subgroup G) [K.Normal] [IsCyclic K] (hP : P.Prime) (ha0 : a ≠ 0)
    (hKcard : Nat.card K = P ^ a) (hidx : ¬ P ∣ K.index) : IsPermFourProd G := by
  classical
  have hle := psi_le_quotient_mul K hP ha0 hKcard hidx
  have hmul := psiC_card_eq K hP hKcard hidx
  have hQ : Fintype.card (G ⧸ K) = K.index := by
    rw [← Nat.card_eq_fintype_card, Subgroup.index_eq_card]
  have hpos : 0 < psiC (P ^ a) := psiC_pos (pow_pos hP.pos a).ne'
  have hnQ : ¬ Metanilpotent (G ⧸ K) := fun h => hn (metanilpotent_of_quotient_cyclic K h)
  have hQeq : 301 * psi (G ⧸ K) = 67 * psiC (Fintype.card (G ⧸ K)) := by
    refine le_antisymm (not_lt.1 fun h => hnQ (metanilpotent_of_psi hC _ h)) ?_
    rw [hQ]
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    calc psiC (P ^ a) * (67 * psiC K.index) = 67 * psiC (Fintype.card G) := by rw [hmul]; ring
      _ = 301 * psi G := hG.symm
      _ ≤ 301 * (psi (G ⧸ K) * psiC (P ^ a)) := Nat.mul_le_mul_left _ hle
      _ = psiC (P ^ a) * (301 * psi (G ⧸ K)) := by ring
  have hmn : Fintype.card (G ⧸ K) < Fintype.card G := by
    rw [← card_quotient_mul K, hKcard]
    exact lt_mul_of_one_lt_right Fintype.card_pos (Nat.one_lt_pow ha0 hP.one_lt)
  obtain ⟨m, hm6, ⟨e⟩⟩ := ih (G ⧸ K) hmn hQeq hnQ
  -- a complement
  have hcopidx : (Nat.card K).Coprime K.index := by
    rw [hKcard]; exact Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hP).2 hidx)
  obtain ⟨F, hF⟩ := Subgroup.exists_right_complement'_of_coprime hcopidx
  let eF : G ⧸ K ≃* F := hF.symm.QuotientMulEquiv
  have hFcard : Nat.card F = K.index := by
    rw [← Nat.card_congr eF.toEquiv, Subgroup.index_eq_card]
  have hψF : psi F = psi (G ⧸ K) := (psi_mulEquiv eF).symm
  have hψK : psi K = psiC (P ^ a) := by
    rw [psi_of_cyclic, ← Nat.card_eq_fintype_card, hKcard]
  have hψ : psi G = psi K * psi F := by
    have h : 301 * psi G = 301 * (psi K * psi F) := by
      rw [hG, hmul, hψK, hψF, ← hQ]
      calc 67 * (psiC (P ^ a) * psiC (Fintype.card (G ⧸ K)))
          = psiC (P ^ a) * (67 * psiC (Fintype.card (G ⧸ K))) := by ring
        _ = psiC (P ^ a) * (301 * psi (G ⧸ K)) := by rw [hQeq]
        _ = _ := by ring
    omega
  have hcent := (psi_le_mul_complement_and_eq_iff_centralizer hP (Nat.pos_of_ne_zero ha0) hKcard
    hF (by rw [hFcard]; exact hcopidx)).2.1 hψ
  obtain ⟨e1⟩ := nonempty_mulEquiv_prod_of_centralizer hF hcent
  -- `P` divides neither 6 nor `m`
  have hidx24 : K.index = 24 * m := by
    rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv, Nat.card_prod, Nat.card_perm]
    have h : Nat.card (Multiplicative (ZMod m)) = m := Nat.card_zmod m
    rw [h, Nat.card_eq_fintype_card, Fintype.card_fin]; rfl
  have hP6 : (P ^ a).Coprime 6 := by
    refine Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hP).2 fun h => hidx ?_)
    rw [hidx24]; exact (h.trans (by norm_num : 6 ∣ 24)).mul_right m
  have hPm : m.Coprime (P ^ a) := by
    refine (Nat.Coprime.pow_left a ((Nat.Prime.coprime_iff_not_dvd hP).2 fun h => hidx ?_)).symm
    rw [hidx24]; exact h.mul_left 24
  obtain ⟨e2⟩ := nonempty_mulEquiv_zmod_prod hKcard hPm
  refine ⟨m * P ^ a, Nat.Coprime.mul_left hm6 hP6, ⟨?_⟩⟩
  exact e1.trans (((MulEquiv.prodCongr (eF.symm.trans e) (MulEquiv.refl K)).trans
    MulEquiv.prodAssoc).trans (MulEquiv.prodCongr (MulEquiv.refl _) e2))

/-- A normal cyclic subgroup `K` whose order is divisible by a prime `P` not dividing `[G : K]`
contains a normal cyclic Sylow `P`-subgroup of `G`. -/
lemma exists_sylow_of_cyclic_normal {G : Type*} [Group G] [Finite G] (K : Subgroup G) [K.Normal]
    [IsCyclic K] {P : ℕ} (hP : P.Prime) (hPK : P ∣ Nat.card K) (hidx : ¬ P ∣ K.index) :
    ∃ (a : ℕ) (S : Subgroup G), a ≠ 0 ∧ S.Normal ∧ IsCyclic S ∧ Nat.card S = P ^ a ∧
      ¬ P ∣ S.index := by
  have : Fact P.Prime := ⟨hP⟩
  obtain ⟨Q⟩ : Nonempty (Sylow P K) := inferInstance
  let _ := IsCyclic.commGroup (α := K)
  have : (Q : Subgroup K).Characteristic := Sylow.characteristic_of_normal Q inferInstance
  refine ⟨(Nat.card K).factorization P, (Q : Subgroup K).map K.subtype,
    (hP.factorization_pos_of_dvd Nat.card_pos.ne' hPK).ne',
    ConjAct.normal_of_characteristic_of_normal,
    Subgroup.isCyclic_of_le (Subgroup.map_subtype_le _), ?_, ?_⟩
  · rw [Subgroup.card_map_of_injective K.subtype_injective, Sylow.card_eq_multiplicity]
  · rw [Subgroup.index_map_subtype]
    exact fun h => (hP.dvd_mul.1 h).elim Q.not_dvd_index hidx

end Fitting

open Fitting in
/-- **Conditional on `Classification`.** If `ψ′(G) = 67/301` and `G` is not metanilpotent, then
`G` is `S₄ × C_m` for some `m` prime to 6. -/
theorem mulEquiv_perm_four_prod_of_psi (hC : Classification) (G : Type) [Group G] [Fintype G]
    (hG : 301 * psi G = 67 * psiC (Fintype.card G)) (hn : ¬ Metanilpotent G) :
    ∃ m : ℕ, m.Coprime 6 ∧
      Nonempty (G ≃* Equiv.Perm (Fin 4) × Multiplicative (ZMod m)) := by
  change IsPermFourProd G
  induction hc : Fintype.card G using Nat.strong_induction_on generalizing G with
  | _ n ih =>
  classical
  have ih' : ∀ (H : Type) [Group H] [Fintype H], Fintype.card H < Fintype.card G →
      301 * psi H = 67 * psiC (Fintype.card H) → ¬ Metanilpotent H → IsPermFourProd H :=
    fun H _ _ hlt h1 h2 => ih _ (hc ▸ hlt) H h1 h2 rfl
  have h1 : Fintype.card G ≠ 1 := fun h1 => by
    have : Subsingleton G := Fintype.card_le_one_iff_subsingleton.1 h1.le
    exact hn ⟨⊥, inferInstance, inferInstance, inferInstance⟩
  rcases exists_sylow_or_index_le G h1 hG.ge with
    ⟨P, a, K, hP, ha0, _, _, hKcard, hidx⟩ | ⟨C, _, hi14⟩
  · exact isPermFourProd_of_sylow hC G hG hn ih' K hP ha0 hKcard hidx
  obtain ⟨L, hL, hsp⟩ := exists_spectrum_quotient_core hC G C hi14 hn
  set K := C.normalCore with hK
  have : IsCyclic K := Subgroup.isCyclic_of_le (Subgroup.normalCore_le C)
  have hb := bound_of_spectrum _ L hL hsp (Nat.card K) Nat.card_pos.ne'
  rw [card_quotient_mul] at hb
  obtain ⟨rfl, h2, h3⟩ := hb.2 (le_antisymm hb.1 (hG ▸ Nat.mul_le_mul_left _ (psi_le K)))
  obtain ⟨e⟩ := nonempty_mulEquiv_perm_four (G ⧸ K) hsp
  by_cases hk1 : Nat.card K = 1
  · have hbot : K = ⊥ := Subgroup.card_eq_one.1 hk1
    have e0 : G ≃* G ⧸ K :=
      (QuotientGroup.quotientBot (G := G)).symm.trans (QuotientGroup.quotientMulEquivOfEq hbot.symm)
    exact ⟨1, by norm_num, ⟨(e0.trans e).trans MulEquiv.prodUnique.symm⟩⟩
  · obtain ⟨P, hP, hPK⟩ := Nat.exists_prime_and_dvd hk1
    have hidx : ¬ P ∣ K.index := by
      have h24 : K.index = 2 ^ 3 * 3 := by
        rw [Subgroup.index_eq_card, Nat.card_congr e.toEquiv, Nat.card_perm]; simp; decide
      rw [h24]
      intro h
      rcases hP.dvd_mul.1 h with h | h
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_two).1 (hP.dvd_of_dvd_pow h) ▸ hPK)
      · exact h3 ((Nat.prime_dvd_prime_iff_eq hP Nat.prime_three).1 h ▸ hPK)
    obtain ⟨a, S, ha0, _, _, hScard, hSidx⟩ := exists_sylow_of_cyclic_normal K hP hPK hidx
    exact isPermFourProd_of_sylow hC G hG hn ih' S hP ha0 hScard hSidx

end PsiQ2
