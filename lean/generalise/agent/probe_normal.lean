import Mathlib

-- step 1: conjugation of transpositions is computable
example : Equiv.swap 1 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ = (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) := by decide

-- step 2: elements of zpowers of an involution are 1 or the element itself
lemma mem_zpowers_involution {G : Type*} [Group G] {g : G} (hg : orderOf g = 2) {x : G}
    (hx : x ∈ Subgroup.zpowers g) : x = 1 ∨ x = g := by
  rw [Subgroup.mem_zpowers_iff] at hx
  obtain ⟨k, hk⟩ := hx
  have hred : g ^ (k % (orderOf g : ℤ)) = g ^ k := zpow_mod_orderOf g k
  rw [hg] at hred
  have hr : k % (2 : ℤ) = 0 ∨ k % (2 : ℤ) = 1 := by omega
  rcases hr with h0 | h1
  · left
    have hpow : g ^ k = 1 := by
      have h2 : g ^ (k % (2 : ℤ)) = g ^ k := hred
      rw [h0, zpow_zero] at h2
      exact h2.symm
    exact hk.symm.trans hpow
  · right
    have hpow : g ^ k = g := by
      have h2 : g ^ (k % (2 : ℤ)) = g ^ k := hred
      rw [h1, zpow_one] at h2
      exact h2.symm
    exact hk.symm.trans hpow

-- step 3: swap 0 2 is not in zpowers (swap 0 1) since it equals neither 1 nor swap 0 1
example : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) ∉ Subgroup.zpowers (Equiv.swap 0 1) := by
  intro hmem
  have h2 : orderOf (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
  rcases mem_zpowers_involution h2 hmem with h | h
  · have : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) ≠ 1 := by decide
    exact this h
  · have : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by decide
    exact this h

-- step 4: therefore zpowers (swap 0 1) is not normal — the refutation core
example : ¬ (Subgroup.zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3))).Normal := by
  intro hnorm
  have hconj : Equiv.swap 1 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ ∈
      Subgroup.zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) := by
    have hmem : Equiv.swap 0 1 ∈ Subgroup.zpowers (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) :=
      Subgroup.mem_zpowers _
    exact hnorm.conj_mem _ hmem _
  have hcomp : Equiv.swap 1 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ = (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) := by decide
  rw [hcomp] at hconj
  have hnot : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) ∉ Subgroup.zpowers (Equiv.swap 0 1) := by
    intro hmem
    have h2 : orderOf (Equiv.swap 0 1 : Equiv.Perm (Fin 3)) = 2 :=
    orderOf_eq_prime (by decide) (by decide)
    rcases mem_zpowers_involution h2 hmem with h | h
    · have : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) ≠ 1 := by decide
      exact this h
    · have : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by decide
      exact this h
  exact hnot hconj
