import Mathlib

theorem poly_degree_zero_isunit {D : Type*} [DivisionRing D]
    {p : Polynomial D} (h : p.natDegree = 0) (hp : p ≠ 0) :
    IsUnit p := by
  rw [Polynomial.natDegree_eq_zero] at h
  obtain ⟨a, ha⟩ := h
  subst ha
  have ha0 : a ≠ 0 := by
    intro hc; apply hp; rw [hc, Polynomial.C_0]
  exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr ha0)
