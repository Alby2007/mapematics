import PsiQ2.GeneralQ.PowAssembly

/-!
# The sharp theorem for every power of the smallest prime (GT Brief 15)

For every odd prime `q` and every `k ≥ 1`: a non-nilpotent group of odd order
with smallest prime divisor `q` and order divisible by `qᵏ` has `ψ′(G) ≤ c`,
where `c` is the largest configuration value, and equality holds exactly for
the extremal shapes.  Unconditional: the only hypothesis on `c` is that it is
the configuration maximum, which exists by `exists_powConfigMax`.  Which
family attains `c` is not addressed.
-/

namespace PsiQ2

universe u

/-- Groups of either extremal shape with configuration value `c` have
`ψ′(G) = c`. -/
theorem psiRatio_eq_of_isPowExtremal {q k : ℕ} {c : ℚ} (hq : q.Prime)
    (G : Type u) [Group G] [Fintype G] (hext : IsPowExtremal q k c G) : psiRatio G = c := by
  rcases hext with ⟨p, hp, hdiv, hcval, hG⟩ | ⟨ℓ, p, hℓ, -, hp, hdiv, hcval, hG⟩
  · rw [hcval]
    exact psiRatio_eq_powConfigValue hp hq hdiv G hG
  · rw [hcval]
    exact psiRatio_eq_sgConfigValue_of_extremal hp hℓ hdiv G hG

/-- The sharp bound and equality classification for every odd prime `q` and
every `k ≥ 1`.  `c` is the configuration maximum; no further hypothesis on it
is used. -/
theorem generalQ_sharp_pow (q k : ℕ) (hq : q.Prime) (h3 : 3 ≤ q) (hk : 1 ≤ k)
    (c : ℚ) (hc : IsPowConfigMax q k c) (G : Type u) [Group G] [Fintype G] :
    ¬ 2 ∣ Fintype.card G → (Fintype.card G).minFac = q →
    q ^ k ∣ Fintype.card G → ¬ Group.IsNilpotent G →
    psiRatio G ≤ c ∧ (psiRatio G = c ↔ IsPowExtremal q k c G) := by
  intro hodd hqmin hqk hnn
  have key : c ≤ psiRatio G → IsPowExtremal q k c G :=
    isPowExtremal_of_le_psiRatio hq h3 hk hc G hodd hqmin hqk hnn
  refine ⟨?_, fun h => key h.ge, psiRatio_eq_of_isPowExtremal hq G⟩
  rcases le_total (psiRatio G) c with h | h
  · exact h
  · exact (psiRatio_eq_of_isPowExtremal hq G (key h)).le

end PsiQ2
