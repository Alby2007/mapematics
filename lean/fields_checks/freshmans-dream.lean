import Mathlib

-- Judson (freshmans dream): Let $p$ be prime and $D$ be an integral domain of characteristic $p$. Then a^{p^n} + b^{p^n} = (a + b)^{p^n} for all positive integers $n$.

set_option maxHeartbeats 800000 in
theorem check_freshmans_dream  {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p] (n : ℕ) (a b : R) :
    (a + b) ^ p ^ n = a ^ p ^ n + b ^ p ^ n := by
  exact?
