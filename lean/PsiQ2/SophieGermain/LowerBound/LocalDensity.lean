import PsiQ2.SophieGermain.LowerBound.Basic
import PsiQ2.SophieGermain.Admissibility

/-!
# Local density facts for the Chen-type Sophie Germain sieve

This module implements the elementary parts of route document §4.3 (the
transfer analysis): the local structure of the sequence `{2p + 1 : p prime}`
sifted over odd primes.  Everything here is unconditional elementary arithmetic
— route document §4.1 layer A, node A3.

The central facts:

* `two_not_dvd_two_mul_add_one` — the prime `2` never divides a sifted value
  `2n + 1` (route document §4.3 step 2: the sieve product runs over odd primes).
* `card_chenBadClasses_odd_prime` — for an odd prime `q` exactly **one**
  residue class of `p` mod `q` makes `q ∣ 2p + 1` (the class `-2⁻¹`): the sieve
  dimension is `κ = 1` (route document §4.3 step 2).  This is the dimension-1
  counterpart of the dimension-2 analysis in `Admissibility.lean`, which the
  reuse audit (§3.1) identified as the existing infrastructure.
* `exists_admissible_residue_shifted_pair` — the shifted pair `{n + 1, 2n + 3}`
  of the literature application (route document §2.2) is admissible: for every
  prime modulus some residue class avoids both forms.
-/

namespace PsiQ2

open Finset

/-- The prime `2` never divides a sifted value `2n + 1` (route document §4.3
step 2 — the sieve of the Chen-type problem runs over odd primes only). -/
theorem two_not_dvd_two_mul_add_one (n : ℕ) : ¬ 2 ∣ 2 * n + 1 := by
  omega

/-- A prime `p` divisible by a prime `q` must equal it — the reason the zero
residue class costs nothing in the Chen sieve and the dimension is `1` rather
than `2` (route document §4.3 step 2). -/
theorem prime_dvd_prime_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : q ∣ p) :
    q = p :=
  (Nat.prime_dvd_prime_iff_eq hq hp).mp h

/-- For an odd prime `q`, the residue classes in `[0, q)` making `q ∣ 2n + 1`
form a singleton: the dimension-1 local count of the Chen sieve (route document
§4.3 step 2). -/
theorem chenBadClasses_eq_singleton_of_odd_prime {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) :
    ∃ m : ℕ, m < r ∧ ((Finset.Icc 0 (r - 1)).filter fun n => r ∣ 2 * n + 1) = {m} := by
  have hr : r.Prime := Fact.out
  have hrpos : 0 < r := hr.pos
  have hodd : Odd r := hr.odd_of_ne_two hr2
  obtain ⟨m, hmr⟩ := hodd
  have hm_lt : m < r := by omega
  refine ⟨m, hm_lt, ?_⟩
  have h2ne : (2 : ZMod r) ≠ 0 := by
    change ((2 : ℕ) : ZMod r) ≠ 0
    intro hz
    have h2dvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp hz
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2dvd)
  have hmroot : (m : ZMod r) = -(2 : ZMod r)⁻¹ := by
    have hnat : ((2 * m + 1 : ℕ) : ZMod r) = 0 := by
      rw [← hmr]
      exact ZMod.natCast_self r
    push_cast at hnat
    have hlin : 2 * (m : ZMod r) = -1 := eq_neg_of_add_eq_zero_left hnat
    calc
      (m : ZMod r) = (2 : ZMod r)⁻¹ * (2 * (m : ZMod r)) := by
        rw [inv_mul_cancel_left₀ h2ne]
      _ = (2 : ZMod r)⁻¹ * (-1) := by rw [hlin]
      _ = -(2 : ZMod r)⁻¹ := by ring
  ext x
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · intro hx
    rcases hx with ⟨⟨_hx0, hxr⟩, hdvd⟩
    have hxlt : x < r := by omega
    have hlin0 : (x : ZMod r) * 2 + 1 = 0 := by
      have hcast : ((2 * x + 1 : ℕ) : ZMod r) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      push_cast at hcast
      ring_nf at hcast ⊢
      exact hcast
    have hroot : (x : ZMod r) = -(2 : ZMod r)⁻¹ := by
      have h2x : 2 * (x : ZMod r) = -1 := by
        have hcomm : (x : ZMod r) * 2 = 2 * (x : ZMod r) := by ring
        rw [hcomm] at hlin0
        exact eq_neg_of_add_eq_zero_left hlin0
      calc
        (x : ZMod r) = (2 : ZMod r)⁻¹ * (2 * (x : ZMod r)) := by
          rw [inv_mul_cancel_left₀ h2ne]
        _ = (2 : ZMod r)⁻¹ * (-1) := by rw [h2x]
        _ = -(2 : ZMod r)⁻¹ := by ring
    have hxmcast : (x : ZMod r) = (m : ZMod r) := hroot.trans hmroot.symm
    have hv := congrArg ZMod.val hxmcast
    rw [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hm_lt] at hv
    exact hv
  · intro hx
    rw [hx]
    constructor
    · exact ⟨Nat.zero_le m, Nat.le_sub_one_of_lt hm_lt⟩
    · have hmcastzero : (m : ZMod r) * 2 + 1 = 0 := by
        rw [hmroot]
        have hcomm : (-(2 : ZMod r)⁻¹) * 2 = 2 * (-(2 : ZMod r)⁻¹) := by ring
        rw [hcomm]
        calc
          2 * (-(2 : ZMod r)⁻¹) + 1 = -(2 * (2 : ZMod r)⁻¹) + 1 := by ring
          _ = -1 + 1 := by rw [mul_inv_cancel₀ h2ne]
          _ = 0 := by ring
      have hcast : ((2 * m + 1 : ℕ) : ZMod r) = 0 := by
        have h2mul : ((2 * m + 1 : ℕ) : ZMod r) = 2 * (m : ZMod r) + 1 := by
          push_cast
          ring
        rw [h2mul]
        have hcomm : 2 * (m : ZMod r) = (m : ZMod r) * 2 := by ring
        rw [hcomm]
        exact hmcastzero
      exact (ZMod.natCast_eq_zero_iff _ _).mp hcast

/-- The exact dimension-1 count: one residue class per odd prime (route
document §4.3 step 2 — sieve dimension `κ = 1`). -/
theorem card_chenBadClasses_odd_prime {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2) :
    ((Finset.Icc 0 (r - 1)).filter fun n => r ∣ 2 * n + 1).card = 1 := by
  obtain ⟨m, _hm_lt, hset⟩ := chenBadClasses_eq_singleton_of_odd_prime (r := r) hr2
  rw [hset]
  simp

/-- At most one residue class in `[0, r)` solves `2n + c ≡ 0` modulo an odd
prime `r`: the linear uniqueness behind the dimension-1 density (route document
§4.3 step 2).  Elementary version needing no modular inverse machinery. -/
theorem card_linBadClasses_le_one_of_odd_prime {r : ℕ} [Fact r.Prime] (hr2 : r ≠ 2)
    (c : ℕ) :
    ((Finset.Icc 0 (r - 1)).filter fun n => r ∣ 2 * n + c).card ≤ 1 := by
  have hr : r.Prime := Fact.out
  rw [Finset.card_le_one]
  intro a ha b hb
  rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
  obtain ⟨⟨_ha0, har⟩, hadvd⟩ := ha
  obtain ⟨⟨_hb0, hbr⟩, hbdvd⟩ := hb
  have hr : r.Prime := Fact.out
  have hrpos : 0 < r := hr.pos
  have halt : a < r := by omega
  have hblt : b < r := by omega
  -- cast both equations into ZMod r and cancel the factor 2 there
  have haeq : (2 : ZMod r) * a + c = 0 := by
    have hcast : ((2 * a + c : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hadvd
    push_cast at hcast
    exact hcast
  have hbeq : (2 : ZMod r) * b + c = 0 := by
    have hcast : ((2 * b + c : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hbdvd
    push_cast at hcast
    exact hcast
  have h2ne : (2 : ZMod r) ≠ 0 := by
    change ((2 : ℕ) : ZMod r) ≠ 0
    intro hz
    have h2dvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp hz
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2dvd)
  have ha2 : (2 : ZMod r) * a = -c := eq_neg_of_add_eq_zero_left haeq
  have hb2 : (2 : ZMod r) * b = -c := eq_neg_of_add_eq_zero_left hbeq
  have heq2 : (2 : ZMod r) * (a : ZMod r) = 2 * (b : ZMod r) := by rw [ha2, hb2]
  have habmod : (a : ZMod r) = (b : ZMod r) := mul_left_cancel₀ h2ne heq2
  have hv := congrArg ZMod.val habmod
  rw [ZMod.val_natCast_of_lt halt, ZMod.val_natCast_of_lt hblt] at hv
  exact hv

/-- The shifted pair `{n + 1, 2n + 3}` of the literature application of the
weighted Chen theorem (route document §2.2) is admissible: for every prime
modulus `r` some residue class in `[0, r)` avoids both linear forms.  This is
the hypothesis-checking input behind the literature verification, here proved
as elementary combinatorics. -/
theorem exists_admissible_residue_shifted_pair {r : ℕ} [Fact r.Prime] :
    ∃ n : ℕ, n < r ∧ ¬ r ∣ n + 1 ∧ ¬ r ∣ 2 * n + 3 := by
  have hr : r.Prime := Fact.out
  rcases hr.eq_two_or_odd' with rfl | hodd
  · exact ⟨0, by norm_num, by decide, by decide⟩
  · have hr2 : r ≠ 2 := by
      intro hreq
      subst r
      obtain ⟨k, hk⟩ := hodd
      omega
    have hrge : 3 ≤ r := by
      have h2 := hr.two_le
      omega
    -- bad classes of the constant-coefficient form `n + 1`: at most one
    have hbad1 : ((Finset.Icc 0 (r - 1)).filter fun n => r ∣ n + 1).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      rw [Finset.mem_filter, Finset.mem_Icc] at ha hb
      obtain ⟨⟨_ha0, har⟩, hadvd⟩ := ha
      obtain ⟨⟨_hb0, hbr⟩, hbdvd⟩ := hb
      -- a + 1 and b + 1 are both multiples of r in (0, r]
      have hapos : 0 < a + 1 := by omega
      have hbpos : 0 < b + 1 := by omega
      have hale := Nat.le_of_dvd hapos hadvd
      have hble := Nat.le_of_dvd hbpos hbdvd
      -- r ≤ a + 1 ≤ r so a + 1 = r, same for b
      have ha1eq : a + 1 = r := by omega
      have hb1eq : b + 1 = r := by omega
      omega
    have hbad2 := card_linBadClasses_le_one_of_odd_prime hr2 3
    -- the union of bad classes is smaller than the r available classes
    have hunion : (((Finset.Icc 0 (r - 1)).filter fun n => r ∣ n + 1) ∪
        ((Finset.Icc 0 (r - 1)).filter fun n => r ∣ 2 * n + 3)).card ≤ 2 :=
      le_trans (Finset.card_union_le _ _) (by omega)
    have hall : (Finset.Icc 0 (r - 1)).card = r := by
      rw [Nat.card_Icc]
      omega
    have hexists : ∃ n ∈ (Finset.Icc 0 (r - 1)),
        n ∉ (((Finset.Icc 0 (r - 1)).filter fun n => r ∣ n + 1) ∪
          ((Finset.Icc 0 (r - 1)).filter fun n => r ∣ 2 * n + 3)) := by
      apply Finset.exists_mem_notMem_of_card_lt_card
      -- need: bad ∪ card < all card — the lemma wants s ⊆ t? use the direct counting
      rw [hall]
      omega
    obtain ⟨n, hnall, hnnot⟩ := hexists
    have hnbounds := Finset.mem_Icc.mp hnall
    refine ⟨n, by omega, ?_, ?_⟩
    · intro hdvd
      apply hnnot
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hnall, hdvd⟩)
    · intro hdvd
      apply hnnot
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hnall, hdvd⟩)

end PsiQ2
