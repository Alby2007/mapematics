import Mathlib

set_option maxHeartbeats 800000 in
theorem check_transfer_t21 : ∀ {S : Type v} {T : Type w} [inst : CommRing T] [inst_1 : CommRing S] [inst_2 : IsDomain S] [inst_3 : Algebra T S]
  (r : T), (minpoly - Polynomial.C r).aroots S = {(algebraMap T S) r} := by
  exact?
