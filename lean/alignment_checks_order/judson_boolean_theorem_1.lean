import Mathlib

-- Judson T1: the least upper bound of a subset, if it exists, is unique.
theorem check_uniq {α : Type} [PartialOrder α] {s : Set α} {a b : α}
    (ha : IsLUB s a) (hb : IsLUB s b) : a = b := by exact?
