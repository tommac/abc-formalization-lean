import SUnitData

/-! ### Certificate shard `role(2) = 3` for `S = [2, 3, 5, 7]` (generated) -/

namespace ABC.SUnit

def cert2357_3 : ℕ → ℕ → ℕ → Cert
  | 0, 0, 0 => .order
  | 0, 0, 1 => .order
  | 0, 0, 2 => .order
  | 0, 0, 3 => .order
  | 0, 1, 0 => .order
  | 0, 1, 1 => .order
  | 0, 1, 2 => (.refute 2)
  | 0, 1, 3 => .order
  | 0, 2, 0 => .order
  | 0, 2, 1 => (.refute 2)
  | 0, 2, 2 => .order
  | 0, 2, 3 => .order
  | 0, 3, 0 => .order
  | 0, 3, 1 => .order
  | 0, 3, 2 => .order
  | 0, 3, 3 => .order
  | 1, 0, 0 => .order
  | 1, 0, 1 => .order
  | 1, 0, 2 => (.refute 2)
  | 1, 0, 3 => .order
  | 1, 1, 0 => .order
  | 1, 1, 1 => .order
  | 1, 1, 2 => (.refute 2)
  | 1, 1, 3 => .order
  | 1, 2, 0 => (.refute 2)
  | 1, 2, 1 => (.refute 2)
  | 1, 2, 2 => (.refute 2)
  | 1, 2, 3 => (.refute 2)
  | 1, 3, 0 => .order
  | 1, 3, 1 => .order
  | 1, 3, 2 => (.refute 2)
  | 1, 3, 3 => .order
  | 2, 0, 0 => .order
  | 2, 0, 1 => (.refute 2)
  | 2, 0, 2 => .order
  | 2, 0, 3 => .order
  | 2, 1, 0 => (.refute 2)
  | 2, 1, 1 => (.refute 2)
  | 2, 1, 2 => (.refute 2)
  | 2, 1, 3 => (.refute 2)
  | 2, 2, 0 => .order
  | 2, 2, 1 => (.refute 2)
  | 2, 2, 2 => .order
  | 2, 2, 3 => .order
  | 2, 3, 0 => .order
  | 2, 3, 1 => (.refute 2)
  | 2, 3, 2 => .order
  | 2, 3, 3 => .order
  | 3, 0, 0 => .order
  | 3, 0, 1 => .order
  | 3, 0, 2 => .order
  | 3, 0, 3 => .order
  | 3, 1, 0 => .order
  | 3, 1, 1 => .order
  | 3, 1, 2 => (.refute 2)
  | 3, 1, 3 => .order
  | 3, 2, 0 => .order
  | 3, 2, 1 => (.refute 2)
  | 3, 2, 2 => .order
  | 3, 2, 3 => .order
  | 3, 3, 0 => .order
  | 3, 3, 1 => .order
  | 3, 3, 2 => .order
  | 3, 3, 3 => .leaf
  | _, _, _ => .leaf

set_option maxHeartbeats 4000000 in
theorem S2357_check_3 : ∀ y < 4, ∀ z < 4, ∀ w < 4,
    check [2, 3, 5, 7] [3, y, z, w] S2357SolsLE 55 (rootCs [3, y, z, w])
      (cert2357_3 y z w) = true := by
  decide +kernel

end ABC.SUnit
