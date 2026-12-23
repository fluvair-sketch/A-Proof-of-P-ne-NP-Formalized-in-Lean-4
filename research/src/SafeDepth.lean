import Std

/-! Sufficient submask exclusions for the eight doubled prefix records. -/
namespace BarrierRoundTrip.Mixed

def SafeDepth (b v d : Nat) :=
  d % 2 = v % 2 ∧
  ∀ t : Nat, 1 ≤ t → t ≤ 8 →
  ∀ k : Nat, k < d → k % 2048 = v % 2048 →
  ∀ r : Nat, (r = 2*(b+8*d) ∨ r = (2*(b+8*d))^2) →
  ∀ s : Nat, s + k + (b + 8*d) = r/2 + t*(d+1) → (s &&& r) ≠ s

end BarrierRoundTrip.Mixed
