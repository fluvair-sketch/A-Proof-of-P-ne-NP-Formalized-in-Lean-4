import Std

/-! Ordinary deterministic decision trees. Depth charges one Boolean
table query per internal node and takes the worse of the two branches. -/
namespace BarrierRoundTrip.Raw

inductive Tree (X : Type) where
  | leaf (b : Bool)
  | ask (x : X) (next : Bool → Tree X)

namespace Tree
variable {X : Type}

def run (R : Tree X) (t : X → Bool) : Bool :=
  match R with
  | .leaf b => b
  | .ask x next => (next (t x)).run t

def depth : Tree X → Nat
  | .leaf _ => 0
  | .ask _ next => max (next false).depth (next true).depth + 1

theorem next_le (x : X) (next : Bool → Tree X) (b : Bool) :
    (next b).depth + 1 ≤ (ask x next).depth := by
  rw [depth]
  cases b
  · exact Nat.succ_le_succ (Nat.le_max_left _ _)
  · exact Nat.succ_le_succ (Nat.le_max_right _ _)

end Tree
end BarrierRoundTrip.Raw
