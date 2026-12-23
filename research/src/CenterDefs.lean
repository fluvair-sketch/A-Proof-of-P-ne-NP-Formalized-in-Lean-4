import FiberPrice

/-! A single gate can read a complete middle word and an address.
The set of future boards is a relation on this middle board only. -/
namespace KnotRoundTrip.Next.Center
open Complexity BarrierRoundTrip
open Stars (W)
open Thread (best)
open scoped Classical
noncomputable section

def legal (R : Language) (m x : W) := pair m x∈R
def covers (R : Language) (m a : W) := ∃ x, legal R m x ∧ best x a
def issued (R : Language) : W → W → Bool := fun m a => decide (covers R m a)

end
end KnotRoundTrip.Next.Center
