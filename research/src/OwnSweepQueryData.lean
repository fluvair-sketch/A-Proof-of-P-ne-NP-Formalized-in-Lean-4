import OwnContest

/-! An extra witness chooses a queried omission. The original code
has its own exact budget, independent of this witness. -/
namespace CoastlineQ.Own.Sweep
open Complexity
open KnotRoundTrip.Next
open Coast.Native (Bits)
noncomputable section

def job (R : Bits → Prop) (F : Bits → Bits) (B : ℕ) (p : Bits) :=
  p∈Shore.dom ∧ ∃ c : Bits, c.length≤B ∧ Contest.passes p c ∧
    ∃ r : Bits, r.length≤8*(p.length+1) ∧ R (pair p r) ∧ Select.absent c (F (pair p r))

end
end CoastlineQ.Own.Sweep
