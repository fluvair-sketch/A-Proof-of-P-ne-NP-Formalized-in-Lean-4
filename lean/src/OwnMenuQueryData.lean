import OwnContest

/-! A single raw code handles all original KEEP rows and all
selected pairs of additional queries. The index is encoded in unary
by a string of zeros, independently of any universal row contents. -/
namespace CoastlineQ.Own.Menu
open Complexity
open KnotRoundTrip.Next
open Coast.Native (Bits)
noncomputable section

def trial (U : Bits → Bits) (F : Bool → Bits → Bits) (p c : Bits) :=
  ∀ i : ℕ, (U p)[i]?.getD false=true →
    Select.absent c (F false (pair p (List.replicate i false))) ∨
    Select.absent c (F true (pair p (List.replicate i false)))

def job (U : Bits → Bits) (F : Bool → Bits → Bits) (B : ℕ) (p : Bits) :=
  p∈Shore.dom ∧ ∃ c : Bits, c.length≤B ∧ Contest.passes p c ∧ trial U F p c

end
end CoastlineQ.Own.Menu
