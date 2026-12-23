import FWLoopEnd

/-! A pinned test and an inclusion comparison restricted to rows
    already accepted by the reference word on the same page. -/
namespace FinalWeave.AfterImprove
open Complexity KnotRoundTrip.Next Coast.Native
open Feedback.Native (demand)

def shared (p c d e : Bits) :=
  ∀ j : Bits, j.length=Shore.width p → demand p c j → demand p d j → demand p e j

def best (p c r e : Bits) :=
  e.length≤p.length^3 ∧ demand p e r ∧
  ∀ u : Bits, u.length≤p.length^3 → demand p u r → shared p c e u → shared p c u e

def input (p c d r : Bits) := Complexity.pair (Complexity.pair (Complexity.pair p c) d) r

end FinalWeave.AfterImprove
