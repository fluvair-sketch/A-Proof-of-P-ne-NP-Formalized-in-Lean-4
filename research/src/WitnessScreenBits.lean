import WitnessScreenLength
import InformationCut

/-! The sole changed selector has two literal occurrences. Each
sign is doubled by the formula code and doubled again by pairing.
Coordinates count from 1, following the actual tape marker. -/
namespace Elevator.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open PNP.TriangleSimulation (symbolAt)
open scoped Classical
noncomputable section

def firstSix : CNF := Pinned.units ++
  [[Lit.pos 6,Lit.negVar 11,Lit.negVar 11],[Lit.pos 6,Lit.negVar 12,Lit.negVar 12],
    [Lit.pos 6,Lit.pos 13,Lit.pos 13]]
def begin := doubleBits (firstSix.encode ++ Clause.encode [Lit.pos 6])
def gap := doubleBits (List.replicate 26 true ++ [false,true])
def restCode (φ : CNF) := gap ++ doubleBits [true,false] ++ pair (tail φ).encode [true,true]
def sign (b : Bool) := List.replicate 4 b

theorem size : begin.length=632 ∧ gap.length=56 := by
  simp only [begin,gap,firstSix,Pinned.units,Lift.unitClause,List.cons_append,List.nil_append,
    doubleBits_length,CNF.length_encode,Clause.length_encode,List.foldr_cons,List.foldr_nil,
    Lit.encodeRaw_length,List.length_append,List.length_cons,List.length_nil,Lit.pos,Lit.negVar,
    List.length_replicate]
  decide

theorem header (b : Bool) :
    (front b).encode=(firstSix.encode++Clause.encode [Lit.pos 6])++
      ([b,b]++(List.replicate 26 true++[false,true])++
       ([b,b]++(List.replicate 26 true++[false,true])++[true,false])) := by
  change (CNF.encode (firstSix++[[Lit.pos 6,⟨b,13⟩,⟨b,13⟩]]))=_
  simp only [CNF.encode_append,CNF.encode_cons,CNF.encode_nil,Clause.encode_cons',
    Clause.encode_nil,List.append_assoc,List.append_nil]

theorem block (b : Bool) (φ : CNF) :
    board b φ = begin ++ (sign b ++ (gap ++ (sign b ++ restCode φ))) := by
  have pairFrame : board b φ=doubleBits (front b).encode ++ pair (tail φ).encode [true,true] := by
    rw [board,Static.pack,fixed,CNF.encode_append]
    simp only [pair,delimit,doubleBits,List.flatMap_append,List.append_assoc]
    rfl
  have db (p q : Bits) : doubleBits (p++q)=doubleBits p++doubleBits q := by
    simp only [doubleBits,List.flatMap_append]
  rw [pairFrame,header]
  simp only [db,List.append_assoc,begin,gap,restCode]
  rfl

def diff (x y : Bits) (j : ℕ) := x[j]? ≠ y[j]?
theorem equal_prefix (a x y : Bits) (j : ℕ) :
    diff (a++x) (a++y) j ↔ a.length≤j ∧ diff x y (j-a.length) := by
  unfold diff
  by_cases t : j<a.length
  · rw [List.getElem?_append_left t,List.getElem?_append_left t]
    simp [Nat.not_le.mpr t]
  · rw [List.getElem?_append_right (le_of_not_gt t),List.getElem?_append_right (le_of_not_gt t),
      and_iff_right (le_of_not_gt t)]

theorem changed (x y : Bits) (j : ℕ) :
    diff (sign false++x) (sign true++y) j ↔ j<4 ∨ diff x y (j-4) := by
  by_cases t : j<4
  · rcases (show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega) with rfl|rfl|rfl|rfl <;>
      exact iff_of_true (by change some false ≠ some true;decide) (Or.inl t)
  · rw [or_iff_right t,diff,List.getElem?_append_right (show (sign false).length ≤ j by
      simp [sign];omega),List.getElem?_append_right (show (sign true).length ≤ j by simp [sign];omega)]
    rfl

def zone (p : ℤ) := (633≤p ∧ p≤636) ∨ (693≤p ∧ p≤696)
theorem coordinates (φ : CNF) (j : ℕ) :
    diff (board false φ) (board true φ) j ↔ zone (Int.ofNat (j+1)) := by
  rw [block,block,equal_prefix,changed,equal_prefix,changed,size.1,size.2]
  have no : ¬diff (restCode φ) (restCode φ) (j-632-4-56-4) := fun a => a rfl
  rw [or_iff_left no]
  rw [show Int.ofNat (j+1)=(j:ℤ)+1 by rfl]
  unfold zone
  omega

theorem place (x y : Bits) (h : ∀ j, diff x y j ↔ zone (Int.ofNat (j+1))) (p : ℤ) :
    symbolAt x p≠symbolAt y p ↔ zone p := by
  cases p with
  | negSucc m =>
    have e : Int.negSucc m<0 := Int.negSucc_lt_zero _
    exact iff_of_false (fun f => f rfl) (by unfold zone;omega)
  | ofNat j =>
    cases j with
    | zero => exact iff_of_false (fun f => f rfl) (by unfold zone;decide)
    | succ j =>
      rw [←h,diff,symbolAt,symbolAt]
      generalize x[j]? = p
      generalize y[j]? = q
      revert p q
      decide

theorem actual (φ : CNF) (p : ℤ) :
    symbolAt (board false φ) p≠symbolAt (board true φ) p ↔ zone p :=
  place _ _ (coordinates φ) p

end
end Elevator.Screen
#print axioms Elevator.Screen.block
#print axioms Elevator.Screen.actual
