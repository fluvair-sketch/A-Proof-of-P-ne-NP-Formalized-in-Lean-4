import ThirdSplit

/-! The address length is now allowed to vary at fixed total length.
The last tautology loses h unary positions. This releases 4h public
bits. No part of the input is hidden from the machine. -/
namespace Elevator.Third.Wide
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section

def pad (f : CNF) := Static.pad (Tail.π0 f).encode.length 2
def form (f : CNF) (h : ℕ) := Tail.π0 f ++ [Tail.taut (pad f-h)]
def word (f : CNF) (h : ℕ) := pair (form f h).encode (List.replicate (2+4*h) true)
def port (f : CNF) := (Tail.base f).length-31
def anyAddress (y : Bits) := ∃ a, Static.valid y a
def allAddresses (y : Bits) := ∀ a : Bits, a.length=(pairSnd y).length → Static.valid y a

theorem original (f : CNF) : word f 0=Tail.base f := by
  rw [word,form,Nat.sub_zero,pad]
  change pair (Tail.π0 f ++ Static.finish 2 (Tail.π0 f).encode.length).encode [true,true] =
    pair (Static.formula (Screen.source true f) 2).encode [true,true]
  rw [Static.formula,Tail.π0]

theorem pad_room (f : CNF) : 13≤pad f := by
  let m := (Tail.π0 f).encode.length
  have pos : 30≤Static.target m 2 := by unfold Static.target;omega
  have big := Nat.lt_size_self (Static.target m 2)
  change 13≤Static.pad m 2
  rw [Static.pad,Nat.pow_succ]
  omega

theorem length (f : CNF) {h : ℕ} (le : h≤pad f) :
    (word f h).length=(Tail.base f).length := by
  rw [←original,word,word,pair_length,pair_length,form,form,CNF.encode_append,CNF.encode_append,
      List.length_append,List.length_append,Tail.spell,Tail.spell]
  simp only [List.length_append,Tail.tag_length,List.length_cons,List.length_replicate]
  omega

theorem width (f : CNF) (h : ℕ) : (pairSnd (word f h)).length=2+4*h := by
  rw [word,pairSnd_pair,List.length_replicate]

end
end Elevator.Third.Wide
#print axioms Elevator.Third.Wide.length
