import OwnCubePressCofinal
import QuadReverse

/-! A genuine long common region of the same marked input. Vary
the first u values of each 3u-bit assignment. The last 2u row
constraints are fixed and are already present in the formula.
No extra blank symbols or oracle answers are appended. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

namespace Shared.Binary
namespace Cut
open VerifierLift.Binary (raw)
open Pairs (extend)
variable {u : ℕ}

theorem amount (i k : ℕ) (b : Bool) : 4*k≤(packet i k b).length := by
  simp only [packet,CNF.encode_cons,CNF.encode_nil,List.length_append,Clause.length_encode,
    List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length,List.length_cons,List.length_nil,
    Lit.negVar,Lit.pos]
  omega

theorem block_size (k : ℕ) (js : List ℕ) (w : Bits) :
    js.length*(4*k)≤(frame k js w).length := by
  induction js generalizing k with
  | nil => simp
  | cons i js ih =>
    rw [frame_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (amount _ _ _) ((Nat.mul_le_mul_left _ (by omega : 4*k≤4*(k+1))).trans
      (ih (k+1)))

theorem concat (i : ℕ) (js ks : List ℕ) (w : Bits) :
    frame i (js++ks) w=frame i js w++frame (i+js.length) ks w := by
  induction js generalizing i with
  | nil => rfl
  | cons j js ih =>
    rw [List.cons_append,frame_cons,frame_cons,ih,List.append_assoc,List.length_cons,
      show i+1+js.length=i+(js.length+1) by omega]

theorem unchanged (i : ℕ) (js : List ℕ) {v w : Bits}
    (same : ∀ n∈js, Assignment.get v n=Assignment.get w n) :
    frame i js v=frame i js w := by
  induction js generalizing i with
  | nil => rfl
  | cons j js ih =>
    rw [frame_cons,frame_cons,same j (by simp),ih _ (fun n h => same n (by simp [h]))]

def grow (x : Input u) := Pairs.extend (3*u) x
def prefixPart (u : ℕ) := (List.range (3*u)).take u
def suffixPart (u : ℕ) := (List.range (3*u)).drop u
def beginning (x : Input u) := doubleBits (pinFirst.encode++
    frame (offset (3*u)) (prefixPart u) (List.ofFn (grow x)))
def middle (u : ℕ) := doubleBits (frame (offset (3*u)+u) (suffixPart u)
    (List.ofFn (base (3*u))))
def endPart (y : Input u) := backWord (grow y)
def input (x y : Input u) := request (code (grow x) (grow y))

theorem inside (w : Input (3*u)) {i : ℕ} (bound : i<3*u) :
    Assignment.get (List.ofFn w) i=w ⟨i,bound⟩ := by
  have l : i<(List.ofFn w).length := by simpa using bound
  simp only [Assignment.get,List.getElem?_eq_getElem l,List.getElem_ofFn,Option.getD_some]

theorem segment (x : Input u) : frontWord (grow x)=beginning x++middle u := by
  have fixed (i) (mem : i∈suffixPart u) :
      Assignment.get (List.ofFn (grow x)) i=Assignment.get (List.ofFn (base (3*u))) i := by
    obtain ⟨j,h,eq⟩ := List.mem_iff_getElem.mp mem
    unfold suffixPart at eq h
    rw [List.getElem_drop,List.getElem_range] at eq
    rw [List.length_drop,List.length_range] at h
    have bound : i<3*u := by omega
    rw [inside _ bound,inside _ bound,grow,Pairs.extend,base]
    exact dif_neg (by dsimp;omega)
  have q : List.range (3*u)=prefixPart u++suffixPart u := (List.take_append_drop ..).symm
  have length : (prefixPart u).length=u := by
    rw [prefixPart,List.length_take,List.length_range,min_eq_left (by omega)]
  have cut := concat (offset (3*u)) (prefixPart u) (suffixPart u) (List.ofFn (grow x))
  rw [←q,length,unchanged _ _ fixed] at cut
  have repr : frontWord (grow x)=doubleBits (pinFirst.encode++
      frame (offset (3*u)) (List.range (3*u)) (List.ofFn (grow x))) := by
    simp only [frontWord,front,left,units,Feasible.Pins.extra,List.length_ofFn,frame]
  rw [repr,cut,←List.append_assoc,beginning,middle]
  exact List.flatMap_append

theorem length (u : ℕ) : 864*u^3≤(middle u).length := by
  unfold middle
  rw [doubleBits_length]
  refine le_trans ?_ (Nat.mul_le_mul_left 2 (block_size _ _ _))
  rw [suffixPart,List.length_drop,List.length_range,show 3*u-u=2*u by omega,fresh_start]
  nlinarith [Nat.zero_le (u^2)]

theorem real (x y : Input u) :
    input x y=beginning x++(middle u++endPart y) := by
  change raw (question (grow x) (grow y))=_
  rw [pair_shape,segment,List.append_assoc];rfl
end Cut
end Shared.Binary

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.Cut.segment
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.Cut.length
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.Cut.real
