import OwnCubePressPins

/-! The two fixed-length blocks survive the real unary variable
encoding, exact-3 guard conversion, variable shift, pairing and
the common two-bit request. No visible part of the formula is
dropped before computing the level-two signature. -/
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
open PNP.TriangleSimulation (signature)
open LivePairs (Query)
open VerifierLift.Binary (raw)
variable {E : ℕ}

theorem shifted {φ : CNF} (h : φ.Is3CNF) :
    (φ.mapVar (·+1)).encode.length=φ.encode.length+6*φ.length := by
  induction φ with
  | nil => rfl
  | cons c t ih =>
    obtain ⟨l,v⟩ := CNF.is3CNF_cons.mp h
    obtain ⟨a,b,d,rfl⟩ := Fan.triple l
    change (CNF.encode (Clause.mapVar (·+1) [a,b,d]::CNF.mapVar (·+1) t)).length=_
    rw [CNF.encode_cons,List.length_append,ih v,CNF.encode_cons,List.length_append]
    simp only [List.length_append,List.length_nil,Clause.length_encode,Clause.mapVar,List.map_cons,List.map_nil,
      Lit.mapVar,List.foldr_cons,List.foldr_nil,List.length_cons,Lit.encodeRaw_length]
    omega

theorem size_part {φ : CNF} (ok : φ.Is3CNF) (k : ℕ) :
    (Fan.part k φ).length=2*φ.length+1 := by
  induction φ generalizing k with
  | nil => rw [Fan.part_nil];rfl
  | cons c t ih =>
    obtain ⟨l,v⟩ := CNF.is3CNF_cons.mp ok
    obtain ⟨a,b,d,rfl⟩ := Fan.triple l
    rw [Fan.part_cons,List.length_cons,List.length_cons,ih v,List.length_cons]
    omega

theorem cost (x y : Input E) :
    (send (code x y)).length=pinFirst.encode.length+
      ((puzzle x y).encode.length+14+(2*E)*(18+4*offset E)+2*(2*E)^2 + 6*(2*(2*E)+1)) := by
  have cnt : (puzzle x y).length=2*E := by rw [puzzle,List.length_append,size,size,two_mul]
  rw [send,code,Fan.formula_word (legal x y),CodeWindows.shift_formula,List.length_append]
  have true3 : (Fan.part (Guard.counter (puzzle x y)) (puzzle x y)).Is3CNF :=
    Guard.legal _
  rw [shifted true3,Fan.split_size (legal x y),size_part (legal x y),counter,cnt]

theorem equal_length (x y z t : Input E) :
    (send (code x y)).length=(send (code z t)).length := by
  rw [cost,cost,puzzle,puzzle,CNF.encode_append,CNF.encode_append,
    List.length_append,List.length_append,len x z,len y t]

def front (x : Input E) := pinFirst.encode++((left x).mapVar (·+1)).encode
def back (y : Input E) := ((right y).mapVar (·+1)).encode
def frontWord (x : Input E) := doubleBits (front x)
def backWord (y : Input E) := doubleBits (back y)++[false,true,false,true]
def question (x y : Input E) : Query := (send (code x y),[false,true])

theorem pair_shape (x y : Input E) : raw (question x y)=frontWord x++backWord y := by
  have e : send (code x y)=front x++back y := sections x y
  simp [raw,question,e,frontWord,backWord,pair,delimit,doubleBits,List.append_assoc]

theorem row_size (x z : Input E) : (frontWord x).length=(frontWord z).length := by
  have h := equal_length x x z x
  rw [show send (code x x)=front x++back x from sections x x,
    show send (code z x)=front z++back x from sections z x,List.length_append,
    List.length_append] at h
  rw [frontWord,frontWord,doubleBits_length,doubleBits_length,Nat.add_right_cancel h]

theorem col_size (y z : Input E) : (backWord y).length=(backWord z).length := by
  have h := equal_length y y y z
  rw [show send (code y y)=front y++back y from sections y y,
    show send (code y z)=front y++back z from sections y z,List.length_append,
    List.length_append] at h
  simp [backWord,Nat.add_left_cancel h]

theorem head (x z y : Input E) :
    VerifierLift.Binary.first (question x y)=VerifierLift.Binary.first (question z y) := by
  rw [VerifierLift.Binary.first,VerifierLift.Binary.first,pair_shape,pair_shape]
  rfl

theorem two (large : 3≤E) :
    ∃ x y : Input E, x≠y ∧ ∀ j, Shared.view 2 (code x j)=Shared.view 2 (code y j) := by
  have enough : 4<Fintype.card (Input E) := by
    simp only [Input,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact (by decide : 4<2^3).trans_le (Nat.pow_le_pow_right (by decide) large)
  exact collision question frontWord backWord pair_shape row_size col_size enough head
    (fun _ => false)

end Shared.Binary

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.equal_length
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.pair_shape
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.two
