import OwnCubePressChanges

/-! Changing the same set of pinned signs changes exactly the
same positions in the actual transmitted comparison. This remains
true after the Tseitin counters, unary shift and pairing. -/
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
open Feasible.Pins (atIndex)
open VerifierLift.Binary (signal raw)

def packet (i k : ℕ) (b : Bool) : Bits :=
  CNF.encode [[Lit.negVar 1,⟨b,i+2⟩,Lit.pos (k+1)],
    [Lit.negVar (k+1),⟨b,i+2⟩,⟨b,i+2⟩]]

theorem packet_delta (i k : ℕ) {a b c d : Bool} (h : a=b ↔ c=d) :
    Delta (packet i k a) (packet i k b) (packet i k c) (packet i k d) := by
  simp only [packet,CNF.encode_cons,CNF.encode_nil,Clause.encode_cons,Clause.encode_nil]
  have changing := (Delta.signed (i:=i+2) h).dup
  repeat' first | apply Delta.refl | exact changing | apply Delta.join

def frame (k : ℕ) (js : List ℕ) (w : Bits) :=
  ((initial k (js.map (atIndex w))).mapVar (·+1)).encode

theorem frame_cons (k i : ℕ) (js : List ℕ) (w : Bits) :
    frame k (i::js) w=packet i k (Assignment.get w i)++frame (k+1) js w := by
  rw [frame,List.map_cons,atIndex,Elevator.Middle.clause,start]
  let v := Assignment.get w i
  let t := (initial (k+1) (js.map (atIndex w))).mapVar (·+1)
  let f : CNF := [[Lit.negVar 1,⟨v,i+2⟩,Lit.pos (k+1)],
    [Lit.negVar (k+1),⟨v,i+2⟩,⟨v,i+2⟩]]
  exact CNF.encode_append f t

theorem frame_delta (k : ℕ) (js : List ℕ) {a b c d : Bits}
    (bits : ∀ i∈js, Assignment.get a i=Assignment.get b i ↔
      Assignment.get c i=Assignment.get d i) :
    Delta (frame k js a) (frame k js b) (frame k js c) (frame k js d) := by
  induction js generalizing k with
  | nil => exact .empty
  | cons i js ih =>
    simp only [frame_cons]
    exact (packet_delta i k (bits i (List.mem_cons_self ..))).join
      (ih (k+1) (fun j h => bits j (List.mem_cons_of_mem _ h)))

variable {E : ℕ} {x y z t : Input E}

def same_change (x y z t : Input E) := ∀ i, x i=y i ↔ z i=t i

theorem delta_front (h : same_change x y z t) :
    Delta (frontWord x) (frontWord y) (frontWord z) (frontWord t) := by
  have representation (v : Input E) : frontWord v=doubleBits
      (pinFirst.encode++frame (offset E) (List.range E) (List.ofFn v)) := by
    simp only [frontWord,front,left,units,Feasible.Pins.extra,List.length_ofFn,frame]
  rw [representation,representation,representation,representation]
  apply Delta.dup
  apply Delta.join (Delta.refl _)
  apply frame_delta
  intro i hi
  have bound := List.mem_range.mp hi
  have eval (a : Input E) : Assignment.get (List.ofFn a) i=a ⟨i,bound⟩ := by
    have l : i<(List.ofFn a).length := by simpa using bound
    simp only [Assignment.get,List.getElem?_eq_getElem l,List.getElem_ofFn,Option.getD_some]
  simp only [eval]
  exact h _

theorem delta_signal (h : same_change x y z t) (c : Input E) (d : ℕ)
    (same : signal (question x c) d=signal (question y c) d) :
    signal (question z c) d=signal (question t c) d := by
  have relation : Delta (raw (question x c)) (raw (question y c))
      (raw (question z c)) (raw (question t c)) := by
    rw [pair_shape,pair_shape,pair_shape,pair_shape]
    exact (delta_front h).join (Delta.refl _)
  simp only [signal,VerifierLift.Binary.clock,PNP.TriangleSimulation.radius,same_size] at same ⊢
  exact relation.carry _ same
end Shared.Binary

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.packet_delta
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.delta_front
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.delta_signal
