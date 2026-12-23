import OwnCubePressPublicSlot

/-! The guarded comparison previously priced on Press.middle
also exposes its free control through a single triple with three
repetitions of the original address. The address is recoverable
from the given request, without the archived code. -/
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

namespace Shared.Stored
open Scope.Arity (arity)
variable {p : Bits} {n : ℕ} (P : Pairs p n) (z : Bits)

def repeated {n k : ℕ} (room : k<n) : Scope.Probe n :=
  ((⟨k,room⟩,true),(⟨k,room⟩,true),(⟨k,room⟩,true))

def slot (n k : ℕ) := 2*((2*k+1)+2*n*(2*k+2*n*(2*k+1)))+1

theorem repeat_at {n k : ℕ} (room : k<n) : Scope.site (repeated room)=slot n k := by
  simp [Scope.site,Scope.index,Scope.pack,Scope.digit,Scope.invert,repeated,slot]

theorem free_control (room : Switch.key p n<arity (Switch.encode P z)) :
    Scope.reaches (Scope.source (Switch.encode P z)) (repeated room) ↔ z∈SAT.language := by
  have back : Scope.source (Switch.encode P z)=Switch.board P (Switch.target z) := by
    rw [Switch.printed,Scope.decoded_input (Switch.legal P _)]
  rw [back]
  constructor
  · rintro ⟨a,yes,pin⟩
    have on : a (Switch.key p n)=true := pin.1
    rw [Switch.board,Pinned.eval_append,Bool.and_eq_true,TapeCuts.eval_shift] at yes
    apply (Switch.canonical z).2.mpr
    rw [←Guard.gate]
    let c := Guard.out (Switch.target z)
    let g := TapeCuts.skip (Switch.key p n) a
    have sat : CNF.evalTotal g c=true := yes.2
    have bit : g 0=true := by simpa [g,TapeCuts.skip] using on
    let v := Assignment.ofFn (c.encode.length+1) g
    refine ⟨v,⟨⟨c,rfl,(Assignment.ofFn_length _ _).le,?_⟩,
      (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (Guard.legal _)⟩,?_⟩
    · rw [←CNF.evalTotal_get_internal]
      exact (Scope.standard c (Assignment.get v) g (fun i h => Assignment.ofFn_get _ h)).trans sat
    exact (Assignment.ofFn_get g (Nat.succ_pos c.encode.length)).trans bit
  intro yes
  let x : Input n := fun _ => false
  obtain ⟨w,⟨⟨φ,enc,_,accepted⟩,_⟩,tail,written⟩ := (true_control P z x x).mpr yes
  have same := CNF.encode_injective (enc.symm.trans (Switch.printed P z))
  subst φ
  have hit : Assignment.get w (Switch.key p n)=true := by
    subst w
    rw [List.append_assoc,queryWord,←Switch.at_cut,List.drop_left' (Switch.full_size P x x)]
    rfl
  exact ⟨Assignment.get w,by rw [CNF.evalTotal_get_internal];exact accepted,hit,hit,hit⟩

def queryGate (m request : Bits) :=
  Overall.observed m (slot (Scope.readWidth m) request.length) true

theorem marked (x y : Input n) :
    queryGate (middle P z) (queryWord P x y) ↔ z∈SAT.language := by
  have room : Switch.key p n<arity (Switch.encode P z) := by
    rw [arity,Switch.printed]
    exact Nat.lt_succ_of_le (Switch.enough ..)
  rw [queryGate,middle,Scope.Arity.known_width,queryWord,Switch.full_size,
    ←repeat_at room,Scope.Arity.task_data,free_control P z room]

theorem public_bit : FPPred (fun w => queryGate (pairFst w) (pairSnd w)) := by
  have n := (UnaryFn.const 2).mul (Scope.read_fp.comp pairFst_mem_FP)
  have k := (UnaryFn.const 2).mul (UnaryFn.length pairSnd_mem_FP)
  have b := k.add (UnaryFn.const 1)
  exact Scope.lost pairFst_mem_FP (((UnaryFn.const 2).mul
    (b.add (n.mul (k.add (n.mul b))))).add (UnaryFn.const 1))

end Shared.Stored

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Stored.free_control
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Stored.marked
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Stored.public_bit
