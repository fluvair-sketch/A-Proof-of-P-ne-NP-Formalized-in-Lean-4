import OwnCubePressConclusion
import FourthResult

/-! Location of the shared two-bit question on the full original
arity board. It is already stored there, so its polynomial-time
readout and the cost of producing that board must be distinguished. -/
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
open Scope (marked reaches site)
open Scope.Arity (arity)
open PNP.PrefixLanguage (Live)

def query {n : ℕ} (room : 1<n) : Scope.Probe n :=
  ((⟨1,room⟩,true),(⟨0,by omega⟩,false),(⟨0,by omega⟩,false))

theorem where_at {n : ℕ} (room : 1<n) : site (query room)=4*n+7 := by
  simp only [site,Scope.index,Scope.digit,Scope.pack,Scope.invert,query]
  simp;omega

theorem sized (z : Bits) : 1<arity (send z) := by
  have amount : pinFirst.encode.length=14 := by decide
  rw [arity,send,List.length_append,amount];omega

theorem extension (z : Bits) :
    Scope.reaches (Scope.source (send z)) (query (sized z)) ↔ Live (send z) [false,true] := by
  have valid : 1<arity (send z) := sized z
  have two : [false,true].length≤(send z).length+1 := valid
  have decode : Scope.source (send z)=arena z := by
    rw [sent,Scope.decoded_input (legal_board z)]
  rw [decode]
  constructor
  · rintro ⟨a,ok,bits⟩
    have on : a 1=true := bits.1
    have off : a 0=false := bits.2.1
    let w := Assignment.ofFn ((send z).length+1) a
    have sat : CNF.eval w (arena z)=true := by
      rw [←CNF.evalTotal_get_internal]
      refine Eq.trans ?_ ok
      apply CNF.evalTotal_eq_of_agree_internal
      intro v hv l hl
      apply Assignment.ofFn_get
      rw [sent]
      exact Nat.lt_succ_of_le (((Clause.var_le_maxVar hl).trans
        (CNF.clause_maxVar_le_maxVar hv)).trans (CNF.maxVar_le_encode_length _))
    have good : send z∈ThreeSAT.Syntax.language := by
      rw [sent,ThreeSAT.Syntax.encode_mem_language_iff];exact legal_board _
    refine ⟨w,⟨⟨_,sent z,(Assignment.ofFn_length _ _).le,sat⟩,good⟩,
      Feasible.Pins.has_prefix a two ?_⟩
    intro i h
    have bound : i<2 := h
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact off
    exact on
  rintro ⟨w,⟨⟨φ,spelling,_,pass⟩,_⟩,tail,all⟩
  have same := CNF.encode_injective (spelling.symm.trans (sent z))
  subst φ
  refine ⟨Assignment.get w,?_,?_⟩
  · rw [CNF.evalTotal_get_internal];exact pass
  subst w
  exact ⟨rfl,rfl,rfl⟩

def address (v : Bits) := 4*Scope.readWidth v+7
def read (v : Bits) := Overall.observed v (address v) true
def board (z : Bits) := Scope.Arity.word (send z)

theorem reads (z : Bits) : read (board z) ↔ z∈SAT.language := by
  have e := Scope.Arity.task_data (send z) (query (sized z))
  rw [where_at,extension,Shared.truth] at e
  rw [read,board,address,Scope.Arity.known_width,e];simp

theorem fast : FPPred read := by
  have i : UnaryFn address := ((UnaryFn.const 4).mul Scope.read_fp).add (UnaryFn.const 7)
  refine (FPPred.getBit (Elevator.Middle.col_fp true) i).not.of_iff fun w => ?_
  simp [read,Overall.observed,Assignment.get]

theorem split_cost :
    (board∈FP ↔ Complexity.P=Complexity.NP) ∧
    ((∃ t∈Complexity.FP, ∀ z, t z=[decide (read (board z))]) ↔ Complexity.P=Complexity.NP) := by
  have high : Complexity.P=Complexity.NP → board∈FP := fun eq =>
    mem_FP_comp sender (Scope.Arity.cost.mpr eq)
  have hard (p : FPPred (fun z => read (board z))) : Complexity.P=Complexity.NP :=
    SAT.NPHard_language.P_eq_NP_of_mem_P ((p.of_iff reads).mem_P)
  refine ⟨⟨fun h => hard (fast.comp h),high⟩,⟨?_,fun eq => ?_⟩⟩
  · rintro ⟨t,fp,e⟩
    apply hard
    exact ⟨fun z => decide (read (board z)),mem_FP_of_eq fp e,fun _ => decide_eq_true_iff.symm⟩
  obtain ⟨b,fp,law⟩ := fast.comp (high eq)
  refine ⟨_,fp,fun z => ?_⟩
  exact congrArg (fun a => [a]) (Bool.eq_iff_iff.mpr ((law z).symm.trans decide_eq_true_iff.symm))

end Shared.Stored

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Stored.where_at
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Stored.extension
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Stored.reads
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Stored.fast
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Stored.split_cost
