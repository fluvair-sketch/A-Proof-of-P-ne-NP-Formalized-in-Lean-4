import OwnCubePressHit

/-! A single board with four length-two prefixes. 00 is always
live. 01 is live exactly on the arbitrary SAT input. 10 and
11 are dead. The pair reduction and the SAT switch are uniform. -/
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

namespace Shared
open PNP.Transfer (Reader)
open PNP.Weaving (Batch Active ExactHit response)
open _root_.Weave.Anchored (Rows Accepts)

def pinFirst : CNF := [[⟨false,0⟩,⟨false,0⟩,⟨false,0⟩]]
def arena (z : Bits) := pinFirst ++ (Guard.out (Switch.target z)).mapVar (·+1)
def send (z : Bits) := pinFirst.encode ++ CodeWindows.shift 1 (Guard.word z)

theorem legal_board (z : Bits) : (arena z).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with old|new
  · obtain rfl := List.mem_singleton.mp old;rfl
  obtain ⟨c,mem,rfl⟩ := List.mem_map.mp new
  change (Clause.mapVar _ c).length=3
  rw [Clause.mapVar,List.length_map]
  exact Guard.legal _ _ mem

theorem sent (z : Bits) : send z=(arena z).encode := by
  rw [send,arena,CNF.encode_append,Guard.exact (Lift.canonical z).choose_spec.1,
    CodeWindows.shift_formula];rfl

theorem sender : send∈FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP _) (CodeWindows.shift_fp (UnaryFn.const _) Guard.word_fp)

theorem eval (z : Bits) (a : Bool) (w : Bits) :
    CNF.eval (a::w) (arena z)=true ↔ a=false ∧ CNF.eval w (Guard.out (Switch.target z))=true := by
  rw [arena,CNF.eval_append,Bool.and_eq_true,Switch.skip]
  have pin : CNF.eval (a::w) pinFirst=true ↔ a=false := by
    cases a <;> simp [pinFirst,CNF.eval,Clause.eval,Lit.eval,Assignment.get]
  rw [pin];rfl

theorem truth (z : Bits) (a b : Bool) :
    Live (send z) [a,b] ↔ a=false ∧ (b=false ∨ z∈SAT.language) := by
  rw [sent]
  constructor
  · rintro ⟨w,⟨⟨φ,h,_,yes⟩,_⟩,tail,eq⟩
    have same := CNF.encode_injective h
    subst φ;subst w
    have ok := (eval z a (b::tail)).mp yes
    refine ⟨ok.1,?_⟩
    cases b
    · exact .inl rfl
    exact .inr ((Switch.canonical z).2.mpr
      ((Switch.activated _).mp ⟨true::tail,ok.2,rfl⟩))
  rintro ⟨rfl,good⟩
  have size : [false,b].length≤(arena z).encode.length+1 := by
    rw [arena,CNF.encode_append,List.length_append]
    have n : 1≤pinFirst.encode.length := by decide
    simp only [List.length_cons,List.length_nil]
    omega
  have extra : ∃ w, CNF.eval (b::w) (Guard.out (Switch.target z))=true := by
    cases b
    · exact ⟨[],(CNF.eval_append_replicate_false [] 1 _).trans (Guard.empty_eval _
        (Switch.canonical z).1 _)⟩
    have yes := good.resolve_left (by decide)
    obtain ⟨w,pass,first⟩ := (Switch.activated _).mpr ((Switch.canonical z).2.mp yes)
    cases w with
    | nil => contradiction
    | cons c t =>
      change c=true at first
      subst c
      exact ⟨t,pass⟩
  obtain ⟨w,ok⟩ := extra
  exact Switch.extendible (z:=false::b::w) (legal_board z) size ⟨w,rfl⟩
    ((eval z false _).mpr ⟨rfl,ok⟩)

theorem any_reader (r : Reader) :
    FPPred (fun z => r.answers (send z) [false,true]=true) := by
  exact ((FixedTests.read r.level (fun u => r.decode u=true)).comp
    (mem_FP_pair sender (constFn_mem_FP [false,true])))

end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.legal_board
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.truth
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.sender
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.any_reader
