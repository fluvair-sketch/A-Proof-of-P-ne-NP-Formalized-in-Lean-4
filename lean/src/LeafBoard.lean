import FoldCrossing

/-!
The switch is a sign of an actual literal in an arbitrary exact
3-CNF challenge. Both settings go through whole-board compression.
The last six bits of the challenge have only two possible legal
forms, even if the opponent need only be an encodable SAT yes.
-/
namespace KnotRoundTrip.Next.Overall.Fold.Leaf
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate Built Public)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Expand (emit)
open Elevator.Middle (col)
open Cache (candidates)
open scoped Classical
noncomputable section
variable {x w y u v z : W} {i j m n : ℕ} {d : Bool} {φ : CNF} {k : ℕ}

def harder (u : W) := (Elevator.Screen.base u).mapVar (·+1)
def inside (u : W) (d : Bool) := harder u ++ Row.formula 0 d
def word (u : W) (d : Bool) := (inside u d).encode
def startWord (u : W) := (harder u).encode ++ Row.block 0
def ending (d : Bool) : W := [d,d,false,true,true,false]
def z0 (u : W) (d : Bool) := compress (Overall.source (word u d))
def index (u : W) := place (startWord u).length

theorem real (u : W) (d : Bool) : (inside u d).Is3CNF := by
  have t : (Elevator.Screen.base u).Is3CNF := (Lift.canonical u).choose_spec.2
  intro c p
  rcases List.mem_append.mp p with l|r
  · exact (t.mapVar _) _ l
  exact Row.shape _ _ _ r
theorem signed (u : W) (d : Bool) : word u d=startWord u++ending d := by
  change (harder u ++ Row.formula 0 d).encode=_
  rw [CNF.encode_append,show (Row.formula 0 d).encode=Row.block 0++ending d from Row.last 0 d,
    ←List.append_assoc];rfl
theorem truth (u : W) (d : Bool) : word u d∈SAT.language ↔ u∈SAT.language ∧ d=true := by
  have h (a : TotalAssignment) :
      CNF.evalTotal a (Row.formula 0 d)=true ↔ a 0=true ∧ d=true := by
    simp only [Row.formula,Row.initial,Row.unitC,Row.endC,Elevator.Middle.clause,
      List.replicate_succ,List.replicate_zero,List.singleton_append,CNF.evalTotal,
      Clause.evalTotal,Lit.evalTotal,List.any_cons,List.any_nil,List.all_cons,List.all_nil]
    cases a 0 <;> cases d <;> decide
  rw [word,CNFSAT.encode_mem_language_iff,←Elevator.Screen.holds,
    CNF.satisfiable_iff_functionSatisfiable_internal,
    CNF.satisfiable_iff_functionSatisfiable_internal]
  constructor
  · rintro ⟨a,p⟩
    rw [inside,harder,Pinned.eval_append,Bool.and_eq_true,TapeCuts.eval_shift,h] at p
    exact ⟨⟨_,p.1⟩,p.2.2⟩
  rintro ⟨⟨a,p⟩,e⟩
  let b : TotalAssignment := fun i => Nat.casesOn i true a
  refine ⟨b,?_⟩
  rw [inside,harder,Pinned.eval_append,Bool.and_eq_true,TapeCuts.eval_shift,h]
  exact ⟨p,rfl,e⟩

theorem source (u : W) (d : Bool) :
    z0 u d = Overall.fixed (word u d) ∧ z0 u d∈Row.legal ∧
    clean (z0 u d) ∧ col false (z0 u d)=word u d ∧
    (trigger (z0 u d) ↔ u∈SAT.language ∧ d=true) := by
  refine ⟨hit _,⟨_,rfl⟩,(viable _).mpr (yes _),?_,?_⟩
  · rw [z0,hit,Overall.fixed]; exact (Overall.actual _ _).1
  rw [z0,hit,special,truth]

theorem ready (d : Bool) : (fun u => word u d)∈FP := by
  have p := CodeWindows.shift_fp (UnaryFn.const 1) ThreeSAT.reduction_mem_FP
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP p (constFn_mem_FP (Row.formula 0 d).encode)) ?_
  intro u
  simp only [word,inside,harder,Elevator.Screen.encode,CodeWindows.shift_formula,CNF.encode_append]
theorem fast (d : Bool) : (fun u => z0 u d)∈FP :=
  mem_FP_of_eq (mem_FP_comp (ready d) Overall.fixed_fp) (fun u => (hit (word u d)).symm)

theorem size (u : W) (d : Bool) : (word u d).length=(startWord u).length+6 := by
  rw [signed,List.length_append];rfl
theorem length (u : W) (d : Bool) : (z0 u d).length=12+3*((startWord u).length+6) := by
  rw [z0,word_size,exact_size,size]

theorem reads (u : W) (d : Bool) :
    (z0 u d).take (index u)=preamble++doubleBits (startWord u) ∧ (z0 u d)[index u]?=some d := by
  rw [(source u d).1,Overall.fixed,index]
  have h : (startWord u).length<(word u d).length := by rw [size];omega
  have p := take_col (word u d) ((word u d).map Bool.not) h
  have b : (word u d).take (startWord u).length=startWord u := by rw [signed,List.take_left]
  have c : Assignment.get (word u d) (startWord u).length=d := by
    rw [signed,Assignment.get,List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  rwa [b,c] at p
theorem cut (u : W) : Cache.Cut (z0 u false) (z0 u true) (index u) :=
  ⟨(length _ _).trans (length _ _).symm,(reads _ _).1.trans (reads _ _).1.symm,
    by rw [length,index,place];omega,by rw [(reads _ _).2,(reads _ _).2];decide⟩
end
end KnotRoundTrip.Next.Overall.Fold.Leaf
