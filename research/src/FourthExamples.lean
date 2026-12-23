import FourthSharp

/-! The literal two controls used by fourth_board.py. Compute the exact serialized size by summing the arities and unary positions, without evaluating a quadrillion-bit word inside the kernel. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

namespace Tail
open Scope (Request satisfied)
variable {r : Request}

def sample (d : Bool) : CNF := [holds 0 true,holds 0 d]
def fixture (d : Bool) := (sample d).encode
theorem load (d : Bool) :
    Tandem.message (Tandem.middle (fixture d))=fixture d := by
  rw [Tandem.message,Tandem.middle,Overall.hit,Overall.fixed,(Overall.actual _ _).1]
  rw [fixture,ThreeSAT.reduction,CNF.decode?_encode]
  simp [sample,holds,CNF.to3Aux,Clause.to3CNF]
theorem code_size (d : Bool) : (fixture d).length=28 := by cases d <;> rfl
theorem first_block (d : Bool) (i : Fin 3) (j : ℕ) :
    (letter (Tandem.middle (fixture d)) j i).var=0 := by
  rw [letter,Tandem.code,Tandem.formula,load,Pick.stream]
  have off (k : ℕ) : Pick.step^[k] []=[] := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih];rfl
  cases j with
  | zero => cases d <;> fin_cases i <;> rfl
  | succ j =>
    cases j with
    | zero => cases d <;> fin_cases i <;> rfl
    | succ j =>
      have k : Pick.step (Pick.step (fixture d))=[] := by cases d <;> rfl
      simp only [Function.iterate_succ_apply,k,off]
      fin_cases i <;> rfl

theorem length_block (d : Bool) (j : ℕ) :
    (block (Tandem.middle (fixture d)) j).encode.length=254+80*j := by
  simp only [block,CNF.encode_cons,CNF.encode_nil,List.length_append,List.length_cons,List.length_nil,
    Clause.length_encode,List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length,Lit.pos,Lit.negVar,
    lit,Lit.mapVar,datum,wire,first_block]
  omega

theorem material_size (d : Bool) : (input (fixture d)).length=37424 := by
  let z := Tandem.middle (fixture d)
  have cnt : Tandem.span z=28 := by unfold z; rw [Tandem.span,load,code_size]
  have unit (j : ℕ) : (block z j).encode.length=254+80*j := length_block d j
  have k (l : List ℕ) :
      (CNF.encode (l.flatMap (block z))).length=(l.map (fun j => 254+80*j)).sum := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      simp only [List.flatMap_cons,CNF.encode_append,List.length_append,unit,ih,
        List.map_cons,List.sum_cons]
  change (board z).encode.length=_
  rw [board,CNF.encode_append,List.length_append,k,cnt,show head.encode.length=72 from rfl]
  decide
theorem width_exact (d : Bool) :
    (middle (fixture d)).length=2516092854750012 := by
  rw [middle,Scope.Arity.length,material_size]
  decide
theorem cases_exact (d : Bool) : fixture d∈SAT.language ↔ d=true := by
  rw [fixture,CNFSAT.encode_mem_language_iff,CNF.satisfiable_iff_functionSatisfiable_internal]
  change (∃ a, CNF.evalTotal a (sample d)=true) ↔ d=true
  simp only [sample,holds,CNF.evalTotal,List.all_cons,List.all_nil,Bool.and_eq_true,
    Clause.evalTotal,List.any_cons,List.any_nil,Lit.evalTotal,Bool.or_eq_true,beq_iff_eq,
    Bool.false_eq_true,or_false,or_self,and_true]
  constructor
  · rintro ⟨a,t,u⟩;exact u.symm.trans t
  rintro rfl;exact ⟨fun _ => true,rfl,rfl⟩
theorem literal (d : Bool) :
    let z := middle (fixture d)
    output false z∈ThreeSAT.language ∧ (output true z∈ThreeSAT.language ↔ d=true) ∧
    slots z false=20 ∧ slots z true=(if d then 20 else 19) ∧
    (oddSlot z ↔ d=false) ∧
    ∀ h, Thread.best (input (fixture d)) h → (target h ↔ d=true) := by
  dsimp only
  exact ⟨left _,(right _).trans (cases_exact d),(counts _).1,
    by rw [(counts _).2];by_cases b : d=true <;> simp [cases_exact,b],by rw [pin_slot];simp [cases_exact],
    fun h k => (peak k).trans (cases_exact d)⟩

end Tail

end
end KnotRoundTrip.Next.Fourth
