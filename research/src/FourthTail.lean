import FourthResult

/-! Both final strings can be printed at once from the same complete middle word. Only the sign of the last literal changes. Its two encoded bits and the four following terminator bits are explicit. The branch is fixed in advance, not withheld from a solver. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

namespace Tail
def start (z : W) : CNF := Scope.back z ++
  [holds 1 true,holds 2 true,holds 4 false,holds 5 false,holds 3 true]
def clause (s : Bool) : Clause := [.pos 4,.pos 4,⟨s,0⟩]
def result (s : Bool) (z : W) : CNF := start z ++ [clause s]
def output (s : Bool) (z : W) := (result s z).encode
def common (z : W) := (start z).encode ++ Clause.encode [.pos 4,.pos 4]
def ending (s : Bool) := [s,s,false,true,true,false]
theorem same_prefix (s : Bool) (z : W) : output s z=common z++ending s := by
  rw [output,result,CNF.encode_append,common,List.append_assoc]
  cases s <;> rfl
theorem width (z : W) : (output true z).length=(output false z).length := by
  rw [same_prefix,same_prefix,List.length_append,List.length_append];rfl

theorem typed (s : Bool) (z : W) : (result s z).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with t|t
  · rcases List.mem_append.mp t with p|p
    · exact Scope.type_back _ _ p
    simp only [List.mem_cons,List.not_mem_nil,or_false] at p
    rcases p with rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [List.mem_singleton.mp t];rfl
theorem matrix (s : Bool) (z : W) (a : TotalAssignment) :
    CNF.evalTotal a (result s z)=true ↔
    CNF.evalTotal a (Scope.back z)=true ∧ pins a s true true false false true := by
  simp only [result,start,CNF.evalTotal,List.all_append,List.all_cons,List.all_nil,
    Bool.and_eq_true,holds,clause,Clause.evalTotal,List.any_cons,List.any_nil,Lit.evalTotal,
    Lit.pos,Bool.or_eq_true,beq_iff_eq,Bool.false_eq_true,true_and,and_true,or_false,
    or_self,pins]
  grind
theorem outcome (s : Bool) (z : W) :
    output s z∈ThreeSAT.language ↔ sees z s true true false false true := by
  rw [output,ThreeSAT.encode_mem_language_iff,and_iff_right (typed _ _),
    CNF.satisfiable_iff_functionSatisfiable_internal]
  exact exists_congr (matrix _ _)
theorem fp (s : Bool) : output s∈FP := by
  let C : CNF := [holds 1 true,holds 2 true,holds 4 false,holds 5 false,holds 3 true]
  have k : Tandem.Writes start :=
    Tandem.append (P:=Scope.back) (Q:=fun _ => C) Scope.print_fp (constFn_mem_FP _)
  exact Tandem.append (P:=start) (Q:=fun _ => [clause s]) k (constFn_mem_FP _)
theorem left (x : W) : output false (middle x)∈ThreeSAT.language := by
  rw [outcome,original,Apex.actual];simp [Apex.face]
theorem right (x : W) : output true (middle x)∈ThreeSAT.language ↔ x∈SAT.language :=
  (outcome _ _).trans (answer x)
theorem hard :
    NPComplete {z | output true z∈ThreeSAT.language} :=
  NPComplete.of_mem_of_reduction SAT.NPHard_language
    (mem_NP_preimage (fp true) ThreeSAT.language_mem_NP)
    ⟨middle,first_fp,fun x => (right x).symm⟩
def sync (s : Bool) (J : W → W) := ∀ x,
  J (middle x)=Scope.Arity.word (output s (middle x))
theorem right_cost : (∃ J∈FP, sync true J) ↔ P=NP := by
  constructor
  · rintro ⟨J,g,t⟩
    have k := mem_FP_comp first_fp g
    have r : SAT.language ≤ₚ Elevator.Middle.language := by
      refine ⟨_,k,fun x => ?_⟩
      change x∈SAT.language ↔ Elevator.Middle.asks (J (middle x))
      rw [t x,Scope.Arity.meaning,right]
    exact SAT.NPHard_language.P_eq_NP_of_mem_P (r.mem_P Elevator.Middle.in_P)
  exact fun h => ⟨_,mem_FP_comp (fp true) (Scope.Arity.cost.mpr h),fun _ => rfl⟩

end Tail

end
end KnotRoundTrip.Next.Fourth
