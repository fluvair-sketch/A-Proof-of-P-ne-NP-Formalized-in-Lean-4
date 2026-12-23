import LeafPivotal

/-! One sign controls whether the second challenge is required.
The truth values and lengths below refer to actual 3-CNFs. -/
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

open Expand (core challenge)
def clauseSet : CNF :=
  [[Lit.pos 3,Lit.pos 3,Lit.pos 3],
   [Lit.pos 0,Lit.pos 2,Lit.pos 2],
   [Lit.negVar 0,Lit.negVar 2,Lit.negVar 2]]
def guard (v : W) := core (challenge (Overall.fixed v))
def attached (v : W) := guard v++clauseSet
def switch (v : W) (d : Bool) := attached v++[Row.endC d]
def shift (v : W) := (switch v false).encode.length+1
def left (u v : W) := (Elevator.Screen.base u).mapVar (·+shift v)
def together (u v : W) (d : Bool) := left u v ++ switch v d
def stem (u v : W) := (left u v).encode++((attached v).encode++
    [false,false,false,true,false,false,false,true])
def exhibit (u v : W) (d : Bool) := publicBoard (stem u v) d

theorem rules (a : TotalAssignment) (d : Bool) :
    CNF.evalTotal a clauseSet=true ∧ CNF.evalTotal a [Row.endC d]=true ↔
      a 3=true ∧ (a 0=(!a 2)) ∧ (d=true ∨ a 2=true) := by
  simp only [clauseSet,Row.endC,Elevator.Middle.clause,CNF.evalTotal,Clause.evalTotal,
    Lit.evalTotal,Lit.pos,Lit.negVar,List.all_cons,List.all_nil,List.any_cons,List.any_nil]
  cases a 0 <;> cases a 2 <;> cases a 3 <;> cases d <;> decide

theorem test (v : W) (d : Bool) (a : TotalAssignment) :
    CNF.evalTotal a (switch v d)=true ↔
      CNF.evalTotal a (guard v)=true ∧
      a 3=true ∧ (a 0=(!a 2)) ∧ (d=true ∨ a 2=true) := by
  rw [switch,attached,Pinned.eval_append,Pinned.eval_append,Bool.and_eq_true,
    Bool.and_eq_true,and_assoc,rules]

theorem local_iff (v : W) (d : Bool) : (switch v d).Satisfiable ↔ d=true ∨ v∈SAT.language := by
  have e : (challenge (Overall.fixed v)).Satisfiable ↔ v∈SAT.language := by
    rw [Expand.problem,Overall.fixed,(Overall.actual _ _).1]
  rw [CNF.satisfiable_iff_functionSatisfiable_internal]
  constructor
  · rintro ⟨a,w⟩
    obtain ⟨h,g,_,t⟩ := (test _ _ _).mp w
    exact t.imp_right fun f => e.mp (Expand.honest h g f)
  rintro (p|q)
  · have h := (Expand.basic true (Overall.fixed v)).2.2.2.2.2.2
    exact ⟨Expand.full,(test _ _ _).mpr ⟨h,rfl,rfl,.inl p⟩⟩
  obtain ⟨a,t,s,p⟩ := Expand.yes (e.mpr q)
  let b := Function.update a 0 false
  have m : b 2=true := p
  have n : b 3=true := s
  have r : CNF.evalTotal b (guard v)=true := by
    apply Expand.control (Overall.fixed v) (a:=a) _ _ _ t
    · exact fun h => h
    · exact fun h => h
    intro i h
    exact (Function.update_of_ne (by omega : i≠0) _ _).symm
  exact ⟨b,(test _ _ _).mpr ⟨r,n,by rw [m];rfl,.inr m⟩⟩

theorem typed_switch (v : W) (d : Bool) : (switch v d).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with p|q
  · rcases List.mem_append.mp p with a|b
    · exact CNF.to3Aux_is3CNF _ _ _ a
    simp only [clauseSet,List.mem_cons,List.not_mem_nil,or_false] at b
    rcases b with rfl|rfl|rfl <;> rfl
  rw [List.mem_singleton.mp q];rfl
theorem structured (u v : W) (d : Bool) : (together u v d).Is3CNF := by
  have a : (Elevator.Screen.base u).Is3CNF := (Lift.canonical u).choose_spec.2
  intro c h
  rcases List.mem_append.mp h with t|p
  · exact (a.mapVar _) c t
  exact typed_switch _ _ _ p

theorem packed (u v : W) (d : Bool) : (together u v d).encode=stem u v++ending d := by
  rw [together,switch,CNF.encode_append,CNF.encode_append,stem,List.append_assoc,List.append_assoc]
  rfl
theorem gap (v : W) (d : Bool) : (switch v d).encode.length<shift v := by
  rw [shift,switch,switch,CNF.encode_append,CNF.encode_append,List.length_append,List.length_append,
    show (CNF.encode [Row.endC d]).length=14 from by cases d <;> rfl,
    show (CNF.encode [Row.endC false]).length=14 from rfl]
  omega
end
end KnotRoundTrip.Next.Overall.Fold.Leaf
