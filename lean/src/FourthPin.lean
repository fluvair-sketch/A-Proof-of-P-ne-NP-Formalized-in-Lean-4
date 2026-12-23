import FourthFibre

/-! Pinning the distinguished slot is an unconditional FP operation after reading the P board. Recomputing even the yes/no answer of its new board is equivalent, on this family, to P=NP. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

def holds (i : ℕ) (b : Bool) : Clause := [⟨b,i⟩,⟨b,i⟩,⟨b,i⟩]
def lock : CNF :=
  [holds 0 true,holds 1 true,holds 2 true,holds 4 false,holds 5 false,holds 3 true]
def demand (z : W) : CNF := lock ++ Scope.back z
def question (z : W) := (demand z).encode
def language : Language := {z | sees z true true true false false true}

theorem pinned (z : W) : (demand z).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with h|h
  · simp only [lock,List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  exact Scope.type_back _ _ h
theorem entry (z : W) (a : TotalAssignment) : CNF.evalTotal a (demand z)=true ↔
    CNF.evalTotal a (Scope.back z)=true ∧ pins a true true true false false true := by
  rw [demand,CNF.evalTotal,List.all_append,Bool.and_eq_true,and_comm]
  apply and_congr_right;intro _
  simp [lock,holds,Clause.evalTotal,Lit.evalTotal,pins]
theorem express (z : W) : z∈language ↔ question z∈ThreeSAT.language := by
  rw [question,ThreeSAT.encode_mem_language_iff,and_iff_right (pinned z),
    CNF.satisfiable_iff_functionSatisfiable_internal]
  exact exists_congr fun _ => (entry _ _).symm
theorem question_fp : question∈FP :=
  Tandem.append (P:=fun _ => lock) (Q:=Scope.back) (constFn_mem_FP _) Scope.print_fp

theorem answer (x : W) : middle x∈language ↔ x∈SAT.language := by
  change sees (middle x) true true true false false true ↔ _
  rw [original,Apex.actual]
  simp [Apex.face,mark]
theorem hard_slot : NPComplete language := by
  have upper : language ≤ₚ ThreeSAT.language := ⟨_,question_fp,express⟩
  have lower : SAT.language ≤ₚ language := ⟨_,first_fp,fun x => (answer x).symm⟩
  exact NPComplete.of_mem_of_reduction SAT.NPHard_language
    (upper.mem_NP ThreeSAT.language_mem_NP) lower
theorem shared (x : W) :
    let z := middle x
    Elevator.Middle.asks z ∧ (question z∈ThreeSAT.language ↔ x∈SAT.language) ∧
    (BarrierRoundTrip.Positive.yes (input x) (gate z) ↔ question z∈ThreeSAT.language) ∧
    (∀ h, Thread.best (input x) h → (target h ↔ question z∈ThreeSAT.language)) := by
  have k := (express (middle x)).symm.trans (answer x)
  exact ⟨asked x,k,(challenge x).trans k.symm,fun _ h => (peak h).trans k.symm⟩

def commutes (J : W → W) :=
  ∀ x, J (middle x)=Scope.Arity.word (question (middle x))
def agrees (J : W → W) :=
  ∀ x, Elevator.Middle.asks (J (middle x)) ↔ question (middle x)∈ThreeSAT.language
theorem ask_cost : (∃ J∈FP, agrees J) ↔ P=NP := by
  constructor
  · rintro ⟨J,p,t⟩
    have h := mem_FP_comp first_fp p
    have d : SAT.language ≤ₚ Elevator.Middle.language :=
      ⟨_,h,fun x => (answer x).symm.trans ((express _).trans (t x).symm)⟩
    exact SAT.NPHard_language.P_eq_NP_of_mem_P (d.mem_P Elevator.Middle.in_P)
  intro eq
  have h := mem_FP_comp question_fp (Scope.Arity.cost.mpr eq)
  exact ⟨_,h,fun x => Scope.Arity.meaning _⟩
theorem recost : (∃ J∈FP, commutes J) ↔ P=NP := by
  constructor
  · rintro ⟨J,p,t⟩
    refine ask_cost.mp ⟨J,p,fun x => ?_⟩
    rw [t x,Scope.Arity.meaning]
  exact fun eq => ⟨_,mem_FP_comp question_fp (Scope.Arity.cost.mpr eq),fun _ => rfl⟩

end
end KnotRoundTrip.Next.Fourth
