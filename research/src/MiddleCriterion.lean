import MiddleChain
import MiddleJoin

/-!
A complete classification of the quantifier gap for arbitrary
visible lists of ports, including repetitions, empty lists and
unreachable slots. The same two rows are a minimal obstruction.
-/
namespace Elevator.Middle
open Complexity Complexity.SAT
open scoped Classical
noncomputable section

def request (l r : W) (i : ℕ) : Slot := (read l i,read r i)
def mentioned (l r : W) (a : Slot) := ∃ i<l.length, request l r i=a
def question (m : State) (d : Bool) (l r : W) := board m (jobs d l r)

theorem shared (m : State) (l r : W) :
    asks (question m true l r) ↔
      ∃ b, allow m b=true ∧ ∀ i<l.length, request l r i≠lost b := by
  obtain ⟨a,b,c,d⟩ := parse m true l r
  rw [question,global_iff b,a,c]
  simp only [d,request]

theorem per_row (m : State) (l r : W) :
    asks (question m false l r) ↔ (∃ b, allow m b=true) ∧
      ∀ i<l.length, accepts m (request l r i) := by
  obtain ⟨a,b,c,d⟩ := parse m false l r
  rw [question,local_iff b,a,c]
  simp only [d,request]

theorem relax {m : State} {l r : W} (a : asks (question m true l r)) :
    asks (question m false l r) := by
  obtain ⟨b,p,h⟩ := (shared _ _ _).mp a
  exact (per_row _ _ _).mpr ⟨⟨b,p⟩,fun i hi => ⟨b,p,h _ hi⟩⟩

theorem rigid (b : Bool) (l r : W) :
    asks (question (one b) false l r) ↔ asks (question (one b) true l r) := by
  refine ⟨?_,relax⟩
  intro h
  have possible : allow (one b) b=true := by cases b <;> rfl
  exact (shared _ _ _).mpr ⟨b,possible,fun i hi =>
    (single b _).mp (((per_row _ _ _).mp h).2 _ hi)⟩

theorem obstruction (m : State) (l r : W) :
    (asks (question m false l r) ∧ ¬asks (question m true l r)) ↔
    m=both ∧ mentioned l r (false,false) ∧ mentioned l r (true,true) := by
  constructor
  · rintro ⟨ok,no⟩
    have a : m=both := by
      rcases m with ⟨u,v⟩
      cases u <;> cases v
      · obtain ⟨b,h⟩ := ((per_row _ _ _).mp ok).1
        cases b <;> contradiction
      · exact (no ((rigid true _ _).mp ok)).elim
      · exact (no ((rigid false _ _).mp ok)).elim
      · rfl
    subst m
    have miss (b : Bool) : mentioned l r (lost b) := by
      by_contra absent
      exact no ((shared _ _ _).mpr ⟨b,by cases b <;> rfl,
        fun i hi t => absent ⟨i,hi,t⟩⟩)
    exact ⟨rfl,miss true,miss false⟩
  · rintro ⟨rfl,⟨i,li,a⟩,⟨j,lj,b⟩⟩
    refine ⟨(per_row _ _ _).mpr ⟨⟨false,rfl⟩,fun _ _ => free _⟩,?_⟩
    intro ok
    obtain ⟨t,_,h⟩ := (shared _ _ _).mp ok
    cases t
    · exact h j lj b
    · exact h i li a

theorem core (l r : W) :
    ((expand (question both false l r)).encode∈ThreeSAT.language ∧
      (expand (question both true l r)).encode∉ThreeSAT.language) ↔
    mentioned l r (false,false) ∧ mentioned l r (true,true) := by
  rw [answer,answer,obstruction,and_iff_right rfl]

theorem forced {q : W} {b : Bool} (f : ∀ t, branch q t ↔ t=b) : possibilities q = one b := by
  have e (d : Bool) : allow (possibilities q) d = allow (one b) d := by
    apply Bool.eq_iff_iff.mpr
    rw [on_branch,f]
    cases b <;> cases d <;> decide
  exact Prod.ext (e false) (e true)

theorem forced_agreement {q : W} {b : Bool} (f : ∀ t, branch q t ↔ t=b) (l r : W) :
    pair q (jobs false l r)∈source ↔ pair q (jobs true l r)∈source := by
  change asks (compress _) ↔ asks (compress _)
  rw [no_reread,no_reread,forced f]
  exact rigid b _ _

/-- No computation time or execution order appears in compatibility.
This equivalence is for a SINGLE left witness across the whole row list. -/
theorem coupled (m : State) (l r : W) :
    asks (question m true l r) ↔
      ∃ x, acceptsLeft m x ∧ ∀ i<l.length, lifts m x (request l r i) := by
  rw [shared]
  constructor
  · rintro ⟨b,p,h⟩
    exact ⟨[b],lwrite p,fun i hi => (fixed_left (lwrite p) _).mpr (h i hi)⟩
  · rintro ⟨x,a,all⟩
    exact ⟨_,lread a,fun i hi => (fixed_left a _).mp (all i hi)⟩

end
end Elevator.Middle
#print axioms Elevator.Middle.obstruction
#print axioms Elevator.Middle.core
#print axioms Elevator.Middle.forced_agreement
#print axioms Elevator.Middle.coupled
