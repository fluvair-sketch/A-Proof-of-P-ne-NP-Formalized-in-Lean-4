import RepeatProgram
import FibreRich

/-! A chain of n overlapping triples. Each six-clause block
allows exactly 000 and 111. Each clause has distinct variables;
none is a tautology. Adjacent blocks share one coordinate. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Overall.Cap (stamp)
open Fibre (Slot peak ok)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R : Bits → Bits}

open Overall.Expand (family guard start)
def clause (p : Bool) (x y z : ℕ) : Clause := [⟨p,x⟩,⟨!p,y⟩,⟨!p,z⟩]
def block (j : ℕ) : CNF :=
  [clause true (2*j) (2*j+1) (2*j+2), clause false (2*j) (2*j+1) (2*j+2),
   clause true (2*j+1) (2*j+2) (2*j), clause false (2*j+1) (2*j+2) (2*j),
   clause true (2*j+2) (2*j) (2*j+1), clause false (2*j+2) (2*j) (2*j+1)]
def input (n : ℕ) : CNF := (List.range n).flatMap block
def page (n : ℕ) := Tandem.middle (input n).encode
def N (n : ℕ) := Overall.N (page n)
def origin (n : ℕ) := start (input n)

theorem step (n : ℕ) : input (n+1)=input n++block n := by
  rw [input,input,List.range_succ,List.flatMap_append,List.flatMap_singleton]
theorem typed (n : ℕ) : (input n).Is3CNF := by
  intro c h
  obtain ⟨i,t,e⟩ := List.mem_flatMap.mp h
  simp only [block,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem order (n : ℕ) : (input n).length=6*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [step,List.length_append,ih,show (block n).length=6 from rfl];omega

theorem evaluates (u : TotalAssignment) (j : ℕ) :
    CNF.evalTotal u (block j)=true ↔
      u (2*j+1)=u (2*j) ∧ u (2*j+2)=u (2*j) := by
  simp only [block,clause,CNF.evalTotal,Clause.evalTotal,Lit.evalTotal,List.all_cons,
    List.all_nil,List.any_cons,List.any_nil]
  cases u (2*j) <;> cases u (2*j+1) <;> cases u (2*j+2) <;> decide

theorem joined (n : ℕ) (u : TotalAssignment) :
    CNF.evalTotal u (input n)=true ↔ ∀ j≤2*n, u j=u 0 := by
  induction n with
  | zero =>
    simp only [Nat.mul_zero,Nat.le_zero]
    exact ⟨fun _ j e => congrArg u e,fun _ => rfl⟩
  | succ n ih =>
    rw [step,Tandem.cat,ih,evaluates]
    constructor
    · rintro ⟨v,y,z⟩ i g
      rcases (show i≤2*n ∨ i=2*n+1 ∨ i=2*n+2 by omega) with k|rfl|rfl
      · exact v _ k
      · exact y.trans (v _ le_rfl)
      exact z.trans (v _ le_rfl)
    intro h
    exact ⟨fun j l => h j (by omega),(h _ (by omega)).trans (h _ (by omega)).symm,
      (h _ (by omega)).trans (h _ (by omega)).symm⟩

theorem task (n : ℕ) : Overall.Expand.challenge (page n)=input n := by
  rw [Overall.Expand.challenge,page,Tandem.middle,Overall.hit,Overall.fixed,(Overall.actual _ _).1]
  apply CNF.encode_injective
  rw [←Elevator.Screen.encode,ThreeSAT.reduction,CNF.decode?_encode]
  simp only [Repeat.fixed (typed n)]
theorem clean (n : ℕ) : Overall.clean (page n) := (Overall.viable _).mpr (Overall.yes _)
theorem active (n : ℕ) : Tandem.test (page n) := by
  apply (Overall.Expand.problem _).mp
  rw [task,CNF.satisfiable_iff_functionSatisfiable_internal]
  exact ⟨fun _ => false,(joined _ _).mpr (fun _ _ => rfl)⟩

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
