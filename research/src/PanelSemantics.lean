import PanelGrid

/-! No hidden data in the evaluation. A satisfying valuation of the displayed clauses is exactly a state with the following arrows and forbidden triples. -/
namespace KnotRoundTrip.Next.Shore.Panel
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {n m : ℕ}

def basic (a : State n m) : Prop :=
  (a (bit 2)=true → a (bit 3)=false) ∧
  (a (bit 2)=true → a (bit 4)=false) ∧
  (a (bit 0)=true → a (bit 5)=true → a (bit 7)=true) ∧
  (a (flag 0)=true ∨ a (flag 1)=true ∨ a (flag 2)=true)
def active (a : State n m) : Prop :=
  ∀ j, a (bit 6)=true → a (flag j)=true → a (arm j)=true
def relay (a : State n m) : Prop :=
  ∀ j i, a (row j i)=true → a (feed j)=true → a (via j i)=true
def target (L : Layout n m) (a : State n m) : Prop :=
  ∀ j i, a (via j (L i).1)=true → a (col j (L i).2)=true → a (data i)=true
def avoids (H : Sheet n) (a : State n m) : Prop :=
  ∀ e, H e=true → (∀ j, a (data (atLane e j))=true) → False
def fits (L : Layout n m) (H : Sheet n) (a : State n m) : Prop :=
  basic a ∧ active a ∧ relay a ∧ target L a ∧ avoids H a

theorem gate (a : TotalAssignment) (p q r : Port n m) :
    Clause.evalTotal a (imply p q r)=true ↔
      (pull a p=true → pull a q=true → pull a r=true) := by
  simp only [Clause.evalTotal,imply,List.any_cons,Lit.evalTotal,neg,pos,Lit.negVar,Lit.pos,
    List.any_nil,Bool.or_eq_true,beq_iff_eq,pull,Function.comp_apply]
  grind
theorem front (n m : ℕ) (a : TotalAssignment) :
    CNF.evalTotal a (core n m)=true ↔ basic (pull (n:=n) (m:=m) a) := by
  simp only [core,CNF.evalTotal,List.all_cons,List.all_nil,Bool.and_eq_true,gate]
  simp only [Clause.evalTotal,List.any_cons,Lit.evalTotal,neg,pos,Lit.negVar,Lit.pos,
    List.any_nil,Bool.or_eq_true,beq_iff_eq,basic,pull,Function.comp_apply]
  grind
theorem block (a : TotalAssignment) (H : Sheet n) (e : Test n) (m : ℕ) :
    Clause.evalTotal a (lockClause H e)=true ↔
      (H e=true → (∀ j, pull (m:=m) a (data (atLane e j))=true) → False) := by
  simp only [lockClause]
  split <;> simp only [Clause.evalTotal,List.any_cons,Lit.evalTotal,Lit.negVar,Lit.pos,
    List.any_nil,Bool.or_eq_true,beq_iff_eq,pull,Function.comp_apply,data,coord]
  · simp only [Lane,Fin.forall_fin_succ,Fin.forall_fin_zero]
    grind
  grind

theorem collect {α : Type} [Fintype α] (f : α → Clause) (a : TotalAssignment) :
    CNF.evalTotal a (each f)=true ↔ ∀ i, Clause.evalTotal a (f i)=true := by
  simp [CNF.evalTotal,each,List.all_eq_true]
theorem merge (x y : CNF) (a : TotalAssignment) :
    CNF.evalTotal a (x++y)=true ↔ CNF.evalTotal a x=true ∧ CNF.evalTotal a y=true := by
  simp [CNF.evalTotal]
theorem actual (L : Layout n m) (H : Sheet n) (a : TotalAssignment) :
    CNF.evalTotal a (formula L H)=true ↔ fits L H (pull a) := by
  simp only [formula,fixed,merge,collect,front,gate,Prod.forall,block a H _ m,
    fits,active,relay,target,avoids,and_assoc]
theorem material (L : Layout n m) (H : Sheet n) (a : State n m) :
    CNF.evalTotal (push a) (formula L H)=true ↔ fits L H a := by
  rw [actual,section_eq]

end
end KnotRoundTrip.Next.Shore.Panel
