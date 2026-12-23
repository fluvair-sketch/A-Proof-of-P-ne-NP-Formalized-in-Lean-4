import SpotUnique

/-! Change only the code for the duplicated switch. The copy is
replaced by its XOR with the switch. The new header has the same
multiplicity of each variable, the same number of exact-3 clauses
and the same unary bit length. The rest of the text is identical. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Chambers (vertex width)
open NameSwap (pivot off)
open TapeCuts (skip)
open scoped Classical
noncomputable section

def idx (s : Bool) : ℕ := if s then 0 else 1
def toggle (s : Bool) (a : TotalAssignment) : TotalAssignment :=
  fun i => if i=idx s then a i ^^ a 2 else a i
def reset : CNF :=
  [[Lit.negVar 0,Lit.negVar 0,Lit.negVar 0],
   [Lit.negVar 1,Lit.negVar 1,Lit.negVar 1],
   [Lit.pos 2,Lit.negVar 2,Lit.negVar 2]]
def rest (z : W) :=
  ((pivot (data z)).mapVar (·+2) ++ (expand z).mapVar (·+cut z)) ++ extra z
def plain (z : W) := reset ++ rest z
def text (z : W) := (plain z).encode

theorem location (s : Bool) : idx s<2 := by cases s <;> decide
theorem above (s : Bool) (a : TotalAssignment) {i : ℕ} (p : 2≤ i) :
    toggle s a i=a i := ite_eq_right (ne_of_gt ((location _).trans_le p))

theorem invert (s : Bool) : Function.Involutive (toggle s) := by
  intro a;funext i
  have q := above s a (i:=2) le_rfl
  rw [toggle,q]
  by_cases t : i=idx s <;> simp [toggle,t]

theorem fixed (s : Bool) {a : TotalAssignment} (p : a 2=false) : toggle s a=a := by
  funext i;simp [toggle,p]

theorem same_tail (s : Bool) (z : W) : form s z=NameSwap.head s ++ rest z := by
  rw [form,main,NameSwap.body,List.append_assoc];rfl

theorem replacement (s : Bool) (z : W) :
    emit s z=(NameSwap.head s).encode++(rest z).encode ∧
    text z=reset.encode++(rest z).encode ∧
    (NameSwap.head s).encode.length=60 ∧ reset.encode.length=60 :=
  ⟨by rw [emit,same_tail,CNF.encode_append],CNF.encode_append _ _,by cases s <;> rfl,rfl⟩

theorem unchanged (s : Bool) (z : W) : (emit s z).length=(text z).length := by
  obtain ⟨a,b,c,d⟩ := replacement s z
  rw [a,b,List.length_append,List.length_append,c,d]

theorem typed (z : W) : (plain z).Is3CNF := by
  have h := shape false z
  rw [same_tail] at h
  intro c t
  rcases List.mem_append.mp t with a|a
  · simp only [reset,List.mem_cons,List.not_mem_nil,or_false] at a
    rcases a with rfl|rfl|rfl <;> rfl
  exact h c (List.mem_append_right _ a)

theorem simple_fp : text∈FP := by
  have x := drop_mem_FP (fast false) (UnaryFn.const 60)
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (constFn_mem_FP reset.encode) x) ?_
  intro z
  obtain ⟨a,b,c,_⟩ := replacement false z
  rw [a,b,←c,List.drop_left]

theorem same_window (s : Bool) {m : ℕ} (le : 2≤m) (a : TotalAssignment) :
    skip m (toggle s a)=skip m a := by
  funext i;exact above _ _ (by omega : 2 ≤ i+m)

theorem projected (s : Bool) (z : W) (a : TotalAssignment) :
    project z (toggle s a)=project z a := by
  rw [project,project,same_window s (by have := spacer z;omega)]

theorem tail_ok (s : Bool) (z : W) (a : TotalAssignment) :
    CNF.evalTotal (toggle s a) (rest z)=true ↔ CNF.evalTotal a (rest z)=true := by
  simp only [rest,Pinned.eval_append,Bool.and_eq_true,TapeCuts.eval_shift,
    same_window s (m:=2) le_rfl,same_window s (m:=cut z) (by have := spacer z;omega),
    test,above s a (i:=2) le_rfl,projected]

theorem front (a : TotalAssignment) :
    CNF.evalTotal a reset=true ↔ a 0=false ∧ a 1=false := by
  simp only [reset,CNF.evalTotal,Clause.evalTotal,List.all_cons,List.all_nil,
    List.any_cons,List.any_nil,Lit.evalTotal_pos_internal,Lit.evalTotal_negVar_internal]
  cases a 0 <;> cases a 1 <;> cases a 2 <;> decide

theorem exchange (s : Bool) (z : W) (a : TotalAssignment) :
    CNF.evalTotal (toggle s a) (plain z)=true ↔ CNF.evalTotal a (form s z)=true := by
  rw [same_tail,plain,Pinned.eval_append,Pinned.eval_append,Bool.and_eq_true,
    Bool.and_eq_true,tail_ok,front,NameSwap.htest]
  apply and_congr_left
  intro _
  cases s <;> simp only [toggle,idx,NameSwap.tap,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,ite_false,ite_true] <;> cases a 0 <;> cases a 1 <;> cases a 2 <;> decide

theorem swap_vertices (s : Bool) (z : W) (a : TotalAssignment) :
    vertex (plain z) (toggle s a) ↔ vertex (form s z) a := by
  have eq : width (plain z)=width (form s z) := congrArg (·+1) (unchanged s z).symm
  rw [vertex,vertex,exchange,eq]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro h
  rw [above s a ((large s z).le.trans h)]

end
end KnotRoundTrip.Next.Spot
