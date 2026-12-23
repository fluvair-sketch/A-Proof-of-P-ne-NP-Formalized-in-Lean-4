import SpotSame

/-! A stronger control. Both presentations carry an explicit true
marker at index 1. All legal words have length at least two. The two
presentations now agree pointwise on *every* high word. On low words
only the first bit changes. They will be proved order-isomorphic. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Chambers (width vertex)
open TapeCuts (skip)
open scoped Classical
noncomputable section

/-- d=false prints the copy; d=true prints the constant high symbol. -/
def front (d : Bool) : CNF := if d then
    [[Lit.pos 0,Lit.pos 0,Lit.pos 0],[Lit.pos 1,Lit.pos 1,Lit.pos 1],
     [Lit.pos 2,Lit.negVar 2,Lit.negVar 2]] else
    [[Lit.pos 1,Lit.pos 1,Lit.pos 1],[Lit.negVar 0,Lit.pos 2,Lit.pos 2],
     [Lit.pos 0,Lit.pos 0,Lit.negVar 2]]
def print (d : Bool) (z : W) := front d ++ rest z
def code (d : Bool) (z : W) := (print d z).encode
def old (d : Bool) (z : W) := if d then plain z else form true z
def flipAt (d : Bool) (i : ℕ) := i=1 ∨ (d=true ∧ i=0)
def reflect (d : Bool) (a : TotalAssignment) : TotalAssignment :=
  fun i => if flipAt d i then !(a i) else a i

theorem exact (d : Bool) (z : W) : (print d z).Is3CNF := by
  have t := shape true z
  rw [same_tail] at t
  intro c v
  rcases List.mem_append.mp v with h|h
  · cases d <;> simp only [front,Bool.false_eq_true,ite_false,ite_true,
      List.mem_cons,List.not_mem_nil,or_false] at h <;> rcases h with rfl|rfl|rfl <;> rfl
  exact t c (List.mem_append_right _ h)

theorem head_size (d : Bool) : (front d).encode.length=60 := by cases d <;> rfl
theorem len (d : Bool) (z : W) : (code d z).length=(text z).length := by
  obtain ⟨_,e,_,t⟩ := replacement true z
  rw [code,print,CNF.encode_append,e,List.length_append,List.length_append,head_size,t]
theorem capacity (d : Bool) (z : W) : width (old d z)=width (print d z) := by
  have h : width (print d z)=width (plain z) := congrArg (·+1) (len _ _)
  rw [h,old]
  split
  · rfl
  exact congrArg (·+1) (unchanged true z)

theorem quick (d : Bool) : code d∈FP := by
  have v := drop_mem_FP simple_fp (UnaryFn.const 60)
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (constFn_mem_FP (front d).encode) v) fun z => ?_
  obtain ⟨_,t,_,q⟩ := replacement true z
  rw [t,←q,List.drop_left,code,print,CNF.encode_append]

theorem head_test (d : Bool) (a : TotalAssignment) :
    CNF.evalTotal a (front d)=true ↔
      a 1=true ∧ a 0=(if d then true else a 2) := by
  cases d <;> simp only [front,Bool.false_eq_true,ite_false,ite_true,CNF.evalTotal,Clause.evalTotal,
    List.all_cons,List.all_nil,List.any_cons,List.any_nil,Lit.evalTotal_negVar_internal,
    Lit.evalTotal_pos_internal] <;> cases a 0 <;> cases a 1 <;> cases a 2 <;> decide

theorem eval (d : Bool) (z : W) (a : TotalAssignment) :
    CNF.evalTotal a (print d z)=true ↔
      (a 1=true ∧ a 0=(if d then true else a 2)) ∧ CNF.evalTotal a (rest z)=true := by
  rw [print,Pinned.eval_append,Bool.and_eq_true,head_test]

theorem tail {a b : TotalAssignment} (h : ∀ i, 2≤ i → a i=b i) (z : W) :
    CNF.evalTotal a (rest z)=true ↔ CNF.evalTotal b (rest z)=true := by
  have x (j : ℕ) (p : 2≤j) : skip j a=skip j b :=
    funext fun i => h (i+j) (by omega)
  have l : 2≤cut z := le_trans (by decide : 2≤3) (spacer _)
  simp only [rest,Pinned.eval_append,Bool.and_eq_true,TapeCuts.eval_shift,test,
    project,x _ l,x _ le_rfl,h 2 le_rfl]

theorem undo (d : Bool) : Function.Involutive (reflect d) := by
  intro a;funext i;unfold reflect;split <;> simp_all
theorem keep (d : Bool) (a : TotalAssignment) (i : ℕ) (p : 2≤ i) :
    reflect d a i=a i := by
  rw [reflect,ite_eq_right];unfold flipAt;omega

theorem translation (d : Bool) (z : W) (a : TotalAssignment) :
    CNF.evalTotal (reflect d a) (print d z)=true ↔ CNF.evalTotal a (old d z)=true := by
  rw [eval,tail (keep d a),keep d a 2 le_rfl]
  cases d
  · change _ ↔ CNF.evalTotal a (form true z)=true
    rw [same_tail,Pinned.eval_append,Bool.and_eq_true,NameSwap.htest]
    simp [reflect,flipAt,NameSwap.tap]
  change _ ↔ CNF.evalTotal a (plain z)=true
  rw [plain,Pinned.eval_append,Bool.and_eq_true,Spot.front]
  simp [reflect,flipAt,and_comm]

theorem either (d : Bool) (z : W) (a : TotalAssignment) :
    vertex (print d z) (reflect d a) ↔ vertex (old d z) a := by
  rw [vertex,vertex,translation,capacity]
  apply and_congr_left
  intro _
  refine forall_congr' fun i => forall_congr' fun l => ?_
  have low : 2≤width (print d z) := by
    rw [width,print,CNF.encode_append,List.length_append,head_size];omega
  rw [keep d a _ (low.trans l)]
end
end KnotRoundTrip.Next.Spot.Ordered
