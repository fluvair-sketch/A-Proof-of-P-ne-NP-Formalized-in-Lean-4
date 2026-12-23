import LiftMask
import ReadEnd

/-!
Six question bits, a one-hot meeting door and one orientation bit,
each in an equal balanced tile. No answer is a parameter of the formula.
The proof works for arbitrarily many distinct lengths.
-/
namespace Elevator.Concrete
open Complexity Complexity.SAT LivePairs LiveFork FixedTests
open BalancedBlock (tile pack)
open scoped Classical
noncomputable section

def code (i : Fin 6) : World := (⟨i.val/2, by omega⟩, decide (i.val%2=1))
theorem onto : ∀ w : World, ∃ i, code i=w := by decide
def values (b : Spec) := List.ofFn fun i => b (serial (code i))
def marker (w : World) := List.ofFn fun d : Door => decide (w.1=d)
def raw (w : World) (b : Spec) := (values b ++ marker w) ++ [w.2]
def front (w : World) (b : Spec) := pack (raw w b)
theorem width (w : World) (b : Spec) : (front w b).length=40 := by
  simp [front,BalancedBlock.length,raw,values,marker,Door]

def group (i : Fin 6) : CNF :=
  let m := 25+4*(code i).1.val
  let y := 41+i.val
  let q := 1+4*i.val
  [[⟨false,m⟩,⟨!(code i).2,37⟩,⟨true,y⟩],
   [⟨false,y⟩,⟨false,q⟩,⟨true,40⟩],
   [⟨false,y⟩,⟨true,q⟩,⟨false,40⟩]]
def gates : CNF := (List.finRange 6).flatMap group
def pad (n : ℕ) : CNF := [[⟨true,0⟩,⟨false,0⟩,⟨true,2^(n+11)-1935⟩]]
def form (n : ℕ) : CNF := gates ++ pad n
def Q (n : ℕ) : Family := fun w b => ((form n).encode,front w b)

theorem three (n : ℕ) : (form n).Is3CNF := by
  intro c mem
  rcases List.mem_append.mp mem with old|new
  · obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp old
    simp only [group,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> rfl
  · rw [List.mem_singleton.mp new];rfl

theorem sizes (n : ℕ) : (form n).encode.length+22=2^(n+12) ∧
    4074 ≤ (form n).encode.length := by
  have a : gates.encode.length=3834 := by
    rw [CNF.length_encode]
    change ([group 0, group 1, group 2, group 3, group 4, group 5].flatten).foldr _ _ = _
    simp only [List.flatten_cons,List.flatten_nil,group,List.cons_append,List.nil_append,
      List.foldr_cons,List.foldr_nil,Clause.length_encode,Lit.encodeRaw_length]
    rfl
  have d : (pad n).encode.length = 14+2*(2^(n+11)-1935) := by
    simp only [pad,CNF.length_encode,Clause.length_encode,List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length]
    omega
  have le : 2048 ≤ 2^(n+11) :=
    (show 2048=2^11 by rfl).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [form,CNF.encode_append,List.length_append,a,d,show n+12=n+11+1 by omega,Nat.pow_succ 2 (n+11)]
  omega

theorem radius (n : ℕ) (w : World) (b : Spec) :
    (packed (Q n w b)).length+2 = 2^(n+13) := by
  change (pair (form n).encode (front w b)).length+2 = _
  rw [pair_length,width,show n+13=n+12+1 by omega,Nat.pow_succ]
  have := (sizes n).1
  omega

theorem readTile (x t : W) (j : ℕ) (h : j<x.length) :
    Assignment.get (pack x ++ t) (4*j+1)=x[j] := by
  induction x generalizing j with
  | nil => simp at h
  | cons b x ih =>
    have a : pack (b::x) = tile b ++ pack x := rfl
    cases j with
    | zero => cases b <;> rfl
    | succ j =>
      have len : (tile b).length=4 := by cases b <;> rfl
      simp only [List.length_cons] at h
      rw [Assignment.get,a,List.append_assoc,List.getElem?_append_right (by omega),len,
        show 4*j.succ+1-4=4*j+1 by omega,List.getElem_cons_succ]
      exact ih j (by omega)

theorem digit (x t : W) (j : ℕ) (h : j<x.length) :
    Assignment.get (pack x ++ t) (4*j+1) = (x[j]?).getD false := by
  rw [readTile _ _ _ h,List.getElem?_eq_getElem h];rfl

theorem reads (w : World) (b : Spec) (t : W) :
    let g := Assignment.get (front w b ++ t)
    (∀ i : Fin 6, g (1+4*i.val) = b (serial (code i))) ∧
    (∀ d : Door, g (25+4*d.val) = decide (w.1=d)) ∧ g 37=w.2 ∧
    ∀ j, g (40+j) = Assignment.get t j := by
  have h : (values b).length=6 := List.length_ofFn
  have m : (marker w).length=3 := List.length_ofFn
  have l : (raw w b).length=10 := by simp [raw,h,m]
  dsimp only
  refine ⟨fun i => ?_,fun d => ?_,?_,fun j => ?_⟩
  · rw [front,Nat.add_comm,digit _ _ _ (by omega)]
    rw [raw,List.getElem?_append_left (by rw [List.length_append,h,m];omega),
      List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)]
    simp only [values,List.getElem_ofFn];rfl
  · rw [front,show 25+4*d.val=4*(6+d.val)+1 by omega,digit _ _ _ (by omega)]
    rw [raw,List.getElem?_append_left (by rw [List.length_append,h,m];omega),
      List.getElem?_append_right (by omega)]
    rw [h,Nat.add_sub_cancel_left,List.getElem?_eq_getElem (by omega)]
    simp only [marker,List.getElem_ofFn];rfl
  · rw [front,show 37=4*9+1 by rfl,digit _ _ _ (by omega)]
    rw [raw,List.getElem?_append_right (by rw [List.length_append,h,m])]
    simp [h,m]
  · rw [Assignment.get,List.getElem?_append_right (by rw [width];omega),width,Nat.add_sub_cancel_left]
    rfl

theorem logic (n : ℕ) (x : W) :
    CNF.eval x (form n)=true ↔ ∀ i : Fin 6,
      (Assignment.get x (25+4*(code i).1.val)=true → Assignment.get x 37=(code i).2 →
        Assignment.get x (41+i.val)=true) ∧
      (Assignment.get x (41+i.val)=true → Assignment.get x 40=Assignment.get x (1+4*i.val)) := by
  have taut : CNF.eval x (pad n)=true := by
    simp only [pad,CNF.eval_cons,CNF.eval_nil,Clause.eval,List.any_cons,Lit.eval]
    cases Assignment.get x 0 <;> simp
  have each (i : Fin 6) :
      CNF.eval x (group i)=true ↔
        (Assignment.get x (25+4*(code i).1.val)=true → Assignment.get x 37=(code i).2 →
          Assignment.get x (41+i.val)=true) ∧
        (Assignment.get x (41+i.val)=true → Assignment.get x 40=Assignment.get x (1+4*i.val)) := by
    simp only [group,CNF.eval_cons,CNF.eval_nil,Clause.eval,List.any_cons,List.any_nil,Lit.eval]
    generalize Assignment.get x (25+4*(code i).1.val) = m
    generalize Assignment.get x 37 = r
    generalize (code i).2 = a
    generalize Assignment.get x (41+i.val) = y
    generalize Assignment.get x 40 = z
    generalize Assignment.get x (1+4*i.val) = q
    revert m r a y z q
    decide
  unfold form CNF.eval
  rw [List.all_append,show List.all (pad n) (Clause.eval x)=true from taut,Bool.and_true]
  simp only [gates,List.all_eq_true,List.mem_flatMap]
  constructor
  · intro h i
    apply (each i).mp
    exact List.all_eq_true.mpr fun c hc => h c ⟨i,List.mem_finRange _,hc⟩
  · rintro h c ⟨i,_,hc⟩
    exact List.all_eq_true.mp ((each i).mpr (h i)) _ hc

theorem semantic (n : ℕ) (w : World) (b : Spec) (t : W) :
    CNF.eval (front w b ++ t) (form n)=true ↔ ∀ i : Fin 6,
      (w=code i → Assignment.get t (1+i.val)=true) ∧
      (Assignment.get t (1+i.val)=true → Assignment.get t 0=b (serial (code i))) := by
  obtain ⟨q,m,r,y⟩ := reads w b t
  rw [logic]
  apply forall_congr'
  intro i
  rw [q,m,r,decide_eq_true_eq,show 41+i.val=40+(1+i.val) by omega,y,y 0]
  rw [Prod.ext_iff,and_imp]

end
end Elevator.Concrete
#print axioms Elevator.Concrete.sizes
#print axioms Elevator.Concrete.semantic
