import DenseLimit

/-! Quadratic control for the *two* printed columns of the very same
middle board. All the middle instances are YES. Here the second
column, rather than SAT hardness, controls admission of zero. -/
namespace KnotRoundTrip.Next.Columns
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open KnotRoundTrip.Next.Dense (Vec)
open scoped Classical
noncomputable section
variable {n : ℕ}

def row (b : Bool) : Clause := [Lit.negVar 0,⟨b,0⟩,⟨!b,0⟩]
def letter (b : Bool) := CNF.encode [row b]
def opposite (b : Bool) : W :=
  [false,false,false,false,!b,false,false,false,b,false,false,false,false,false]
def left (u : Vec n) := (List.ofFn u).flatMap letter
def middle (n : ℕ) := (List.replicate n false).flatMap letter
def right (v : Vec n) := (List.ofFn v).flatMap opposite
def first (u : Vec n) := left u ++ middle n
def second (v : Vec n) := right v ++ List.replicate (14*n) false
def whole (u v : Vec n) := question both false (first u) (second v)

def pass (l r : W) := ∀ i<l.length, ¬(read l i=true ∧ read r i=true)
theorem split (l r a b : W) (e : l.length=r.length) :
    pass (l++a) (r++b) ↔ pass l r ∧ pass a b := by
  have low (i) (h : i<l.length) :
      read (l++a) i=read l i ∧ read (r++b) i=read r i := by
    simp only [Elevator.Middle.read,List.getElem?_append_left h,
      List.getElem?_append_left (h.trans_eq e),and_self]
  have high (i) : read (l++a) (l.length+i)=read a i ∧ read (r++b) (l.length+i)=read b i := by
    simp only [Elevator.Middle.read,List.getElem?_append_right (Nat.le_add_right l.length i),
      List.getElem?_append_right (show r.length≤l.length+i by omega),Nat.add_sub_cancel_left,
      show l.length+i-r.length=i by omega,and_self]
  constructor
  · intro h
    constructor
    · intro i t
      have m := h i (by rw [List.length_append];omega)
      rwa [(low i t).1,(low i t).2] at m
    intro i t
    have m := h (l.length+i) (by rw [List.length_append];omega)
    rwa [(high i).1,(high i).2] at m
  rintro ⟨p,q⟩ i h
  rw [List.length_append] at h
  by_cases a' : i<l.length
  · rw [(low i a').1,(low i a').2];exact p _ a'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt a')
  rw [(high j).1,(high j).2];exact q j (by omega)

theorem bit (a b : Bool) : pass (letter a) (opposite b) ↔ a=b := by
  have e : pass (letter a) (opposite b) ↔
      ∀ i : Fin 14, ¬(read (letter a) i.val=true ∧ read (opposite b) i.val=true) :=
    ⟨fun h i => h i.val i.isLt,fun h i t => h ⟨i,t⟩⟩
  rw [e];cases a <;> cases b <;> decide

theorem columns (u v : Vec n) : pass (left u) (right v) ↔ u=v := by
  unfold left right
  induction n with
  | zero => exact iff_of_true (by simp [pass]) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.flatMap_cons,List.flatMap_cons,
      split (letter (u 0)) (opposite (v 0)) _ _ rfl,bit,ih]
    constructor
    · rintro ⟨e,h⟩;funext i
      cases i using Fin.cases with
      | zero => exact e
      | succ i => exact congrFun h i
    rintro rfl;exact ⟨rfl,rfl⟩

theorem span (f : Bool → W) (h : ∀ b,(f b).length=14) (l : W) :
    (l.flatMap f).length=14*l.length := by
  induction l with
  | nil => rfl
  | cons b t ih => rw [List.flatMap_cons,List.length_append,h,ih,List.length_cons];omega

theorem lengths (u v : Vec n) :
    (left u).length=14*n ∧ (right v).length=14*n ∧ (middle n).length=14*n ∧
    (first u).length=28*n ∧ (second v).length=28*n := by
  have a := span letter (fun _ => rfl)
  have b := span opposite (fun _ => rfl)
  simp only [first,second,left,right,middle,List.length_append,a,b,List.length_ofFn,
    List.length_replicate]
  exact ⟨True.intro,True.intro,True.intro,by ring,by ring⟩

theorem compare (u v : Vec n) : pass (first u) (second v) ↔ u=v := by
  obtain ⟨a,b,_⟩ := lengths u v
  rw [first,second,split _ _ _ _ (a.trans b.symm),columns]
  apply and_iff_left
  intro i _ t
  have h := t.2
  rw [Elevator.Middle.read,List.getElem?_replicate] at h
  split at h <;> contradiction

end
end KnotRoundTrip.Next.Columns
