import WholeBody

/-! Local coordinates Z,Y,X,S,marker,spare,then proof data.
A high observation with X=Y=1 exists exactly at an active SAT
challenge. When S=0 the entire square cannot be exposed. -/
namespace KnotRoundTrip.Next.Overall
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Elevator.Middle (board jobs col asks)
open scoped Classical
noncomputable section
variable {x y z w v : W} {i j k n : ℕ} {a : TotalAssignment} {d b : Bool}

namespace Expand
variable {φ : CNF}
open TapeCuts (skip)

def pins : CNF := [[Lit.negVar 1,Lit.pos 3,Lit.pos 3],[Lit.pos 3,Lit.pos 4,Lit.pos 4]]
def piece (d : Bool) (z : W) : CNF := Square.header d++(pins++core (challenge z))
def valid (d : Bool) (z : W) (a : TotalAssignment) :=
  Square.rule d (a 0) (a 1) (a 2) ∧ (a 1=true → a 3=true) ∧
  (a 3=true ∨ a 4=true) ∧ CNF.evalTotal a (core (challenge z))=true
theorem three (d : Bool) (z : W) : (piece d z).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with a|b
  · exact Square.typed d z _ (List.mem_append_left _ a)
  rcases List.mem_append.mp b with a|b
  · rcases List.mem_cons.mp a with rfl|k
    · rfl
    rw [List.mem_singleton.mp k];rfl
  exact CNF.to3Aux_is3CNF _ _ _ b
theorem controls (a : TotalAssignment) :
    CNF.evalTotal a pins=true ↔ (a 1=true → a 3=true) ∧ (a 3=true ∨ a 4=true) := by
  simp only [pins,CNF.evalTotal,Clause.evalTotal,List.all_cons,List.all_nil,List.any_cons,
    List.any_nil,Lit.evalTotal_negVar_internal,Lit.evalTotal_pos_internal]
  cases a 1 <;> cases a 3 <;> cases a 4 <;> decide
theorem logic (d : Bool) (z : W) (a : TotalAssignment) :
    CNF.evalTotal a (piece d z)=true ↔ valid d z a := by
  rw [piece,Pinned.eval_append,Pinned.eval_append,Bool.and_eq_true,Bool.and_eq_true,
    Square.test,controls,valid,and_assoc]

theorem shift (h : φ.Is3CNF) (l : 6≤n) {b : TotalAssignment}
    (m : a 3=false → b 3=false) (p : a 2=false → b 2=false)
    (q : ∀ i, 6≤ i → a i=b i)
    (r : CNF.evalTotal a (CNF.to3Aux n (family φ)).1=true) :
    CNF.evalTotal b (CNF.to3Aux n (family φ)).1=true := by
  induction φ generalizing n with
  | nil => rfl
  | cons c φ ih =>
    obtain ⟨k,tail_ok⟩ := CNF.is3CNF_cons.mp h
    rcases c with _|⟨x,_|⟨y,_|⟨z,t⟩⟩⟩
    · simp at k
    · simp at k
    · simp at k
    obtain rfl : t=[] := List.length_eq_zero_iff.mp (by simpa using k)
    have f (v : Lit) : Lit.evalTotal a (v.mapVar (·+6))=Lit.evalTotal b (v.mapVar (·+6)) :=
      Lit.evalTotal_eq_of_agree_internal _ (q _ (Nat.le_add_left 6 _))
    rw [split] at r ⊢
    obtain ⟨s,t,u,v⟩ := r
    rw [q _ l,f x] at s
    rw [q _ l,q (n+1) (by omega),f y] at t
    rw [q (n+1) (by omega),f z] at u
    exact ⟨s.imp_left m,t,u.imp_right (fun e => e.imp_right p),ih tail_ok (by omega) v⟩

theorem control (z : W) {b : TotalAssignment}
    (m : a 3=false → b 3=false) (p : a 2=false → b 2=false)
    (q : ∀ i, 6≤ i → a i=b i)
    (r : CNF.evalTotal a (core (challenge z))=true) :
    CNF.evalTotal b (core (challenge z))=true :=
  shift (typed z) (le_max_left _ _) m p q r

def dark : TotalAssignment := fun i => decide (i=4)
def bright : TotalAssignment := fun i => decide (i≠2 ∧ i≠4)
def sample (h : Bool) : TotalAssignment := fun i => decide (i=2 ∨ i=4 ∨ (i=0 ∧ h=true))
def full : TotalAssignment := fun i => decide (i≠2)
theorem basic (d : Bool) (z : W) :
    valid d z dark ∧ valid d z bright ∧ valid d z (sample false) ∧ valid d z full := by
  have l : 6≤start (challenge z) := le_max_left _ _
  have a : Square.rule d false false false := by simp [Square.rule]
  have b : Square.rule d true true false := by simp [Square.rule]
  have c : Square.rule d false false true := by simp [Square.rule]
  exact ⟨⟨a,fun h => (Bool.false_ne_true h).elim,.inr rfl,
    zero_tail (typed z) l rfl (fun i k => decide_eq_false (by omega))⟩,
    ⟨b,fun _ => rfl,.inl rfl,one_tail (typed z) l rfl (fun i k => decide_eq_true (by omega))⟩,
    ⟨c,fun h => (Bool.false_ne_true h).elim,.inr rfl,
      zero_tail (typed z) l rfl (fun i k => decide_eq_false (by omega))⟩,
    ⟨b,fun _ => rfl,.inl rfl,one_tail (typed z) l rfl (fun i k => decide_eq_true (by omega))⟩⟩

theorem each (d : Bool) (z : W) (i : ℕ) (v : Bool) :
    ∃ a, valid d z a ∧ a i=v ∧ ¬(a 2=true ∧ a 3=true) := by
  obtain ⟨p,q,r,s⟩ := basic d z
  by_cases e : i=2
  · subst i;cases v
    · exact ⟨_,p,rfl,by decide⟩
    exact ⟨_,r,rfl,by decide⟩
  by_cases f : i=4
  · subst i;cases v
    · exact ⟨_,q,rfl,by decide⟩
    exact ⟨_,p,rfl,by decide⟩
  cases v
  · exact ⟨_,p,decide_eq_false f,by decide⟩
  exact ⟨_,s,decide_eq_true e,by decide⟩
end Expand
end
end KnotRoundTrip.Next.Overall
