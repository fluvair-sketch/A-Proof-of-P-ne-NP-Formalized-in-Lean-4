import Antagonist

/-! # The repair bit determines both the next move and the next repair

Time order: recompute the pooled bit, apply the old four-contact word,
then if that bit was zero submit the same fixed new proposal. No request
for a proposed answer is made on a one. No positive result is forgotten.
-/
namespace SelfClock
abbrev Four := Bool × Bool × Bool × Bool
abbrev State := Four × Bool

def flag (k : Bool) (x : Four) := x.2.1 || x.2.2.1 || k

def move (b : Bool) (x : Four) : Four := (x.2.1,x.2.2.1,x.2.2.2,x.1 ^^ b)

def tick (k : Bool) (x : Four) := move (flag k x) x

def untick (k : Bool) (y : Four) : Four :=
  (y.2.2.2 ^^ (y.1 || y.2.1 || k),y.1,y.2.1,y.2.2.1)

def advance (l : Bool) (s : State) : State :=
  (tick s.2 s.1,s.2 || (!(flag s.2 s.1) && l))

def diff (x y : Four) :=
  (x.1 ^^ y.1).toNat + (x.2.1 ^^ y.2.1).toNat +
  (x.2.2.1 ^^ y.2.2.1).toNat + (x.2.2.2 ^^ y.2.2.2).toNat

def zero : Four := (false,false,false,false)
def negate (x : Four) : Four := (!x.1,!x.2.1,!x.2.2.1,!x.2.2.2)

theorem inverse (k : Bool) (x : Four) : untick k (tick k x) = x ∧ tick k (untick k x) = x := by
  simp [tick,untick,move,flag]

theorem permanent (x : Four) : (tick true)^[4] x = negate x := by
  simp [Function.iterate_succ_apply',tick,move,flag,negate]

theorem eight (x : Four) : (tick true)^[8] x = x := by
  rw [show 8=4+4 by rfl,Function.iterate_add_apply,permanent,permanent];simp [negate]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fifteen : ∀ x : Four, (tick false)^[15] x=x := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exact_period : ∀ x : Four,
    (x≠zero → (tick false)^[3] x≠x ∧ (tick false)^[5] x≠x) ∧ (tick true)^[4] x≠x := by decide

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eight_contrast : ∀ x : Four, (tick false)^[8] x=(tick true)^[8] x ↔ x=zero := by decide

/- The first actual zero occurs in the first eight contacts with the
pooled guard (i.e., eight macros). A success on that occasion makes the
remaining guards one. The initial all-zero state is included. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem triggered : ∀ x : Four,
    let s := (advance true)^[8] (x,false)
    s.2=true ∧ diff x s.1=1 := by decide

theorem unchanged (k l : Bool) (x : Four) (h : ¬(k=false ∧ l=true)) (n : ℕ) :
    (advance l)^[n] (x,k) = ((tick k)^[n] x,k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply',advance]
    cases k <;> cases l <;> simp_all

theorem mult {X : Type} (f : X → X) (a : ℕ) (p : ∀ x, f^[a] x=x) (n : ℕ) (x : X) :
    f^[a*n] x=x := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,Function.iterate_add_apply,p,ih]

theorem ordinary (k : Bool) (x : Four) : (tick k)^[120] x=x := by
  cases k
  · exact mult (tick false) 15 fifteen 8 x
  · exact mult (tick true) 8 eight 15 x

theorem stable_tail (l : Bool) (s : State) (yes : s.2=true) : (advance l)^[112] s=s := by
  obtain ⟨x,k⟩ := s;change k=true at yes;subst k
  rw [unchanged true l x (by simp),show 112=8*14 by rfl,mult (tick true) 8 eight]

/-- The endpoint differs in precisely one coordinate if and only if the
new trial succeeds where the old batch did not. There is no phase input. -/
theorem echo (x : Four) (k l : Bool) :
    let s := (advance l)^[120] (x,k)
    s.2=(k || l) ∧ (if k=false ∧ l=true then diff x s.1=1 else s.1=x) := by
  dsimp only
  by_cases h : k=false ∧ l=true
  · obtain ⟨rfl,rfl⟩ := h
    have hh := triggered x
    rw [show 120=112+8 by rfl,Function.iterate_add_apply,stable_tail true _ hh.1]
    exact ⟨hh.1,by simpa using hh.2⟩
  · rw [unchanged k l x h,ordinary,ite_eq_right h]
    cases k <;> cases l <;> simp_all
end SelfClock
