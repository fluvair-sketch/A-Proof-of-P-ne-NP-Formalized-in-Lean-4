import BTree
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A reader for an arbitrary signed meridian word. The top entry is
the difference of two counts of length-four scattered subsequences.
No promise of an ordered product W^k is needed. -/
namespace KnotRoundTrip.Next.Readout
open Brunnian (Column basis next magnus)
open Universal (value Word)
abbrev Tape := Word ℕ

def ways : ℕ → ℕ → Bool → Tape → ℕ
  | 0,_,b,_ => if b then 1 else 0
  | n+1,i,b,w =>
    ∑ j∈Finset.range w.length,
     ((if w[j]?=some (i,true) then ways n (i+1) b (w.drop (j+1)) else 0)+
      (if w[j]?=some (i,false) then ways n (i+1) (!b) (w.drop (j+1)) else 0))

theorem head (k i n : ℕ) (e b : Bool) (w : Tape) :
    ways (n+1) i b ((k,e)::w)=
      (if i=k then ways n (i+1) (if e then b else !b) w else 0)+ways (n+1) i b w := by
  rw [ways,List.length_cons,Finset.sum_range_succ']
  conv_rhs => rhs;rw [ways]
  simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,List.drop_succ_cons,
    List.drop_zero,Option.some.injEq,Prod.mk.injEq]
  by_cases h : k=i
  · subst k;cases e <;> simp [add_comm]
  cases e <;> simp [h,Ne.symm h]

def eval (w : Tape) (j i : ℕ) := value next w (basis j) i

theorem transfer (k j i : ℕ) (e : Bool) (w : Tape) :
    eval ((k,e)::w) j i=eval w j i+
      if i=k then (if e then eval w j (k+1) else -eval w j (k+1)) else 0 := by
  change Universal.factor next (k,e) (value next w (basis j)) i=_
  have n : k≠k+1 := by omega
  cases e <;> simp [Universal.factor,next,Brunnian.inv n,Brunnian.apply n,Brunnian.put,eval]
  all_goals split <;> simp

theorem upper (w : Tape) (i j : ℕ) (e : j<i) : eval w j i=0 := by
  induction w generalizing i with
  | nil =>
    change basis j i=0
    simp [basis,e.ne.symm]
  | cons a w ih =>
    rcases a with ⟨k,b⟩
    rw [transfer,ih _ e]
    by_cases h : i=k
    · subst k;rw [ite_eq_left rfl,ih _ (by omega)];simp
    rw [ite_eq_right h,add_zero]

theorem diagonal (w : Tape) (i : ℕ) : eval w i i=1 := by
  induction w with
  | nil => change basis i i=1;simp [basis]
  | cons a w ih =>
    rcases a with ⟨k,b⟩
    rw [transfer,ih]
    by_cases h : i=k
    · subst k;rw [ite_eq_left rfl,upper _ _ _ (by omega)];simp
    rw [ite_eq_right h,add_zero]

theorem arithmetic (w : Tape) (n i : ℕ) :
    eval w (i+n) i=(ways n i true w:ℤ)-(ways n i false w:ℤ) := by
  induction w generalizing n i with
  | nil =>
    cases n with
    | zero => rw [Nat.add_zero,diagonal];simp [ways]
    | succ n =>
      change basis (i+(n+1)) i=_
      simp [basis,ways]
  | cons u w ih =>
    rcases u with ⟨k,b⟩
    cases n with
    | zero => rw [Nat.add_zero,diagonal];simp [ways]
    | succ n =>
      rw [transfer,head,head,ih]
      by_cases h : i=k
      · subst k
        rw [ite_eq_left rfl,ite_eq_left rfl,ite_eq_left rfl,
          show i+(n+1)=(i+1)+n by omega,ih]
        cases b <;> simp <;> omega
      rw [ite_eq_right h,ite_eq_right h,ite_eq_right h]
      simp

theorem top (w : Tape) :
    magnus 4 w=(ways 4 0 true w:ℤ)-(ways 4 0 false w:ℤ) := arithmetic w 4 0
end KnotRoundTrip.Next.Readout
