import SingleReply

/-! A completely affirmative family. Repeat a tautology n times,
then require x. The auxiliary bits are those of the actual printed
split and are counted in the physical witness. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Gate (marks address selected mode)
open scoped Classical ContinuousMap
noncomputable section
variable {s t h x y l b d : Bool} {a u v : TotalAssignment} {z w : Bits} {i j : ℕ}

namespace Edit
variable {n k : ℕ}
open Overall.Expand (family guard start)

def copy : Clause := [Lit.pos 0,Lit.negVar 0,Lit.negVar 0]
def last : Clause := [Lit.pos 0,Lit.pos 0,Lit.pos 0]
def input (n : ℕ) : CNF := List.replicate n copy ++ [last]
def page (n : ℕ) := Tandem.middle (input n).encode
def beginAt (n : ℕ) := start (input n)

theorem step (n : ℕ) : input (n+1)=copy::input n := by simp [input,List.replicate_succ]
theorem unroll (n i : ℕ) : (CNF.to3Aux i (input n)).1=input n := by
  induction n generalizing i with
  | zero => simp [input,last,CNF.to3Aux,Clause.to3CNF]
  | succ n ih =>
    rw [step,CNF.to3Aux]
    simp [ih,copy,Clause.to3CNF]
theorem sizes (n : ℕ) :
    (input n).encode.length=14*(n+1) ∧
    (family (input n)).encode.length=68*(n+1) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [step]
    change (CNF.encode (copy :: input n)).length=_ ∧
      (CNF.encode (guard copy :: family (input n))).length=_
    simp only [CNF.encode_cons,List.length_append,show copy.encode.length=12 from rfl,
      show (guard copy).encode.length=66 from rfl,List.length_cons,List.length_nil,ih.1,ih.2]
    omega
theorem large (n : ℕ) : beginAt n=68*(n+1)+1 := by
  rw [beginAt,start,(sizes n).2,max_eq_right (by omega)]
theorem board (n : ℕ) :
    Overall.clean (page n) ∧ Overall.N (page n)=14*(n+1) ∧
      (page n).length=12+42*(n+1) ∧ Overall.Expand.challenge (page n)=input n := by
  have h := Overall.yes (input n).encode
  refine ⟨(Overall.viable _).mpr h,?_,?_,?_⟩
  · rw [page,Tandem.middle,Overall.hit,Overall.fixed_length,(sizes n).1]
  · rw [page,Tandem.middle,Overall.word_size,Overall.exact_size,(sizes n).1]
    omega
  rw [Overall.Expand.challenge,page,Tandem.middle,Overall.hit,Overall.fixed,(Overall.actual _ _).1]
  apply CNF.encode_injective
  rw [←Elevator.Screen.encode,ThreeSAT.reduction,CNF.decode?_encode]
  simp only [unroll]

end Edit

end
end KnotRoundTrip.Next.Shore.Apex.Single
