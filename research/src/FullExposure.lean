import MiddleExit
import FullBoard

/-! On this family the final *entire* 3-CNF string is compared.
Both sides have the same public quantifier and the same width, and
differ in the first address. A fixed P test separates them, whereas
the complete level-two views tolerate arbitrarily long finite suffix
histories. This is an unconditional control, not a P lower bound. -/
namespace Elevator.FullBoard
open Complexity LivePairs LiveFork FixedTests PNP.TriangleSimulation
open scoped Classical
noncomputable section

def copies : ℕ → ℕ
  | 0 => 4
  | n+1 => 64*copies n+132

theorem many (n : ℕ) : n+4≤copies n := by
  induction n with
  | zero => decide
  | succ n ih => rw [copies];omega

theorem clock (n : ℕ) : 88+42*copies n=2^(6*n+8) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,show 6*n.succ+8=6*n+8+6 by omega,Nat.pow_add,← ih,show 2^6=64 by rfl]
    omega

def frontRest (b : Bool) := (front b).encode.drop 4
def trace (r : ℕ) (b : Bool) : Query := ([true],frontRest b ++ (repeatRows r).encode)

theorem head (b : Bool) :
    (front b).encode=pair [true] (frontRest b) := by cases b <;> rfl

theorem literal (r : ℕ) (b : Bool) :
    packed (trace r b)=(output r b).encode := by
  rw [pattern,SAT.CNF.encode_append,head,packed,trace]
  exact (List.append_assoc _ _ _).symm

theorem blind (n h : ℕ) (le : h≤copies n) :
    Elevator.Context.past 2 h (trace (copies n) false) (trace (copies n) true) := by
  have a : (frontRest false).length=(frontRest true).length := by
    simp only [frontRest,List.length_drop,front_length]
  have size := clock n
  have l := many n
  have power : (packed (trace (copies n) false)).length+2=2^(6*n+8) := by
    rw [literal,length,← size];omega
  exact Margin.cone [true] (frontRest false) (frontRest true) (repeatRows (copies n)).encode
    (6*n+8) h a power (by omega) (by rw [row_length];omega)

theorem observed (n h : ℕ) (le : h≤copies n) (t : W) (short : t.length≤h) :
    signature 2 ((output (copies n) false).encode++t)=
      signature 2 ((output (copies n) true).encode++t) :=
  by
    have a := congrArg Prod.fst (blind n h le t short)
    rw [← literal,← literal,← Elevator.Context.plus_word,← Elevator.Context.plus_word]
    exact a

theorem complete_view (h N : ℕ) :
    ∃ r≥N, (output r false).Is3CNF ∧ (output r true).Is3CNF ∧
      (output r false).encode.length=(output r true).encode.length ∧
      (output r false).encode∉SAT.ThreeSAT.language ∧
      (output r true).encode∈SAT.ThreeSAT.language ∧
      (∀ t : W, t.length≤h → signature 2 ((output r false).encode++t)=
        signature 2 ((output r true).encode++t)) ∧
      (∀ b, (output r b).encode[72]?.getD false=b) ∧
      (∀ b, Middle.mode (input r b)=true) := by
  let n := h+N
  have l := many n
  have hr : 0<copies n := by omega
  exact ⟨copies n,by unfold n at *;omega,exact3 _,exact3 _,by rw [length,length],
    mt (opposite _ hr false).mp Bool.false_ne_true,(opposite _ hr true).mpr rfl,
    observed n h (by unfold n at *;omega),read72 _,fun b =>
      (Middle.parse Middle.both true (col b _) (col false _)).2.1⟩

theorem above_two : ∃ k, 2<k ∧ ∀ r>0,
    signature k (output r false).encode≠signature k (output r true).encode := by
  obtain ⟨D,p,t⟩ := visible
  obtain ⟨k,read⟩ := (FixedTests.test_iff _).mp p
  refine ⟨max 3 k,by omega,fun r hr eq => ?_⟩
  obtain ⟨drop,e⟩ := signature_refines (le_max_right 3 k)
  have a := (e _).symm.trans ((congrArg drop eq).trans (e _))
  have u : (output r false).encode∈D ↔ (output r true).encode∈D :=
    decide_eq_decide.mp (read.constant_on_types a)
  rw [t r hr,t r hr,opposite _ hr,opposite _ hr] at u
  exact Bool.false_ne_true (u.mpr rfl)

end
end Elevator.FullBoard
#print axioms Elevator.FullBoard.literal
#print axioms Elevator.FullBoard.complete_view
#print axioms Elevator.FullBoard.above_two
