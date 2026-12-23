import LiftStop
import LiftThreshold

/-! The alarm is the first depth at which the four public reports
(including the immediate children) cease to agree. It is not the
running time of a deciding Turing machine. -/
namespace Elevator.Sample
open Complexity LivePairs LiveFork FixedTests
open BalancedBlock (tile)
open Ticket (stamp bits entry base group Four)
open scoped Classical
noncomputable section

def stem (w : World) :=
  tile (stamp w).1 ++ tile (stamp w).2.1 ++ [false,(stamp w).2.2]
def digit (w : World) := !(stamp w).2.2
def rest (n : ℕ) := false::cap n
def e (n : ℕ) := 4*M n+1

theorem stem_len (w : World) : (stem w).length=10 := by
  exact (by decide : ∀ u : World, (stem u).length=10) w
theorem rest_len (n : ℕ) : (rest n).length=e n := by simp [rest,cap,e]
theorem form_p (n : ℕ) (w : World) :
    p n w=stem w++[digit w]++rest n := by
  simp only [p,BalancedBlock.pack,bits,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    stem,digit,List.append_assoc,rest]
  cases (stamp w).2.2 <;> rfl

theorem slack (n : ℕ) : 4*((rest n).length+2)≤2^(n+12) := by
  rw [rest_len,e,scale];have := lower n;omega

theorem clock (n h N : ℕ) : Four 2 h N (form n) (p n) ↔ h≤e n ∧ N≤L n := by
  constructor
  · intro a
    have here : base∈group := Finset.mem_insert_self _ _
    have other : turn base∈group := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hist := a.past _ here _ other
    have pow := radius n base
    rw [form_p] at pow
    simp only [entry,form_p] at hist
    have up := (Echo.stop (a:=stem base) (b:=stem (turn base)) (u:=digit base)
      (v:=digit (turn base)) (by rw [stem_len,stem_len]) (by decide)
      pow (slack n) h).mp hist
    rw [rest_len] at up
    exact ⟨up,a.long.trans_eq (width _ _)⟩
  · rintro ⟨short,size⟩
    refine ⟨syntax_ok n,by rw [width];exact size,fun w _ => named n w,
      fun u _ v _ => physical n u v,fun u _ v _ => ?_⟩
    simp only [entry,form_p]
    have pow := radius n u
    rw [form_p] at pow
    have space := slack n
    rw [rest_len] at space
    exact Margin.cone _ _ _ _ (n+12) h (by simp only [List.length_append,stem_len,List.length_cons,List.length_nil])
      pow (by omega) (by rw [rest_len];exact short)

theorem boundary (n k h N : ℕ) (lo : 2≤k) :
    Four k h N (form n) (p n) ↔ k=2 ∧ h≤4*M n+1 ∧ N≤12+4*M n := by
  constructor
  · intro a
    have start : Four k 0 0 (form n) (p n) :=
      ⟨a.three,Nat.zero_le _,a.names,a.shape,fun u hu v hv t ht =>
        a.past u hu v hv t (le_trans ht (Nat.zero_le _))⟩
    have eq := le_antisymm ((exact_level n k 0 0 (Nat.zero_le _) (Nat.zero_le _)).mp start) lo
    subst k
    exact ⟨rfl,(clock n h N).mp a⟩
  · rintro ⟨rfl,t⟩
    exact (clock _ _ _).mpr t

theorem ratio (n : ℕ) :
    (packed (entry (form n) (p n) base)).length+2=64*(e n-1) := by
  change (pair (form n).encode (p n base)).length+2=_
  rw [radius,scale,e];omega
end
end Elevator.Sample
#print axioms Elevator.Sample.boundary
#print axioms Elevator.Sample.ratio
