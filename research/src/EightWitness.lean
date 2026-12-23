import CheckedMenu

/-! # An operational test on actual output sheets

The candidate is untrusted and outside the public solver input. At a
valid sheet the result is independent of both the chosen sheet and the
initial four flags. The meter is the previous two-read implementation.
-/
namespace EightWitness
open CheckedMenu LivePairs OnePoint FixedTests SelfClock DoubleCheck
open scoped Classical
noncomputable section

def bit (s : Finset Program) (q : Query) := decide (∃ a ∈ s, good a q)

def run (x : Four) (k l : Bool) := (List.replicate 8 l).foldl DoubleCheck.turn (x,k)

def mark (s : Finset Program) (q : Query) (w : Word) (x : Four) :=
  diff (run x (bit s q) (decide (Follow.Ext q w))).1 x = 1

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8000 in
theorem abstract_lap : ∀ (x : Four) (k l : Bool),
    diff (run x k l).1 x = 1 ↔ k=false ∧ l=true := by decide

theorem flag_miss (s : Finset Program) (q : Query) : bit s q=false ↔ miss s q := by
  simp [bit,miss]

theorem operational (s : Finset Program) (q : Query) (w : Word) (x : Four) :
    mark s q w x ↔ miss s q ∧ Follow.Ext q w := by
  rw [mark,abstract_lap,flag_miss,decide_eq_true_iff]

theorem every (s : Finset Program) (q : Query) :
    (∃ w x, mark s q w x) ↔ yes q ∧ ∀ w, Follow.Ext q w → ∀ x, mark s q w x := by
  constructor
  · rintro ⟨w,x,h⟩
    obtain ⟨m,e⟩ := (operational _ _ _ _).mp h
    exact ⟨⟨w,e⟩,fun v hv y => (operational _ _ _ _).mpr ⟨m,hv⟩⟩
  · rintro ⟨⟨w,h⟩,all⟩;exact ⟨w,zero,all w h zero⟩

theorem any_batch (D : Set Query) :
    (∀ a, ∃ q ∈ D, yes q ∧ ¬good a q) ↔
    ∀ s : Finset Program, ∃ q ∈ D, ∃ w, ∀ x, mark s q w x := by
  rw [CheckedMenu.finite];apply forall_congr';intro s
  constructor
  · rintro ⟨q,h,⟨w,v⟩,m⟩;exact ⟨q,h,w,fun x => (operational _ _ _ _).mpr ⟨m,v⟩⟩
  · rintro ⟨q,h,w,p⟩
    obtain ⟨m,v⟩ := (operational _ _ _ _).mp (p zero)
    exact ⟨q,h,⟨w,v⟩,m⟩
end
end EightWitness
