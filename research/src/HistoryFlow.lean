import HistoryCode

/-!
The exact incremental cost of the pruned binary transcript at a cut.
Only steps where another compatible history is eliminated can be billed.
-/
namespace Elevator.History
open Complexity Finset PNP.ClockBridge PNP.TriangleSimulation
open KnotRoundTrip.Next Horizontal Horizontal.Frontier
open scoped Classical
noncomputable section
variable {A : Type} {P : OneHead}

def packets (label : Fin P.states → Word) (f : A → Trace P.states)
    (c : ℤ) (x : P.Config) (j : ℕ) :=
  (prune f [] (Tape.trail P c j x)).flatMap label

theorem next_packet (label : Fin P.states → Word) (f : A → Trace P.states)
    (c : ℤ) (x : P.Config) (j : ℕ) :
    packets (P:=P) label f c x (j+1) = packets (P:=P) label f c x j ++
      (if split P c f x j then label (P.next (orbit P.next j x)).control else []) := by
  have m : Tape.trail P c (j+1) x = Tape.trail P c j x ++
      if Tape.passes P (orbit P.next j x) c then [(P.next (orbit P.next j x)).control] else [] := by
    rw [concat]
    simp only [Tape.trail,Tape.passes]
    split <;> simp_all
  rw [packets,m,app,List.flatMap_append,packets,Frontier.split]
  simp only [List.nil_append]
  by_cases e : Tape.passes P (orbit P.next j x) c
  · rw [ite_eq_left e,and_iff_right e,prune,prune]
    split <;> simp
  · simp [e,prune]

theorem per_cut (label : Fin P.states → Word) (f : A → Trace P.states)
    (c : ℤ) (x : P.Config) (m : ℕ) :
    (packets (P:=P) label f c x m).length =
      ∑ j ∈ range m, if split P c f x j then (label (P.next (orbit P.next j x)).control).length else 0 := by
  induction m with
  | zero => simp [packets,Tape.trail,prune]
  | succ m ih =>
    rw [sum_range_succ,next_packet,List.length_append,ih]
    split <;> simp

variable {d : ℕ}
theorem at_most_one (P : OneHead) (loc : Fin d → ℤ) (inj : Function.Injective loc)
    (f : Fin d → A → Trace P.states) (x : P.Config) (j w : ℕ) :
    (∑ i, if split P (loc i) (f i) x j then w else 0) ≤ w := by
  by_cases a : ∃ i, split P (loc i) (f i) x j
  · obtain ⟨i,t⟩ := a
    rw [sum_eq_single_of_mem i (mem_univ _),ite_eq_left t]
    exact fun b _ ne => ite_eq_right fun z => ne (inj (Tape.unique z.1 t.1))
  · push Not at a
    simp [a]

theorem all_cuts (label : Fin P.states → Word) (loc : Fin d → ℤ)
    (inj : Function.Injective loc) (f : Fin d → A → Trace P.states) (x : P.Config) (m : ℕ) :
    (∑ i, (packets (P:=P) label (f i) (loc i) x m).length) ≤
      ∑ j ∈ range m, (label (orbit P.next (j+1) x).control).length := by
  simp_rw [per_cut]
  rw [sum_comm]
  refine sum_le_sum (fun j _ => ?_)
  rw [orbit_add P.next j 1]
  exact at_most_one P loc inj f x j _

end
end Elevator.History
#print axioms Elevator.History.next_packet
#print axioms Elevator.History.all_cuts
