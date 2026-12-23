import FencePrice

/-! Two fixed expansions and one optimal common response. The
program sees the entire public board and the question only. -/
namespace KnotRoundTrip.Next.Fence
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open PNP.ClockBridge PNP.TriangleSimulation
open Finset
open scoped Classical
noncomputable section

open Spot.Free (board)
open Spot.Ordered (crown)
open Elevator.Middle (rawQuestion asks)
open Thread (best candidate)
open Seam (text identical peak present typed)
open Shores (span)
open BarrierRoundTrip.Positive (pack validPacket exhaustive all_by_max)

def top (z : W) :=
  if Flags.marked z then crown (emit false z) else LiftAnswers.solve z

theorem entry (d : Bool) (w : W) :
    emit d (board w)=text (source (board w)) d (board w) := by rw [emit,raw];rfl

theorem equal_len (d : Bool) (z : W) : (emit d z).length=(emit false z).length := by
  rw [emit,emit,print,print];split
  · exact identical _ _ _
  rfl
theorem compiler (d : Bool) : emit d∈FP := by
  refine mem_FP_of_eq (Flags.test_fp.ite_mem_FP (grown_fp d) Elevator.Middle.right_fast)
    fun z => ?_
  rw [emit,print];split <;> rfl
theorem top_fp : top∈FP := by
  have h := mem_FP_comp (compiler false) Spot.Ordered.crown_fp
  exact Flags.test_fp.ite_mem_FP h LiftAnswers.solve_fp

theorem exact_three (d : Bool) (z : W) : (print d z).Is3CNF := by
  rw [print];split
  · exact typed _ _ _
  exact Elevator.Middle.valid _
theorem decision (d : Bool) (z : W) : emit d z∈ThreeSAT.language ↔ asks z := by
  by_cases t : Flags.marked z
  · obtain ⟨w,rfl⟩ : ∃ w, z=board w := ⟨_,t⟩
    rw [entry];exact iff_of_true (present _ _ _) (NameSwap.panel_yes _)
  rw [emit,print,ite_eq_right t];exact Elevator.Middle.answer _

theorem best_all (d : Bool) (z : W) : best (emit d z) (top z) := by
  rw [top];split
  · rename_i m
    have q : crown (emit false z)=crown (emit d z) := by simp only [crown,span,equal_len d]
    rw [q]
    obtain ⟨w,rfl⟩ : ∃ w, z=board w := ⟨_,m⟩
    rw [entry];exact peak _ _ _
  rename_i m
  rw [emit,print,ite_eq_right m];exact LiftAnswers.selected _

theorem answer_eq (z a : W) (d : Bool) :
    Positive.yes (emit false z) a ↔ Positive.yes (emit d z) a := by
  rw [Positive.accepts (best_all false _),Positive.accepts (best_all d _),span,span,equal_len d]
def offer (v : W) := pack (pairSnd v) (top (pairFst v))
def solve (v : W) :=
  if validPacket (emit false (pairFst v)) (pairSnd v) (offer v) then offer v else []
theorem fast_solve : solve∈FP := by
  have h := mem_FP_comp pairFst_mem_FP top_fp
  have o : offer∈FP := Positive.pack_fp pairSnd_mem_FP h
  exact (Positive.valid_fp (mem_FP_comp pairFst_mem_FP (compiler false)) pairSnd_mem_FP o).ite_mem_FP
    o (constFn_mem_FP [])

theorem result (z a : W) (d : Bool) :
    let x := emit d z
    (solve (pair z a)=[] ↔ ¬Positive.yes x a) ∧
    (Positive.yes x a → exhaustive x a (solve (pair z a))) := by
  have e : validPacket (emit false z) a (pack a (top z)) ↔ Positive.yes (emit d z) a :=
    (Iff.intro (fun t => (Positive.projection _ _).mp ⟨_,t⟩)
      (fun t => (all_by_max (best_all false z) t).1)).trans (answer_eq z a d)
  simp only [solve,offer,pairFst_pair,pairSnd_pair]
  split
  · rename_i h
    exact ⟨iff_of_false (Positive.Lap.nonempty h) (not_not.mpr (e.mp h)),
      fun v => all_by_max (best_all _ _) v⟩
  rename_i h
  have n := mt e.mpr h
  exact ⟨iff_of_true rfl n,fun v => (n v).elim⟩

theorem original (q t : W) (d : Bool) :
    rawQuestion q t ↔ emit d (Elevator.Middle.compress (pair q t))∈ThreeSAT.language := by
  rw [Elevator.Middle.independent_result.2.2.2.2.2 q t,
    Elevator.Middle.rightBoard,Elevator.Middle.answer,decision]

end
end KnotRoundTrip.Next.Fence
