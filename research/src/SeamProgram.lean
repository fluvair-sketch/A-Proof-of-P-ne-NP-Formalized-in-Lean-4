import SeamBest

/-! One real public input, one answer function, even at the
highest address. This machine may read the entire current board
and run any legal computation. Its argument contains no original
formula and no choice of the returned presentation. -/
namespace KnotRoundTrip.Next.Seam
open Flags (Graph base blend unit model high slack face)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Spot.Free (board)
open Chambers (width vertex)
open Chambers.Geo (corner cube)
open Spot (proj)
open Flags (wire site read insertAt)
variable {G : Graph} {d : Bool} {w z v : W} {p q r y : Space} {i j : ℕ}

open BarrierRoundTrip.Positive (pack validPacket exhaustive all_by_max)
open BarrierRoundTrip.Positive.Lap (RunsOn)
open Spot.Ordered (reply crown)
open Elevator.Middle (asks rawQuestion)

def family (x : W) := ∃ G d w, x=text G d (board w)
theorem runs : RunsOn family (reply crown) :=
  Spot.Ordered.runs Spot.Ordered.crown_fp (by rintro _ ⟨G,d,w,rfl⟩;exact peak _ _ _)

def offer (v : W) := pack (pairSnd v) (top (pairFst v))
def solve (v : W) :=
  if validPacket (emit false (pairFst v)) (pairSnd v) (offer v) then offer v else []
theorem fast_solve : solve∈FP := by
  have h := mem_FP_comp pairFst_mem_FP top_fp
  have o : offer∈FP := Positive.pack_fp pairSnd_mem_FP h
  exact (Positive.valid_fp (mem_FP_comp pairFst_mem_FP (fast false)) pairSnd_mem_FP o).ite_mem_FP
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

theorem match_word (d : Bool) (w a : W) :
    solve (pair (board w) a)=reply crown (pair (emit d (board w)) a) := by
  have k : Thread.best (emit d (board w)) (crown (emit d (board w))) := by
    rw [entry];exact peak _ _ _
  have m := (Thread.max_unique _).unique (best_all d (board w)) k
  have u := result (board w) a d
  rw [Spot.Ordered.spec k,←m]
  split
  · rename_i e
    simp only [solve,offer,pairFst_pair,pairSnd_pair]
    rw [ite_eq_left (all_by_max (best_all false _) ((answer_eq _ _ _).mpr e)).1]
  exact u.1.mpr (by assumption)

theorem visible_query (z a : W) :
    (Positive.yes (emit false z) a ↔ Positive.yes (emit true z) a) ∧
    ∀ d, (solve (pair z a)=[] ↔ ¬Positive.yes (emit d z) a) ∧
      (Positive.yes (emit d z) a → exhaustive (emit d z) a (solve (pair z a))) :=
  ⟨answer_eq _ _ _,result _ _⟩

theorem raw (q t : W) (d : Bool) :
    rawQuestion q t ↔ emit d (Elevator.Middle.compress (pair q t))∈ThreeSAT.language := by
  rw [Elevator.Middle.independent_result.2.2.2.2.2 q t,
    Elevator.Middle.rightBoard,Elevator.Middle.answer,decision]

end
end KnotRoundTrip.Next.Seam
