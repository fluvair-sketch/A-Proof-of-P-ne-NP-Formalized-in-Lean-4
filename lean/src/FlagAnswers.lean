import FlagBuild

/-! A total FP response on every (middle panel, address) pair.
The program uses no choice of presentation. It need not recompute
the source or know whether the input arrived by compression. -/
namespace KnotRoundTrip.Next.Flags
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width vertex)
open Chambers.Geo (Space cube corner)
open Spot (spare proj cut)
open Spot.Ordered (code)
open unitInterval
open scoped Classical
noncomputable section
variable {G : Graph} {z w : W} {d : Bool} {x y p : Space} {i j : ℕ} {a : TotalAssignment}
open TapeCuts (skip)
open Spot (project rest data)
open Spot.Free (board)

open BarrierRoundTrip.Positive (pack validPacket exhaustive all_by_max)
open BarrierRoundTrip.Positive.Lap (RunsOn)
open Spot.Ordered (reply)
open Elevator.Middle (asks compress rawQuestion)

def sourceFamily (x : W) := ∃ G d w, x=text G d (board w)
theorem runs : RunsOn sourceFamily (reply Spot.Ordered.crown) :=
  Spot.Ordered.runs Spot.Ordered.crown_fp (by rintro _ ⟨G,d,w,rfl⟩;exact highest _ _ _)

def offer (v : W) := pack (pairSnd v) (select (pairFst v))
def solve (v : W) :=
  if validPacket (emit false (pairFst v)) (pairSnd v) (offer v) then offer v else []
theorem fast : solve∈FP := by
  have h := mem_FP_comp pairFst_mem_FP select_fp
  have o : offer∈FP := Positive.pack_fp pairSnd_mem_FP h
  exact (Positive.valid_fp (mem_FP_comp pairFst_mem_FP (emit_fp false)) pairSnd_mem_FP o).ite_mem_FP
    o (constFn_mem_FP [])

theorem horizontal (z a : W) (d : Bool) :
    Positive.yes (emit false z) a ↔ Positive.yes (emit d z) a := by
  rw [Positive.accepts (selected false _),Positive.accepts (selected d _),Shores.span,
    Shores.span,length d]

theorem result (z a : W) (d : Bool) :
    let x := emit d z
    (solve (pair z a)=[] ↔ ¬Positive.yes x a) ∧
    (Positive.yes x a → exhaustive x a (solve (pair z a))) := by
  have e : validPacket (emit false z) a (pack a (select z)) ↔ Positive.yes (emit d z) a :=
    (Iff.intro (fun t => (Positive.projection _ _).mp ⟨_,t⟩)
      (fun t => (all_by_max (selected false z) t).1)).trans (horizontal z a d)
  simp only [solve,offer,pairFst_pair,pairSnd_pair]
  split
  · rename_i h
    exact ⟨iff_of_false (Positive.Lap.nonempty h) (not_not.mpr (e.mp h)),
      fun v => all_by_max (selected _ _) v⟩
  rename_i h
  have n := mt e.mpr h
  exact ⟨iff_of_true rfl n,fun v => (n v).elim⟩

theorem same (d : Bool) (w a : W) :
    solve (pair (board w) a)=reply Spot.Ordered.crown
      (pair (emit d (board w)) a) := by
  have m : select (board w)=Spot.Ordered.crown (emit d (board w)) :=
    (Thread.max_unique _).unique (selected _ _) ((source d w).symm ▸ highest _ _ _)
  have u := result (board w) a d
  rw [Spot.Ordered.spec (show Thread.best (emit d (board w)) (Spot.Ordered.crown (emit d (board w))) by
    rw [source];exact highest _ _ _),←m]
  split
  · rename_i e
    simp only [solve,offer,pairFst_pair,pairSnd_pair]
    rw [ite_eq_left (all_by_max (selected false _) ((horizontal _ _ _).mpr e)).1]
  exact u.1.mpr (by assumption)

theorem decision :
    NPComplete Elevator.Middle.original ∧ Elevator.Middle.language∈P ∧
    (compress∈FP ↔ P=NP) ∧ (∀ d, emit d∈FP) ∧ select∈FP ∧ solve∈FP ∧
    (∀ q t d, rawQuestion q t ↔ emit d (compress (pair q t))∈ThreeSAT.language) ∧
    ∀ z a d, Thread.best (emit d z) (select z) ∧
      (solve (pair z a)=[] ↔ ¬Positive.yes (emit d z) a) ∧
      (Positive.yes (emit d z) a → exhaustive (emit d z) a (solve (pair z a))) := by
  obtain ⟨m,p,c,_,_,h⟩ := Elevator.Middle.independent_result
  refine ⟨m,p,c,emit_fp,select_fp,fast,fun q t d => ?_,fun z a d => ⟨selected d z,result z a d⟩⟩
  rw [h,Elevator.Middle.rightBoard,Elevator.Middle.answer,answer]

end
end KnotRoundTrip.Next.Flags
