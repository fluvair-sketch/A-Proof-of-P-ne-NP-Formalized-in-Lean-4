import FlagPrint
import FlagTickets

/-! The complete text is produced uniformly. On every ordinary
middle input outside the syntactically recognizable graph family,
use the original elevator expansion. Thus there is no promise on
which middle words may be supplied, including negative instances. -/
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

open Residue (decode)
open Elevator.Middle (rightBoard right_fast asks)

theorem indexed {m : W → ℕ} (h : UnaryFn m) (c : W → ℕ → Clause)
    (p : (fun z => CNF.encode [c (pairFst z) (pairSnd z).length])∈FP) :
    (fun z => CNF.encode ((List.range (m z)).map (c z)))∈FP := by
  refine mem_FP_of_eq (flatMap_range_mem_FP p h.mem_FP) ?_
  intro z
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
  generalize List.range (m z)=l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons,List.flatMap_cons,ih]
    exact (CNF.encode_append [c z i] _).symm

theorem pair_rows : (fun z => CNF.encode (pairs (graph z) z))∈FP := by
  apply TapeCuts.emit_array size_fp
    (fun z i => (List.range (graph z).size).map (check (graph z) z i))
  apply indexed (size_fp.comp pairFst_mem_FP)
    (fun a j => check (graph (pairFst a)) (pairFst a) (pairSnd a).length j)
  exact check_fp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
    (UnaryFn.index.comp pairFst_mem_FP) UnaryFn.index

theorem chain_rows : (fun z => CNF.encode ((List.range (graph z).size).map (rule (graph z) z)))∈FP :=
  indexed size_fp (fun z => rule (graph z) z) (rule_fp pairFst_mem_FP UnaryFn.index)

theorem apparatus : (fun z => CNF.encode (gadget (graph z) z))∈FP := by
  have b := Cobham.appendFn_mem_FP last_fp (Cobham.appendFn_mem_FP chain_rows pair_rows)
  refine mem_FP_of_eq b fun z => ?_
  rw [←CNF.encode_append,←CNF.encode_append];rfl

theorem uniform (d : Bool) : (fun z => text (graph z) d z)∈FP := by
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (Spot.Ordered.quick d) apparatus) fun z => ?_
  exact (CNF.encode_append _ _).symm

def marked (z : W) := z=board (decode z)
def print (d : Bool) (z : W) := if marked z then formula (graph z) d z else Elevator.Middle.expand z
def emit (d : Bool) (z : W) := (print d z).encode
def select (z : W) :=
  if marked z then Spot.Ordered.crown (emit false z) else LiftAnswers.solve z

theorem entry (w : W) : marked (board w) := by rw [marked,Residue.key]
theorem test_fp : FPPred marked := by
  have h := mem_FP_comp Residue.public_fp Spot.Free.board_fp
  exact Board.eq_fp id_mem_FP h

theorem emit_fp (d : Bool) : emit d∈FP := by
  refine mem_FP_of_eq (test_fp.ite_mem_FP (uniform d) right_fast) fun z => ?_
  rw [emit,print];split <;> rfl
theorem select_fp : select∈FP := by
  have h := mem_FP_comp (emit_fp false) Spot.Ordered.crown_fp
  exact test_fp.ite_mem_FP h LiftAnswers.solve_fp

theorem every (d : Bool) (z : W) : (print d z).Is3CNF := by
  rw [print];split
  · exact typed _ _ _
  exact Elevator.Middle.valid _

theorem length (d : Bool) (z : W) : (emit d z).length=(emit false z).length := by
  by_cases m : marked z
  · change (print d z).encode.length=(print false z).encode.length
    simp only [print,ite_eq_left m]
    exact (same_length _ _ _).trans (same_length _ _ _).symm
  simp only [emit,print,ite_eq_right m]

theorem source (d : Bool) (w : W) :
    emit d (board w)=text (graph (board w)) d (board w) := by
  rw [emit,print,ite_eq_left (entry w)];rfl

theorem answer (d : Bool) (z : W) : emit d z∈ThreeSAT.language ↔ asks z := by
  by_cases m : marked z
  · obtain ⟨w,rfl⟩ : ∃ w, z=board w := ⟨_,m⟩
    rw [source]
    exact iff_of_true (yes _ _ _) (NameSwap.panel_yes _)
  rw [emit,print,ite_eq_right m];exact Elevator.Middle.answer _

theorem selected (d : Bool) (z : W) : Thread.best (emit d z) (select z) := by
  rw [select]
  split
  · rename_i m
    have e : Spot.Ordered.crown (emit false z)=Spot.Ordered.crown (emit d z) := by
      simp only [Spot.Ordered.crown,Shores.span,length d]
    rw [e]
    obtain ⟨w,rfl⟩ : ∃ w, z=board w := ⟨_,m⟩
    rw [source]
    exact highest _ _ _
  rename_i m
  rw [emit,print,ite_eq_right m];exact LiftAnswers.selected _

end
end KnotRoundTrip.Next.Flags
