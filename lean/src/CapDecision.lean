import CapFocus

/-! The intrinsic topological questions on real, positive compressed
boards. They include no marked witness in the input. -/
namespace KnotRoundTrip.Next.Overall.Cap
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (inside join core challenge pins links)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j n : ℕ} {d r : Bool} {p q : Space}
open Chambers.Geo (line between along pick round)
open Fold (display)
open Seam (travel)
variable {U V : Set ℕ} {A : Set Space} {φ : CNF}

open Fold (trigger)
open Fold.Leaf (canonical canonical_iff exhibit)
def hardFiber : Language := {z | canonical z ∧ ∃! q, exceptional z q}
def hardSpace : Language := {z | canonical z ∧ ¬ContractibleSpace ↥(cube (Expand.form true z))}
def refilled : Language := {z | canonical z ∧ ¬ContractibleSpace ↥(cube (form true z))}
def test (z : W) := if canonical z then Elevator.Middle.col false z else Twin.impossible

theorem label (z : W) : z∈hardFiber ↔ canonical z ∧ trigger z :=
  and_congr_right (fun h => anomaly ((canonical_iff _).mp h).1)
theorem coincide : hardSpace=hardFiber := by
  ext z
  rw [label]
  exact and_congr_right fun h => unfilled ((canonical_iff _).mp h).1 h.2.2.1
theorem vanish : refilled=∅ :=
  Set.eq_empty_of_forall_notMem fun _ p => p.2 (contract p.1.2.2.1 _)

theorem transported (u v : W) (d : Bool) :
    exhibit u v d∈hardSpace ↔ u∈SAT.language ∧ (d=true ∨ v∈SAT.language) := by
  rw [coincide,label,and_iff_right (Fold.Leaf.natural _ _ _),Fold.Leaf.turns]

theorem complete : NPComplete hardFiber ∧ NPComplete hardSpace ∧ refilled=∅ := by
  have p : test∈FP := Fold.Leaf.recognized.ite_mem_FP
    (Elevator.Middle.col_fp false) (constFn_mem_FP _)
  have e : hardFiber=test ⁻¹' SAT.language := by
    ext z
    rw [label,Set.mem_preimage,test]
    split
    · rename_i t;rw [and_iff_right t,trigger,and_iff_right t.2.2.1]
    rename_i t;exact iff_of_false (fun h => t h.1) Twin.no
  have k : NPComplete hardFiber := by
    refine ⟨by rw [e];exact mem_NP_preimage p SAT.language_mem_NP,
      SAT.NPHard_language.of_reduction ⟨_,Fold.Leaf.exhibit_fp true id_mem_FP (constFn_mem_FP []),
        fun u => ?_⟩⟩
    rw [←coincide,transported];simp
  exact ⟨k,coincide.symm ▸ k,vanish⟩

theorem readings (z : W) (h : canonical z) :
    (∃! q, exceptional z q) ↔ ¬Thread.best (emit true z) (Fold.anchor z) := by
  rw [anomaly ((canonical_iff _).mp h).1,greatest,Fold.cold,not_not]
theorem intrinsic (h : z∈Fold.Row.legal) :
    (∃! q, exceptional z q) ↔ Fold.Leaf.phase z :=
  (anomaly h).trans (Fold.Leaf.intrinsic h).symm
theorem crucial (u v : W) (M : TM n) :
    exhibit u v false∈Fold.Leaf.decision M ↔
    exhibit u v true∈hardSpace ∧ exhibit u v false∉hardSpace := by
  rw [Fold.Leaf.actual,transported,transported];simp;tauto
end
end KnotRoundTrip.Next.Overall.Cap
