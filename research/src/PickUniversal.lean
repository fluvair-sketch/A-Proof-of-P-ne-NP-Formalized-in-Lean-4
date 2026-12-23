import PickRestrict
import SeamResult

/-! A control using the graph panels of Seam. It does not claim
that the old panel's extra task column is present in WholeResult.
The receiving P board may equivalently consist of the forced-value
columns of a new, completely compressed source. -/
namespace KnotRoundTrip.Next.Shore.Pick
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native (wires N deadline short)
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {x y r : Bits} {φ : CNF}

open Chambers (vertex)
open Chambers.Geo (Space cube unit corner)
open unitInterval
open scoped ContinuousMap
variable {s c z : Bits} {a b : TotalAssignment} {p q : Space}

open Subdivision (Mesh carrier panel)
open Seam (emit)
def frontPanel (z : Bits) := (emit false z).length
def trial (d : Bool) (z : Bits) := candidate (emit d z)
def center (z : Bits) (y : Space) : Set Space := {p | Spot.proj z p=y}
def atBase (d : Bool) (z s : Bits) (y : Space) :=
  over (frontPanel z) s (trial d z) (center z y)
theorem scan_panel (d : Bool) :
    (fun z => point (emit d z))∈FP ∧
    ∀ z, pairFst (point (emit d z))=page (frontPanel z) ∧ fit (frontPanel z) (trial d z) := by
  have g := mem_FP_comp (Seam.fast d) packed
  refine ⟨g,fun z => ?_⟩
  have h : (emit d z).length=frontPanel z := Seam.same d z
  rw [point,pairFst_pair,←h]
  exact ⟨rfl,(handles (Seam.exact_three d z)).1⟩
def model (e : shell (frontPanel z) s) (d : Bool) :
    Times (frontPanel z) s (trial d z) ≃ₕ ↥(cube (Seam.print d z)) := by
  have h : (emit d z).length=frontPanel z := Seam.same d z
  rw [←h] at e ⊢
  exact geometry e (Seam.exact_three _ _)
def onBase (e : shell (frontPanel z) s) (d : Bool) (y : Space) :
    ↥(atBase d z s y) ≃ₕ ↥(Seam.fibreAt d z y) := by
  have h : (emit d z).length=frontPanel z := Seam.same d z
  rw [atBase,←h]
  rw [←h] at e
  exact restrict e (Seam.exact_three _ _) (center z y)

theorem spaces {V : Type} [Fintype V] (K : Mesh V) :
    let z := panel K
    page (frontPanel z)∈Q ∧ (∃ s, shell (frontPanel z) s) ∧
    (∀ d, fit (frontPanel z) (trial d z)) ∧
    ∀ s, shell (frontPanel z) s →
      Nonempty (Times (frontPanel z) s (trial false z) ≃ₕ ↥(carrier K)) ∧
      Nonempty (↥(atBase false z s 0) ≃ₕ ↥(carrier K)) ∧
      ContractibleSpace (Times (frontPanel z) s (trial true z)) ∧
      ∀ y∈cube (Elevator.Middle.expand z), ∀ d, (d=true ∨ y≠0) →
        ContractibleSpace ↥(atBase d z s y) := by
  obtain ⟨a,b,t,u⟩ := Seam.universal K
  exact ⟨admits _,frames _,fun d => ((scan_panel d).2 _).2,fun s l =>
    ⟨⟨(model l false).trans a.some⟩,⟨(onBase l false 0).trans b.some⟩,
      (model l true).contractibleSpace_iff.mpr t,fun y v d q =>
      (onBase l d y).contractibleSpace_iff.mpr (u _ v d q)⟩⟩

def route (d : Bool) (z : Bits) := point (emit d (Elevator.Middle.col false z))
theorem solely (d : Bool) : route d∈FP ∧
    ∀ z, Overall.source z∈ThreeSAT.language ∧
      route d (Overall.compress (Overall.source z))=point (emit d z) := by
  have g := mem_FP_comp (mem_FP_comp (Elevator.Middle.col_fp false) (Seam.fast d)) packed
  refine ⟨g,fun z => ⟨Overall.yes _,?_⟩⟩
  rw [Overall.hit,route,Overall.fixed,(Overall.actual _ _).1]

end
end KnotRoundTrip.Next.Shore.Pick
