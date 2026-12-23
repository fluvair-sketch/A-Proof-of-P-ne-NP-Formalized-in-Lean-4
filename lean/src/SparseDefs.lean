import RawTree
import Mathlib.Data.Fintype.Prod

/-! A promise tying black-box hardness to small truth-table supports.
Coordinates are outer address, column and (row, witness). -/
namespace BarrierRoundTrip.Sparse
open Finset
open scoped Classical
noncomputable section
abbrev Site (A C Y : Type) := A × C × Y
abbrev Input (A C Y : Type) := Site A C Y → Bool
variable {A C Y : Type}

def wins (t : Input A C Y) : Prop := ∃ a, ∀ c, ∃ y, t (a,c,y) = true

variable [Fintype A] [Fintype C] [Fintype Y]

def marks (t : Input A C Y) := Finset.univ.filter fun x => t x = true
def small (t : Input A C Y) := (marks t).card ≤ Fintype.card C
def correct (R : Raw.Tree (Site A C Y)) :=
  ∀ t : Input A C Y, small t → (R.run t = true ↔ wins t)

def cost (A C Y : Type) [Fintype A] [Fintype C] [Fintype Y] :=
  (Fintype.card A - 1 + Fintype.card C) * Fintype.card Y
end
end BarrierRoundTrip.Sparse
