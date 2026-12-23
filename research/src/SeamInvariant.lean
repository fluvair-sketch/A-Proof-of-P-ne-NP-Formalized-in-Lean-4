import SeamResult

/-! Quantified restriction on the proposed proof strategy. Any
invariant of homotopy type that ignores ALL the recodings just
constructed takes the value of a point on every nonempty finite
simplicial complex. No assumption that a program has to respect
such an invariant is made. -/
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

open Subdivision (Mesh carrier panel)
variable {V : Type} [Fintype V]
variable {R : Type*} (J : (X : Type) → [TopologicalSpace X] → R)

def respects := ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y],
  Nonempty (X ≃ₕ Y) → J X=J Y
def unchanged_all := ∀ z : W,
  J ↥(cube (print false z))=J ↥(cube (print true z))
def constant_graphs := ∀ K : Graph, J ↥(Flags.simplex K)=J Unit

theorem point_value (h : respects J) (X : Type) [TopologicalSpace X] (p : ContractibleSpace X) :
    J X=J Unit := h _ _ p.hequiv_unit'

theorem classification (h : respects J) : unchanged_all J ↔ constant_graphs J := by
  constructor
  · intro f K
    obtain ⟨l,_,t,_⟩ := realized K
    exact (h _ _ l).symm.trans ((f _).trans (point_value J h _ t))
  intro v a
  by_cases e : Flags.marked a
  · obtain ⟨w,rfl⟩ : ∃ w, a=board w := ⟨_,e⟩
    rw [marked,marked]
    have q := topology (Flags.graph (board w)) w
    exact (h _ _ q.1).trans ((v _).trans (point_value J h _ q.2.1).symm)
  rw [print,print,ite_eq_right e,ite_eq_right e]

theorem point_only (h : respects J) (t : unchanged_all J) (K : Mesh V) :
    J ↥(carrier K)=J Unit := by
  have l := (classification J h).mp t (Subdivision.graph K)
  exact (h _ _ ⟨(Subdivision.subdivide K).toHomotopyEquiv⟩).symm.trans l

theorem separates (h : respects J) (K : Mesh V) (g : J ↥(carrier K)≠J Unit) :
    let z := panel K
    J ↥(cube (print false z))≠J ↥(cube (print true z)) ∧
    J ↥(fibreAt false z 0)≠J ↥(fibreAt true z 0) ∧
    ∀ y∈cube (Elevator.Middle.expand z), y≠0 →
      J ↥(fibreAt false z y)=J ↥(fibreAt true z y) := by
  let z := panel K
  have m := universal K
  have k := m.2.2.2
  have l : (0:Space)∈cube (Elevator.Middle.expand z) := Flags.zero_base _
  refine ⟨fun e => g ((h _ _ m.1).symm.trans (e.trans (point_value J h _ m.2.2.1))),
    fun e => g ((h _ _ m.2.1).symm.trans (e.trans
      (point_value J h _ (k _ l true (.inl rfl))))),?_⟩
  intro y u p
  exact (point_value J h _ (k y u false (.inr p))).trans
    (point_value J h _ (k y u true (.inl rfl))).symm

end
end KnotRoundTrip.Next.Seam
