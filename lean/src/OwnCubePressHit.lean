import OwnCubePressPlainSource

/-! For the actual response of any reader, ExactHit is equivalent to
selection of an active first index. This does not assume the reader
itself is correct, or even sound, on the input language. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

namespace Shared
open PNP.Transfer (Reader)
open PNP.Weaving (Batch Active ExactHit response Addr Index Space direction direction_ne binary_bound)
open PNP.MixedDirections (F word indices readable edge_iff_decoder)
open _root_.Weave.Anchored (Rows Accepts)
variable {n : ℕ} {r : Reader} {a : Rows} {b : Batch n}

theorem selected (legal : Accepts a) (r : Reader) (b : Batch n) :
    ExactHit b a (response r a b) ↔
      ∃ i, PNP.Weaving.first r b=some i ∧ Active b i := by
  have index {i : PNP.Weaving.Index n} (hit : PNP.Weaving.first r b=some i) :
      i∈indices (readable (response r a b)) := by
    have mem : i∈b.order := List.mem_of_find?_eq_some hit
    refine ⟨direction a,(edge_iff_decoder _ _ _).mpr
      ⟨(b.full i).mp mem,direction_ne legal,id,fun M => ?_⟩⟩
    simp [response,hit]
  constructor
  · rintro ⟨i,on,reply,one⟩
    cases step : PNP.Weaving.first r b with
    | none =>
      exfalso
      apply direction_ne legal
      apply LinearMap.ext
      intro y
      let M : PNP.Weaving.Addr n := (LinearMap.fst F F (PNP.Weaving.Index n)).smulRight y
      have test := reply M
      have get : M (word i)=y := by
        change (1:F) • y=y
        exact one_smul _ _
      rw [response,step,get] at test
      exact test.symm
    | some j =>
      have here := index step
      rw [one,Set.mem_singleton_iff] at here
      subst j
      exact ⟨i,rfl,on⟩
  rintro ⟨i,step,active⟩
  have sub := Set.ncard_le_one_iff_subsingleton.mp (binary_bound (response r a b))
  exact ⟨i,active,fun _ => by simp [response,step],
    Set.ext fun j => ⟨fun m => Set.mem_singleton_iff.mpr (sub m (index step)),
      fun h => (Set.mem_singleton_iff.mp h).symm ▸ index step⟩⟩

def Protects (r : Reader) (a : Rows) (b : Batch n) :=
  (∃ i, Active b i) → ExactHit b a (response r a b)

theorem insisted (legal : Accepts a) (ok : Protects r a b) {i : PNP.Weaving.Index n}
    (live : Active b i) (only : ∀ j, Active b j → j=i) :
    r.answers b.formula (b.pref i)=true := by
  obtain ⟨j,h,yes⟩ := (selected legal r b).mp (ok ⟨_,live⟩)
  have mark := List.find?_some (show b.order.find? (fun j => r.answers b.formula (b.pref j))=
      some j from h)
  rw [←only _ yes]
  exact mark

theorem held_back (legal : Accepts a) (ok : Protects r a b)
    (live : ∃ i, Active b i) (i : PNP.Weaving.Index n) (t : List (PNP.Weaving.Index n)) (front : b.order=i::t)
    (hit : r.answers b.formula (b.pref i)=true) : Live b.formula (b.pref i) := by
  obtain ⟨j,h,yes⟩ := (selected legal r b).mp (ok live)
  have same : i=j := by
    simpa [PNP.Weaving.first,front,hit] using h
  rw [same];exact yes.2

end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.selected
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.insisted
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.held_back
