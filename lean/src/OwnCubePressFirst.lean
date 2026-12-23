import OwnCubePressOptimal

/-! The first-failure control sends every budgeted code of a negative
page to the same side. On exactly that restricted family one
constant reader protects both batches. This is the original Hit
criterion, not correctness on the entire prefix language. -/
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
open PNP.Weaving (Batch Active)
open _root_.Weave.Anchored (Rows Accepts)
variable {R : Bits → Bits} {p c : Bits} {u : Rows} (L : Layout)

def always : Reader := ⟨0,fun _ => true⟩

theorem fixed (legal : Accepts u) (z : Bits) :
    (∀ mode, Protects always u (group L z mode)) ↔ z∈SAT.language := by
  constructor
  · intro yes
    have first := held_back legal (yes true) ⟨_,(live_b L z true).mpr rfl⟩
      L.a [L.b,L.c] rfl rfl
    exact (live_a L z true).mp ⟨by simp [group],first⟩
  intro sat mode _
  exact (selected legal always _).mpr ⟨L.a,rfl,(live_a L z mode).mpr sat⟩

theorem page (test : SourceTest R) (valid : p∈Shore.dom) (legal : Accepts u) :
    (p∉Shore.Q ↔
      ∀ c : Bits, c.length≤p.length^3 →
        ∀ mode, Protects always u (group L (R (pair p c)) mode)) ∧
    (p∈Shore.Q ↔ ∃ c : Bits, c.length≤p.length^3 ∧
      ¬Protects always u (group L (R (pair p c)) true)) := by
  have truth (c : Bits) :
      Protects always u (group L (R (pair p c)) true) ↔ ¬Crossing.Full p c := by
    rw [←source_iff test valid]
    refine ⟨fun hit => ?_,fun yes => (fixed L legal _).mpr yes true⟩
    have one := held_back legal hit ⟨_,(live_b L _ true).mpr rfl⟩ L.a [L.b,L.c] rfl rfl
    exact (live_a L _ true).mp ⟨by simp [group],one⟩
  have existsCode : p∈Shore.Q ↔ ∃ c : Bits, c.length≤p.length^3 ∧
      ¬Protects always u (group L (R (pair p c)) true) := by
    rw [Shore.original]
    constructor
    · rintro ⟨_,c,fee,good⟩
      exact ⟨c,fee,fun hit => (truth c).mp hit ⟨valid,good⟩⟩
    rintro ⟨c,fee,bad⟩
    exact ⟨valid,c,fee,(not_not.mp (mt (truth c).mpr bad)).2⟩
  refine ⟨⟨fun miss c fee => ?_,?_⟩,existsCode⟩
  · apply (fixed L legal _).mpr
    apply (source_iff test valid).mpr
    exact fun whole => miss ((Shore.original _).mpr ⟨valid,c,fee,whole.2⟩)
  intro all yes
  obtain ⟨c,fee,failed⟩ := existsCode.mp yes
  exact failed (all c fee true)

theorem no_mixed_pair (test : SourceTest R) (valid : p∈Shore.dom) (neg : p∉Shore.Q)
    (x y : Bits) (cx : x.length≤p.length^3) (cy : y.length≤p.length^3) :
    R (pair p x)∈SAT.language ∧ R (pair p y)∈SAT.language := by
  exact ⟨(source_iff test valid).mpr (fun all =>
    neg ((Shore.original _).mpr ⟨valid,x,cx,all.2⟩)),
    (source_iff test valid).mpr (fun all =>
    neg ((Shore.original _).mpr ⟨valid,y,cy,all.2⟩))⟩

end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.fixed
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.page
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.no_mixed_pair
