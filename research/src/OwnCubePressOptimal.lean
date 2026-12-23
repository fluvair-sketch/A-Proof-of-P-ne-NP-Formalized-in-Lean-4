import OwnCubePressClasses

/-! A simultaneous choice of the two decoders minimizes the set
of disagreements, not just its cardinality. They are tables over
a fixed signature level. Existence of the tables does not assert
an efficient procedure that builds them as the level varies. -/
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
open PNP.TriangleSimulation (signature)
open _root_.Weave.Anchored (Rows Accepts)

def optimistic (k : ℕ) : Reader := ⟨k,fun v => decide (yes k v)⟩
def cautious (k : ℕ) : Reader := ⟨k,fun v => decide (¬no k v)⟩

variable (L : Layout) {u : Rows} {k : ℕ}

theorem high (legal : Accepts u) (k : ℕ) : side L u (optimistic k) false := by
  apply (positive L legal).mpr
  exact fun z sat => decide_eq_true (show yes k (view k z) from ⟨z,rfl,sat⟩)

theorem low (legal : Accepts u) (enough : separated k) :
    side L u (cautious k) true := by
  apply (negative L legal).mpr
  intro z
  constructor
  · intro ok
    have h : ¬no k (view k z) := of_decide_eq_true ok
    exact Classical.byContradiction fun bad => h ⟨z,rfl,bad⟩
  intro _
  apply decide_eq_true
  rintro ⟨v,hit,_⟩
  exact enough z v hit.symm

theorem tight (k : ℕ) (z : Bits) :
    answer (optimistic k) z≠answer (cautious k) z ↔ mixed k z := by
  change decide (yes k (view k z))≠decide (¬no k (view k z)) ↔
    yes k (view k z) ∧ no k (view k z)
  by_cases p : z∈SAT.language
  · have y : yes k (view k z) := ⟨z,rfl,p⟩
    simp [y]
  have n : no k (view k z) := ⟨z,rfl,p⟩
  simp [n]

theorem forced_iff (legal : Accepts u) (enough : separated k) (z : Bits) :
    forced L u k z ↔ mixed k z := by
  refine ⟨fun all => ?_,force L legal⟩
  obtain ⟨x,y⟩ := all (optimistic k) (cautious k) le_rfl le_rfl
    (high L legal k) (low L legal enough)
  exact (tight k z).mp (by rw [x,y];decide)

theorem exact_set (legal : Accepts u) (enough : separated k) :
    ∃ a b : Reader, a.level=k ∧ b.level=k ∧ side L u a false ∧ side L u b true ∧
      ∀ z, (answer a z≠answer b z ↔ forced L u k z) ∧ (forced L u k z ↔ mixed k z) := by
  refine ⟨optimistic k,cautious k,rfl,rfl,high L legal k,low L legal enough,fun z => ?_⟩
  have h := forced_iff L legal enough z
  exact ⟨(tight k z).trans h.symm,h⟩

def CommonFailure (L : Layout) (u : Rows) :=
  ∀ k, ∃ z w, z∈SAT.language ∧ w∉SAT.language ∧ view k z=view k w ∧
    forced L u k z ∧ forced L u k w

theorem uniform (legal : Accepts u) :
    CommonFailure L u ↔ Complexity.P≠Complexity.NP := by
  constructor
  · intro bad collapse
    obtain ⟨r,left,right⟩ := (same_reader L legal).mpr collapse
    obtain ⟨z,_,_,_,_,atZ,_⟩ := bad r.level
    obtain ⟨a,b⟩ := atZ r r le_rfl le_rfl left right
    exact Bool.false_ne_true (b.symm.trans a)
  intro sep k
  obtain ⟨N,all⟩ := level
  let t := max k N
  have different : ∃ z, mixed t z := by
    by_contra! none
    apply sep
    apply join L legal (high L legal t) (low L legal (all t (le_max_right _ _)))
    exact fun z => Classical.byContradiction fun ne => none z ((tight t z).mp ne)
  obtain ⟨z₀,⟨z,p,good⟩,⟨w,q,neg⟩⟩ := different
  obtain ⟨shrink,eq⟩ := PNP.TriangleSimulation.signature_refines (le_max_left k N)
  have same : view k z=view k w := by
    have h := p.trans q.symm
    unfold view t at h
    have low := congrArg shrink h
    rw [eq,eq] at low
    exact low
  exact ⟨z,w,good,neg,same,
    force L legal ⟨⟨z,rfl,good⟩,⟨w,same.symm,neg⟩⟩,
    force L legal ⟨⟨z,same,good⟩,⟨w,rfl,neg⟩⟩⟩

theorem r1 (legal : Accepts u) : PNP.ArithmeticTransfer.SourceTransfer ↔ CommonFailure L u :=
  BarrierRoundTrip.Positive.Lap.r1_strength.trans (uniform L legal).symm

end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.tight
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.forced_iff
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.exact_set
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.uniform
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.r1
