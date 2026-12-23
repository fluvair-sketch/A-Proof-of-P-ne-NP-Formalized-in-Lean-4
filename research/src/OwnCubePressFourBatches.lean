import OwnCubePressFourPins

/-! Place the old two batches directly on the board-only reverse
printer. The common prefix is 111100. The other two names give
111010 and 111110, with 111000 replacing 111010 on the right. -/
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

namespace Shared.Four
open PNP.Transfer (Reader)
open PNP.Weaving (Batch Active)
open _root_.Weave.Anchored (Rows Accepts)
variable (L : Layout) (dir : Bool) (z : Bits) (mode : Bool)
    {a r : Reader} {U : Rows}

def lift (w : Bits) := label (Assignment.get w 0) (Assignment.get w 1)

theorem length (w : Bits) : (lift w).length=6 := rfl

theorem inject {x y : Bits} (xl : x.length=2) (yl : y.length=2)
    (eq : lift x=lift y) : x=y := by
  apply List.ext_getElem (xl.trans yl.symm)
  intro i p q
  have both : Assignment.get x 0=Assignment.get y 0 ∧ Assignment.get x 1=Assignment.get y 1 := by
    simp [lift,label] at eq
    exact ⟨eq.2,eq.1⟩
  have each : Assignment.get x i=Assignment.get y i := by
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · exact both.1
    exact both.2
  simpa only [Assignment.get,List.getElem?_eq_getElem p,List.getElem?_eq_getElem q,
    Option.getD_some] using each

def batch : Batch 2 where
  formula := output dir (Fourth.middle z)
  depth := 6
  pref := fun i => lift ((group L z mode).pref i)
  order := (group L z mode).order
  once := (group L z mode).once
  full := (group L z mode).full
  sameDepth := fun _ _ => rfl
  unique := fun i hi j hj eq => (group L z mode).unique i hi j hj
    (inject ((group L z mode).sameDepth i hi) ((group L z mode).sameDepth j hj) eq)

theorem a_entry : (batch L dir z mode).pref L.a=label false true := by
  simp only [batch,group,at_a];rfl

theorem b_entry : (batch L dir z mode).pref L.b=label (!mode) false := by
  simp only [batch,group,at_b];rfl

theorem c_entry : (batch L dir z mode).pref L.c=label true true := by
  simp only [batch,group,at_c];rfl

theorem same_active (i) : Active (batch L dir z mode) i ↔ Active (group L z mode) i := by
  have mem : i∈(batch L dir z mode).order ↔ i∈(group L z mode).order := Iff.rfl
  rw [Active,Active,mem]
  refine and_congr_right fun h => ?_
  change i∈[L.a,L.b,L.c] at h
  simp at h
  rcases h with rfl|rfl|rfl
  · rw [a_entry];change Live (output dir (Fourth.middle z)) _ ↔ Live (send z) (name L mode L.a)
    rw [at_a];exact same_question .. 
  · rw [b_entry];change Live (output dir (Fourth.middle z)) _ ↔ Live (send z) (name L mode L.b)
    rw [at_b];exact same_question ..
  rw [c_entry];change Live (output dir (Fourth.middle z)) _ ↔ Live (send z) (name L mode L.c)
  rw [at_c];exact same_question ..

def side (U : Rows) (r : Reader) (mode : Bool) :=
  ∀ z, Protects r U (batch L dir z mode)
def bit (r : Reader) (dir : Bool) (z : Bits) :=
  r.answers (output dir (Fourth.middle z)) (label false true)

theorem first_law (legal : Accepts U) :
    side L dir U a false ↔ ∀ z, z∈SAT.language → bit a dir z=true := by
  constructor
  · intro left z sat
    have active := (same_active L dir z false L.a).mpr ((live_a L z false).mpr sat)
    have keep := insisted legal (left z) active
      (fun i ok => only L z ((same_active L dir z false i).mp ok))
    rw [a_entry] at keep
    exact keep
  intro ok z live
  obtain ⟨i,on⟩ := live
  have yes := (exists_active L z).mp ⟨_,(same_active L dir z false i).mp on⟩
  have qa := ok z yes
  apply (selected legal a _).mpr
  refine ⟨L.a,?_,(same_active ..).mpr ((live_a ..).mpr yes)⟩
  have first : a.answers (batch L dir z false).formula ((batch L dir z false).pref L.a)=true :=
    by rw [a_entry];exact qa
  rw [PNP.Weaving.first,show (batch L dir z false).order=[L.a,L.b,L.c] from rfl]
  simp [first]

theorem second_law (legal : Accepts U) (yes : side L dir U r true) :
    bit r dir z=true → z∈SAT.language := by
  intro hit
  have live := (same_active L dir z true L.b).mpr ((live_b L z true).mpr rfl)
  have start : r.answers (batch L dir z true).formula ((batch L dir z true).pref L.a)=true :=
    by rw [a_entry];exact hit
  have active := held_back legal (yes z) ⟨_,live⟩ L.a [L.b,L.c] rfl start
  exact (live_a L z true).mp ((same_active ..).mp ⟨by simp [batch,group],active⟩)

end Shared.Four

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.same_active
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.first_law
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.second_law
