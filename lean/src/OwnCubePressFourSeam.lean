import OwnCubePressFourBatches

/-! The same two legal strategies and their missing point of
agreement now use public board-only reverse printers. The stronger
quantifier order selects one equal-length pair for an entire level.
The printers are fixed before choosing either SAT word. -/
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
open _root_.Weave.Anchored (Rows Accepts)
open PNP.Transfer (Reader)
open PNP.TriangleSimulation (signature)
open PNPBlueprint.FixedAlternation.NativeSafety (nativeStepWordEq_FP)
variable (L : Layout) (dir : Bool) {U : Rows}

def question (dir : Bool) (z : Bits) :=
  pair (output dir (Fourth.middle z)) (label false true)

theorem ask_fp (dir : Bool) : question dir∈FP :=
  mem_FP_pair (printed dir).2 (constFn_mem_FP _)

theorem individually (legal : Accepts U) :
    ∃ a b : Reader, (∀ d, side L d U a false ∧ side L d U b true) ∧
      ∀ d z, bit a d z=true ∧ bit b d z=false := by
  have pred := nativeStepWordEq_FP pairSnd_mem_FP (constFn_mem_FP (label false false))
  obtain ⟨k,dec,ok⟩ := PNP.ClockBridge.captured_of_mem_P_of_sweep PNP.ClockBridge.markedSweep pred.mem_P
  let b : Reader := ⟨k,dec⟩
  have test (y w : Bits) : b.answers y w=true ↔ w=label false false := by
    rw [Reader.answers];dsimp only [b]
    rw [ok,decide_eq_true_iff]
    change pairSnd (pair y w)=_ ↔ _
    rw [pairSnd_pair]
  have no (y) : b.answers y (label false true)=false :=
    Bool.eq_false_iff.mpr (mt (test _ _).mp (by decide))
  refine ⟨always,b,fun d => ⟨(first_law L d legal).mpr (fun _ _ => rfl),?_⟩,
    fun d z => ⟨rfl,no _⟩⟩
  intro z active
  have a : b.answers (batch L d z true).formula ((batch L d z true).pref L.a)=false :=
    by rw [a_entry];exact no _
  have r : b.answers (batch L d z true).formula ((batch L d z true).pref L.b)=true :=
    by rw [b_entry];exact (test _ _).mpr rfl
  apply (selected legal b _).mpr
  refine ⟨L.b,?_,(same_active ..).mpr ((live_b ..).mpr rfl)⟩
  rw [PNP.Weaving.first,show (batch L d z true).order=[L.a,L.b,L.c] from rfl]
  simp [a,r]

theorem paired (legal : Accepts U) :
    (∃ a b : Reader, side L dir U a false ∧ side L dir U b true ∧
      ∀ z, bit a dir z=bit b dir z) ↔ Complexity.P=Complexity.NP := by
  constructor
  · rintro ⟨a,b,first,second,equal⟩
    apply SAT.NPHard_language.P_eq_NP_of_mem_P
    have easy : FPPred (fun z => bit a dir z=true) :=
      (FixedTests.read a.level (fun v => a.decode v=true)).comp (ask_fp dir)
    apply FPPred.mem_P
    exact easy.of_iff fun z =>
      ⟨fun on => second_law L dir z legal second ((equal z).symm.trans on),
        (first_law L dir legal).mp first z⟩
  intro eq
  obtain ⟨s⟩ := PNP.ArithmeticTransfer.supply_of_collapse eq
  exact ⟨s.reader,s.reader,fun _ live => PNP.Weaving.exact_hit s.correct legal live,
    fun _ live => PNP.Weaving.exact_hit s.correct legal live,fun _ => rfl⟩

def opposite (L : Layout) (dir : Bool) (U : Rows) (k : ℕ) (z : Bits) :=
  ∀ a b : Reader, a.level≤k → b.level≤k →
    side L dir U a false → side L dir U b true → bit a dir z=true ∧ bit b dir z=false

theorem transfer {k : ℕ} {z w : Bits} {r : Reader} (bound : r.level≤k)
    (eq : signature k (question dir z)=signature k (question dir w)) :
    bit r dir z=bit r dir w := by
  obtain ⟨g,e⟩ := PNP.TriangleSimulation.signature_refines bound
  have same := congrArg g eq
  rw [e,e] at same
  exact congrArg r.decode same

theorem obstruction (legal : Accepts U) :
    PNP.ArithmeticTransfer.SourceTransfer ↔
    ∀ k, ∃ z w : Bits, z.length=w.length ∧ z∈SAT.language ∧ w∉SAT.language ∧
      signature k (question dir z)=signature k (question dir w) ∧
      opposite L dir U k z ∧ opposite L dir U k w := by
  rw [Positive.Lap.r1_strength]
  constructor
  · intro sep k
    obtain ⟨φ,ψ,l,r,len,yes,no,eq⟩ := equal_inputs sep (ask_fp dir) k
    have first := (actual_sat l).mpr yes
    have second := mt (actual_sat r).mp no
    refine ⟨_,_,len,first,second,eq,?_,?_⟩
    · intro a b x y left right
      exact ⟨(first_law _ _ legal).mp left _ first,
        Bool.eq_false_iff.mpr fun hit => second (second_law _ _ _ legal right
          ((transfer dir y eq).symm.trans hit))⟩
    intro a b x y left right
    exact ⟨(transfer dir x eq).symm.trans ((first_law _ _ legal).mp left _ first),
      Bool.eq_false_iff.mpr fun hit => second (second_law _ _ _ legal right hit)⟩
  intro all same
  obtain ⟨a,b,left,right,agree⟩ := (paired L dir legal).mpr same
  obtain ⟨z,_,_,_,_,_,bad,_⟩ := all (max a.level b.level)
  obtain ⟨yes,no⟩ := bad _ _ (le_max_left _ _) (le_max_right _ _) left right
  exact Bool.false_ne_true (no.symm.trans ((agree z).symm.trans yes))
end Shared.Four

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.individually
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.paired
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Four.obstruction
