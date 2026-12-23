import OwnCubePressLoss

/-! Hard-code a finite set of positive diagonal questions at one
chosen width. The right strategy still works on every SAT source:
its first acceptance is always a true source, and 00 is the fallback.
No table of false answers to SAT is required. -/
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
open _root_.Weave.Anchored (Rows Accepts)
open Binary (code)
open PNPBlueprint.FixedAlternation.NativeSafety (nativeStepWordEq_FP)
variable {E b : ℕ} {U : Rows} {i j : Input E}

theorem follows_word {x y : Bits} (same : send x=send y) :
    x∈SAT.language ↔ y∈SAT.language := by
  have law (w : Bits) : Live (send w) [false,true] ↔ w∈SAT.language := by
    rw [Shared.truth];simp
  rw [←law,←law,same]

theorem diagonal_inj (eq : send (code i i)=send (code j j)) : i=j := by
  rw [sent,sent] at eq
  have same := CNF.encode_injective eq
  funext a
  have mark : Scan.mark (arena (code i i)) (Scan.markAt a (i a)) :=
    (Scan.describe ..).mpr (.inr (.inr (.inl ⟨a,rfl⟩)))
  have other : Scan.mark (arena (code j j)) (Scan.markAt a (j a)) :=
    (Scan.describe ..).mpr (.inr (.inr (.inl ⟨a,rfl⟩)))
  rw [same] at mark
  exact (Scan.correct_sign j (.inl mark)).trans (Scan.correct_sign j (.inl other)).symm

def menu (S : Finset (Input E)) := S.image (fun i => send (code i i))

theorem on_list (S : Finset (Input E)) (x t : Input E) :
    send (code x t)∈menu S ↔ x∈S ∧ x=t := by
  constructor
  · intro h
    obtain ⟨v,m,same⟩ := Finset.mem_image.mp h
    have sat := (follows_word same).mp ((Binary.truth ..).mpr rfl)
    have atSelf := (Binary.truth ..).mp sat
    subst t
    exact ⟨diagonal_inj same ▸ m,rfl⟩
  rintro ⟨hit,rfl⟩
  exact Finset.mem_image_of_mem _ hit

theorem listed (A : Finset Bits) : FPPred (fun w => w∈A) := by
  induction A using Finset.induction_on with
  | empty => exact (FPPred.const False).of_iff fun _ => by simp
  | insert i S _ ih =>
    exact ((nativeStepWordEq_FP id_mem_FP (constFn_mem_FP i)).or ih).of_iff
      fun _ => Finset.mem_insert.symm

theorem printer (L : Layout) (legal : Accepts U) (S : Finset (Input E)) :
    ∃ r : Reader, side L U r true ∧
    ∀ x t : Input E, (answer r (code x t)=true ↔ x∈S ∧ x=t) := by
  have ready := (listed (menu S)).comp pairFst_mem_FP
  have fallback := nativeStepWordEq_FP pairSnd_mem_FP (constFn_mem_FP [false,false])
  obtain ⟨k,dec,ok⟩ := PNP.ClockBridge.captured_of_mem_P_of_sweep PNP.ClockBridge.markedSweep
    (fallback.or ready).mem_P
  let r : Reader := ⟨k,dec⟩
  have behaves (z y : Bits) :
      r.answers z y=true ↔ y=[false,false] ∨ z∈menu S := by
    rw [Reader.answers]
    dsimp only [r]
    rw [ok,decide_eq_true_iff]
    change (pairSnd (pair z y)=[false,false] ∨ pairFst (pair z y)∈menu S) ↔ _
    rw [pairFst_pair,pairSnd_pair]
  have first (z : Bits) : answer r z=true ↔ send z∈menu S := by
    rw [answer,behaves];simp
  refine ⟨r,(negative L legal).mpr (fun z => ⟨?_,fun _ => (behaves _ _).mpr (.inl rfl)⟩),
    fun x t => (first _).trans (on_list S x t)⟩
  intro yes
  obtain ⟨v,_,same⟩ := Finset.mem_image.mp ((first _).mp yes)
  exact (follows_word same).mp ((Binary.truth ..).mpr rfl)

end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.diagonal_inj
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.on_list
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.printer
