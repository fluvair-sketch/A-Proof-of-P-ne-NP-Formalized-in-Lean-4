import WeavingCore
import WeavingOrder
import ObligationStrength
import OwnCubePressExit
import FWBalance
import FWKernelTwist
import CubeHeadAgreement
import CubeThreeModels
import CubeSecondHard
import StopConclusion
import DynamicEndpoint
import MobiusEndpoint
import LoomEndpoint

/-!
# The ten printed ports and one fixed two-state sensor

Adding unrestricted FP preprocessing to a two-state test changes the
quantifiers substantially.  We give one exact reformulation, not the
missing collision. No unproved target is imported.
-/
namespace WeavingPaper
open Complexity PNP.TriangleSimulation PNP.ArithmeticTransfer
open CoastlineQ.Own.Cube.OriginCut.Press
open scoped Classical
noncomputable section

abbrev W := List Bool

def tap : Probe := Shared.Binary.sensor 1

theorem tap_correct (b : Bool) : tap.answer [b] = (if b then 1 else 0) := by
  cases b <;> decide +kernel

theorem tap_in : tap ∈ inventory 2 :=
  mem_inventory.mpr (by decide +kernel)

/-- Postcomposition with a fixed binary sensor suffices for a one-bit
    output. All the algorithmic power is in the permitted printer. -/
theorem tap_language (L : Language) :
    L ∈ Complexity.P ↔ ∃ f ∈ FP, ∀ x, x∈L ↔ tap.answer (f x)=1 := by
  constructor
  · intro h
    obtain ⟨g,fp,ok⟩ := exists_decisionFn_of_mem_P h
    refine ⟨fun x => [g x],fp,fun x => ?_⟩
    rw [ok, tap_correct]
    cases g x <;> decide
  rintro ⟨f,fp,h⟩
  obtain ⟨pick,read⟩ := signature_component tap_in
  have a := (FixedTests.read 2 (fun w => pick w=1)).comp fp
  exact FPPred.mem_P (a.of_iff (fun x => by simpa only [read] using (h x).symm))

def Opposite (x y : W) : Prop :=
  x.length=y.length ∧ x∈SAT.ThreeSAT.language ∧
  y∈SAT.ThreeSAT.Syntax.language ∧ y∉SAT.ThreeSAT.language

/-- A single opposing pair is required simultaneously for the whole
    finite menu.  The menu is fixed before the input words. -/
def Menu : Prop :=
  ∀ F : Finset (W → W), (∀ f ∈ F, f∈FP) →
    ∃ x y, Opposite x y ∧ ∀ f∈F, tap.answer (f x)=tap.answer (f y)

theorem one_tap : Menu ↔ Complexity.P ≠ Complexity.NP := by
  constructor
  · intro menu collapse
    have easy : SAT.ThreeSAT.language ∈ Complexity.P :=
      (SAT.ThreeSAT.NPComplete_language.mem_P_iff_P_eq_NP).mpr collapse
    obtain ⟨f,fp,ok⟩ := (tap_language _).mp easy
    obtain ⟨x,y,⟨_,yes,_,no⟩,same⟩ := menu {f} (by simpa using fp)
    exact no ((ok y).mpr ((same f (Finset.mem_singleton_self _)) ▸ (ok x).mp yes))
  intro sep F fast
  choose k rule using fun f : ↥F => FixedTests.modulus (fast f.1 f.2) 2
  let K := Finset.univ.sup k
  obtain ⟨φ,ψ,l,r,len,on,off,eq⟩ := Shared.equal_inputs sep id_mem_FP K
  have valid : ψ.encode ∈ SAT.ThreeSAT.Syntax.language := by
    exact (SAT.ThreeSAT.Syntax.encode_mem_language_iff ψ).mpr r
  refine ⟨φ.encode,ψ.encode,⟨len,(SAT.ThreeSAT.encode_mem_language_iff φ).mpr ⟨l,on⟩,valid,
    fun h => off ((SAT.ThreeSAT.encode_mem_language_iff ψ).mp h).2⟩,?_⟩
  intro f h
  let a : ↥F := ⟨f,h⟩
  obtain ⟨g,hg⟩ := signature_refines (show k a ≤ K from Finset.le_sup (Finset.mem_univ a))
  have small : signature (k a) φ.encode=signature (k a) ψ.encode := by
    rw [←hg,←hg]; exact congrArg g eq
  have same : signature 2 (f φ.encode)=signature 2 (f ψ.encode) := rule a _ _ small
  obtain ⟨pick,read⟩ := signature_component tap_in
  rw [←read, ←read, same]

/-- The board, one raw query and the four labels in two directions.
    No layout, advice string, reserved index or legal-row witness is a
    parameter of this statement. -/
def TenPorts : Prop :=
  ∀ B : ℕ, ∃ k ≥ B, ∃ x y : W, x.length=y.length ∧ x∈SAT.language ∧
    y∉SAT.language ∧ ∀ i : Shared.Four.Port,
    signature k (Shared.Four.observe i x) = signature k (Shared.Four.observe i y)

theorem ten_ports : TenPorts ↔ SourceTransfer := by
  constructor
  · intro h
    apply source_iff_no_supply.mpr
    rintro ⟨s⟩
    obtain ⟨k,high,x,y,_,yes,no,same⟩ := h s.reader.level
    obtain ⟨f,hf⟩ := signature_refines high
    have eq := congrArg f (same (some none))
    rw [hf,hf] at eq
    exact distinguishes s x y yes no eq
  intro old B
  obtain ⟨m,carry⟩ := Shared.Four.pull B
  obtain ⟨φ,ψ,l,r,len,on,off,eq⟩ := Shared.equal_inputs
    (ObligationStrength.r1_iff_separation.mp old) id_mem_FP m
  exact ⟨B,le_rfl,φ.encode,ψ.encode,len,(Shared.actual_sat l).mpr on,
    mt (Shared.actual_sat r).mp off,carry _ _ eq⟩

theorem map_of_obligations :
    (SourceTransfer ↔ Complexity.P ≠ Complexity.NP) ∧
    (SourceTransfer ↔ Menu) ∧
    (Nonempty PNP.Weaving.Supply ↔ Complexity.P=Complexity.NP) ∧
    ¬Discounted := by
  have link := ObligationStrength.r1_iff_separation
  exact ⟨link,link.trans one_tap.symm,by
    exact not_iff_not.mp (source_iff_no_supply.symm.trans link),not_discounted⟩

end
end WeavingPaper

#print axioms WeavingPaper.ten_ports
#print axioms WeavingPaper.one_tap
#print axioms WeavingPaper.map_of_obligations
