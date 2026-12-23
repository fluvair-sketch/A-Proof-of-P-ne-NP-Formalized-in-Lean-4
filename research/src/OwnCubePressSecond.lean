import OwnCubePressEqual

/-! Both signs on one fixed negative page without inventing a
short full code. The original folded readout stays 0xd93 on
each core. Only the existence of a second semantically distinct
failed test changes. The two test formulas have equal length. -/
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
open Saturation hiding W
open _root_.Weave.Anchored (Rows Accepts)
open Feedback.Native (demand)
variable {j pad n E : ℕ} {M : TM j} {p : Bits} {R : Bits → Bits} {ρ : Polynomial ℕ}

def Second (R : Bits → Bits) :=
  ∀ p c, R (pair p c)∈SAT.language ↔ Mask.split p c

theorem second_source : ∃ R∈FP, Second R := by
  obtain ⟨R,fp,ok⟩ := SAT.NPHard_language Mask.splitLanguage Mask.poly
  refine ⟨R,fp,fun p c => ?_⟩
  rw [←ok,Mask.splitLanguage,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]

def probe (b : Bool) : CNF :=
  [[⟨true,0⟩,⟨true,0⟩,⟨true,0⟩],[⟨b,0⟩,⟨b,0⟩,⟨b,0⟩]]

theorem probe_law (b : Bool) : (probe b).Is3CNF ∧ ((probe b).Satisfiable ↔ b=true) ∧
    (probe b).encode.length=(probe true).encode.length ∧ (probe b).encode.length≤131072 := by
  refine ⟨?_,?_,by cases b <;> rfl,by cases b <;> decide⟩
  · intro c mem
    simp [probe] at mem
    rcases mem with rfl|rfl <;> rfl
  constructor
  · rintro ⟨w,h⟩
    cases b
    · cases e : Assignment.get w 0 <;> simp [probe,CNF.eval,Clause.eval,Lit.eval,e] at h
    rfl
  rintro rfl
  exact ⟨[true],rfl⟩

def TwoOn (M : TM j) (pad : ℕ) (ρ : Polynomial ℕ) (R : Bits → Bits) (c d : RawCircuit) :=
  let p := Shore.page M pad
  Bare.original M pad c ∧ Bare.original M pad d ∧
  Mask.Puncture.common p c.encode ρ ∧ Mask.Puncture.common p d.encode ρ ∧
  Mask.split p c.encode ∧ ¬Mask.split p d.encode ∧
  R (pair p c.encode)∈SAT.language ∧ R (pair p d.encode)∉SAT.language

theorem two_on (test : Second R) (contract : Drop.Contract ρ)
    (alive : M.qstart≠M.qhalt) (big : 131072≤(Shore.page M pad).length) :
    TwoOn M pad ρ R (Mask.focused M pad (probe true).encode)
      (Mask.focused M pad (probe false).encode) := by
  have go (bit) := Mask.Puncture.real contract alive
    ((probe_law bit).2.2.2.trans big) big (probe_law bit).1
  obtain ⟨left,a,first⟩ := go true
  obtain ⟨right,b,last⟩ := go false
  have yes := first.mpr ((probe_law true).2.1.mpr rfl)
  have no := mt (last.trans (probe_law false).2.1).mp Bool.false_ne_true
  exact ⟨left,right,a,b,yes,no,(test _ _).mpr yes,mt (test _ _).mp no⟩

open Weave.OddCube (Corner)
theorem contrasts {c d : RawCircuit} (t : TwoOn M pad ρ R c d)
    (P : Pairs (Shore.page M pad) n) (f : Slot E → Input n) (e : Corner ↪ Slot E)
    (inj : Function.Injective f) {first : Bits → Bits} (test : SourceTest first) :
    let p := Shore.page M pad
    twist P (first (pair p c.encode)) f e ∧ twist P (first (pair p d.encode)) f e ∧
    twist P (R (pair p c.encode)) f e ∧ ¬twist P (R (pair p d.encode)) f e := by
  obtain ⟨_,_,a,b,_,_,yes,no⟩ := t
  have left := (test _ a.1 c.encode).mpr ⟨_,a.2.2.1,a.2.2.2.1⟩
  have right := (test _ b.1 d.encode).mpr ⟨_,b.2.2.1,b.2.2.2.1⟩
  have law := fun z => (crossed_iff P z f e inj).2
  exact ⟨(law _).mpr left,(law _).mpr right,(law _).mpr yes,mt (law _).mp no⟩

end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.second_source
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.probe_law
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.two_on
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.contrasts
