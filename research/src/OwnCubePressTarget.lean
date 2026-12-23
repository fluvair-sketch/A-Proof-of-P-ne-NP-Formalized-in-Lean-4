import OwnCubePressSecond

/-! Transfer the exact quantifier condition to the old second-failure
question. The two native candidates are on literally the same page.
All page and code bounds precede inspection of the two truth values.
Only equality of the final signature is open at general levels. -/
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
open PNP.TriangleSimulation (signature)
variable {j pad n E : ℕ} {M : TM j} {R : Bits → Bits} {ρ : Polynomial ℕ}
    {u : Rows} (L : Layout)

def Collision (M : TM j) (pad : ℕ) (ρ : Polynomial ℕ) (R : Bits → Bits) (k : ℕ) :=
  let p := Shore.page M pad
  ∃ φ ψ : CNF,
    let c := Mask.focused M pad φ.encode
    let d := Mask.focused M pad ψ.encode
    φ.Is3CNF ∧ ψ.Is3CNF ∧ φ.encode.length=ψ.encode.length ∧
    φ.encode.length≤p.length ∧ φ.Satisfiable ∧ ¬ψ.Satisfiable ∧
    TwoOn M pad ρ R c d ∧
    view k (R (pair p c.encode))=view k (R (pair p d.encode))

theorem embed (sep : Complexity.P≠Complexity.NP) (fp : R∈FP) (test : Second R)
    (contract : Drop.Contract ρ) (alive : M.qstart≠M.qhalt) (H k : ℕ) :
    ∃ pad≥H, Collision M pad ρ R k := by
  have mapped := mem_FP_comp (mem_FP_comp (Mask.Puncture.printed M H) fp) sender
  have composed := mem_FP_pair mapped (constFn_mem_FP [false,true])
  obtain ⟨φ,ψ,left,right,width,yes,neg,eq⟩ := equal_inputs sep composed k
  obtain ⟨_,big,sz,pad,high,same⟩ := Mask.Puncture.placed M H φ.encode.length
  rw [←same] at big sz
  have size := width.symm.trans_le sz
  obtain ⟨lc,lp,ls⟩ := Mask.Puncture.real contract alive sz big left
  obtain ⟨rc,rp,rs⟩ := Mask.Puncture.real contract alive size big right
  have a := ls.mpr yes
  have b := mt rs.mp neg
  have normalize (v : Bits) (len : v.length=φ.encode.length) :
      Mask.Puncture.input M H v=pair (Shore.page M pad) (Mask.focused M pad v).encode := by
    rw [Mask.Puncture.input,Mask.Puncture.candidate,len,←same,←Shore.time_level];rfl
  refine ⟨pad,high,φ,ψ,left,right,width,sz,yes,neg,
      ⟨lc,rc,lp,rp,a,b,(test _ _).mpr a,mt (test _ _).mp b⟩,?_⟩
  simp only [Function.comp_apply,normalize φ.encode rfl,normalize ψ.encode width.symm] at eq
  exact eq

theorem press_both (legal : Accepts u) (k : ℕ) (event : Collision M pad ρ R k) :
    let p := Shore.page M pad
    ∃ c d : RawCircuit, TwoOn M pad ρ R c d ∧
      forced L u k (R (pair p c.encode)) ∧ forced L u k (R (pair p d.encode)) := by
  obtain ⟨φ,ψ,_,_,_,_,_,_,joint,seen⟩ := event
  have plus := joint.2.2.2.2.2.2.1
  have minus := joint.2.2.2.2.2.2.2
  exact ⟨_,_,joint,force L legal ⟨⟨_,rfl,plus⟩,⟨_,seen.symm,minus⟩⟩,
    force L legal ⟨⟨_,seen,plus⟩,⟨_,rfl,minus⟩⟩⟩

theorem converse (legal : Accepts u) (L : Layout)
    (all : ∀ k, ∃ pad, Collision M pad ρ R k) : Complexity.P≠Complexity.NP := by
  intro collapse
  obtain ⟨r,left,right⟩ := (same_reader L legal).mpr collapse
  obtain ⟨pad,found⟩ := all r.level
  obtain ⟨_,_,_,hit,_⟩ := press_both L legal _ found
  obtain ⟨yes,no⟩ := hit r r le_rfl le_rfl left right
  exact Bool.false_ne_true (no.symm.trans yes)

theorem criterion (legal : Accepts u) (L : Layout) (fp : R∈FP) (test : Second R)
    (contract : Drop.Contract ρ) (alive : M.qstart≠M.qhalt)
    (good : ℕ → Prop) {A : ℕ} (late : ∀ pad≥A, good pad) :
    PNP.ArithmeticTransfer.SourceTransfer ↔
      ∀ H k, ∃ pad≥H, good pad ∧ Collision M pad ρ R k := by
  rw [Positive.Lap.r1_strength]
  constructor
  · intro sep H k
    obtain ⟨pad,high,hit⟩ := embed sep fp test contract alive (max A H) k
    exact ⟨pad,by omega,late pad (by omega),hit⟩
  intro all
  apply converse (M:=M) (ρ:=ρ) (R:=R) legal L
  intro k
  obtain ⟨pad,_,_,event⟩ := all 0 k
  exact ⟨pad,event⟩

end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.embed
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.press_both
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.converse
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.criterion
