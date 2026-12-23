import OwnCubePressInformation

/-! Separate two observation points. A labelled test compares the
original SAT sources before the reduction of the native code.
The previous Collision condition compares the re-encoded input.
Only the former is claimed in the two-state theorem here. -/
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
open PNP.TriangleSimulation (signature)
variable {j E pad : ℕ} {M : TM j} {ρ : Polynomial ℕ} {R : Bits → Bits}

def Applications (M : TM j) (pad : ℕ) (ρ : Polynomial ℕ) (R : Bits → Bits)
    (φ ψ : CNF) :=
  φ.Is3CNF ∧ ψ.Is3CNF ∧ φ.encode.length=ψ.encode.length ∧
  φ.encode.length≤(Shore.page M pad).length ∧ φ.encode∈SAT.language ∧ ψ.encode∉SAT.language ∧
  TwoOn M pad ρ R (Mask.focused M pad φ.encode) (Mask.focused M pad ψ.encode)

theorem actual_sat {φ : CNF} (ok : φ.Is3CNF) :
    φ.encode∈SAT.language ↔ φ.Satisfiable := by
  rw [ThreeSAT.mem_language_iff_reduction_mem,Twin.direct rfl ok,
    ThreeSAT.encode_mem_language_iff,and_iff_right ok]

theorem attach (test : Second R) (contract : Drop.Contract ρ)
    (alive : M.qstart≠M.qhalt) (big : 131072≤(Shore.page M pad).length)
    {φ ψ : CNF} (l : φ.Is3CNF) (r : ψ.Is3CNF) (len : φ.encode.length=ψ.encode.length)
    (fit : φ.encode.length≤(Shore.page M pad).length)
    (yes : φ.encode∈SAT.language) (no : ψ.encode∉SAT.language) :
    Applications M pad ρ R φ ψ := by
  obtain ⟨a,b,c⟩ := Mask.Puncture.real contract alive fit big l
  obtain ⟨d,e,f⟩ := Mask.Puncture.real contract alive (len.symm.trans_le fit) big r
  have g := c.mpr ((actual_sat l).mp yes)
  have h := mt (f.trans (actual_sat r).symm).mp no
  exact ⟨l,r,len,fit,yes,no,a,d,b,e,g,h,(test _ _).mpr g,mt (test _ _).mp h⟩

theorem native_pair (test : Second R) (contract : Drop.Contract ρ) :
    ∃ K, 2<K ∧ ∀ E≥22, ∀ x : Input E, ∃ y : Input E, y≠x ∧
      (∀ w, Binary.matching (Binary.code x w) (Binary.code y w)) ∧
      view 2 (Binary.code x x)=view 2 (Binary.code y x) ∧
      (∀ k≥K, view k (Binary.code x x)≠view k (Binary.code y x)) ∧
      ∀ j (M : TM j), M.qstart≠M.qhalt → ∀ pad,
        max 131072 (6*E^2+22*E)≤(Shore.page M pad).length →
        Applications M pad ρ R (Binary.puzzle x x) (Binary.puzzle y x) := by
  obtain ⟨K,high,all⟩ := Scan.upper
  refine ⟨K,high,fun E large x => ?_⟩
  obtain ⟨y,ne,same,yes,no⟩ := Binary.off_diagonal large x
  refine ⟨y,ne,same,?_,fun k growth => all k growth _ _ _ (Ne.symm ne),
      fun j M active pad room => ?_⟩
  · change (PNP.TriangleSimulation.inventory 2).map
        (fun c => c.answer (request (Binary.code x x)))=
      (PNP.TriangleSimulation.inventory 2).map
        (fun c => c.answer (request (Binary.code y x)))
    refine List.map_congr_left fun c mem => ?_
    obtain ⟨a,b⟩ := PNP.TriangleSimulation.mem_inventory.mp mem
    exact same x c b.1 b.2 a.1
  obtain ⟨big,len⟩ := max_le_iff.mp room
  exact attach test contract active big (Binary.legal _ _) (Binary.legal _ _)
    ((Binary.puzzle_size _ _).trans (Binary.puzzle_size _ _).symm)
    ((Binary.puzzle_size _ _).trans_le len) yes no

def all_pages (ρ : Polynomial ℕ) (R : Bits → Bits) :=
  ∀ k, ∃ φ ψ : CNF, view k φ.encode=view k ψ.encode ∧
    ∀ j (M : TM j), M.qstart≠M.qhalt → ∀ pad,
      max 131072 φ.encode.length≤(Shore.page M pad).length →
        Applications M pad ρ R φ ψ

theorem labelled (test : Second R) (contract : Drop.Contract ρ) :
    PNP.ArithmeticTransfer.SourceTransfer ↔ all_pages ρ R := by
  constructor
  · intro obligation k
    have fp : request∈FP := mem_FP_pair sender (constFn_mem_FP _)
    obtain ⟨φ,ψ,a,b,len,yes,no,eq⟩ :=
      equal_inputs (Positive.Lap.r1_strength.mp obligation) fp k
    exact ⟨φ,ψ,eq,fun j M active pad enough =>
      attach test contract active (max_le_iff.mp enough).1 a b len (max_le_iff.mp enough).2
        ((actual_sat a).mpr yes) (mt (actual_sat b).mp no)⟩
  intro old
  apply PNP.ArithmeticTransfer.source_iff_no_supply.mpr
  rintro ⟨s⟩
  obtain ⟨φ,ψ,equal,all⟩ := old s.reader.level
  obtain ⟨_,large,fit,pad,_,page⟩ := Mask.Puncture.placed Bare.loop 0 φ.encode.length
  have size := max_le large fit
  rw [←page] at size
  obtain ⟨_,_,_,_,yes,no,_⟩ := all _ Bare.loop Bare.active pad size
  exact distinguishes s _ _ yes no equal
end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.attach
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.native_pair
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.labelled
