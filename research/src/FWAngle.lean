import OwnCubePressRectangle
import OwnCubePressFourRead
import MotionPrefix
import PlainPrice

/-! Physical rectangles for the original 01 instances.  No equality of
    head traces across different encodings is assumed. -/
namespace FinalWeave.Angle
open Complexity Complexity.TM
open KnotRoundTrip.Next
open CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.OriginCut.Press.Shared
open BarrierRoundTrip
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open Binary (code frontWord backWord)
open scoped Classical
noncomputable section

variable {E k : ℕ}
abbrev W := List Bool
def word (i j : Input E) : W := frontWord i ++ backWord j
theorem physical (i j : Input E) :
    VerifierLift.Binary.raw (Binary.question i j) = word i j :=
  Binary.pair_shape i j

theorem size (i j a b : Input E) : (word i j).length=(word a b).length := by
  rw [word,word,List.length_append,List.length_append,Binary.row_size i a,Binary.col_size j b]

theorem fourth (dir : Bool) (i j : Input E) :
    Live (Four.output dir (Fourth.middle (code i j))) (Four.label false true) ↔ i=j :=
  ((Four.read_only.2.2 dir).2 _).trans (Binary.truth i j)

theorem typed (i j : Input E) : code i j ∈ Shores.SAT3 ↔ i=j := by
  have same := Binary.truth i j
  unfold Binary.code at same ⊢
  rw [SAT.ThreeSAT.mem_language_iff_reduction_mem,
      Twin.direct rfl (Binary.legal i j)] at same
  exact same

theorem prefix_cross (i j a b : Input E) (n : ℕ)
    (h : (word i j).take n=(word a b).take n) :
    (word i j).take n=(word i b).take n ∧
    (word i j).take n=(word a j).take n := by
  unfold word at *
  by_cases short : n ≤ (frontWord i).length
  · have short' := short.trans_eq (Binary.row_size i a)
    simp only [List.take_append_of_le_length short,List.take_append_of_le_length short'] at *
    exact ⟨trivial,h⟩
  have cuts := congrArg (List.take (frontWord i).length) h
  rw [List.take_take,List.take_take,min_eq_left (le_of_not_ge short),
      List.take_append_length,Binary.row_size i a,List.take_append_length] at cuts
  rw [cuts] at h ⊢
  exact ⟨h,rfl⟩

theorem trace_cross (M : TM k) (t : ℕ) (i j a b : Input E)
    (h : Motion.history M (word i j) (word a b) t) :
    Motion.history M (word i j) (word i b) t ∧
    Motion.history M (word i j) (word a j) t := by
  obtain ⟨x,y⟩ := prefix_cross i j a b _ (Motion.knows M h (size ..))
  exact ⟨Motion.records M (size ..) x, Motion.records M (size ..) y⟩

theorem row_inj : Function.Injective (@frontWord E) := by
  intro i a e
  have m : send (code i i)=send (code a i) := by
    have z : VerifierLift.Binary.raw (Binary.question i i) =
        VerifierLift.Binary.raw (Binary.question a i) := by
      rw [physical,physical,word,word,e]
    change pair (send (code i i)) _ = pair (send (code a i)) _ at z
    simpa only [pairFst_pair] using congrArg pairFst z
  have yes : Live (send (code i i)) [false,true] :=
    (truth _ _ _).mpr ⟨rfl,.inr ((Binary.truth i i).mpr rfl)⟩
  rw [m,truth] at yes
  exact ((Binary.truth a i).mp (yes.2.resolve_left (by decide))).symm

/-- A second possible first block means no column symbol has been read.
    All columns are still possible on both rows. -/
theorem strip (M : TM k) (t : ℕ) (i a j b : Input E) (ne : i ≠ a)
    (h : Motion.history M (word i j) (word a b) t) :
    ∀ y, Motion.history M (word i j) (word i y) t ∧
      Motion.history M (word i j) (word a y) t := by
  let n := Motion.width M (word i j) t
  have p : (word i j).take n=(word a b).take n := Motion.knows M h (size ..)
  have short : n ≤ (frontWord i).length := by
    by_contra deep
    have cuts := congrArg (List.take (frontWord i).length) p
    unfold word at cuts
    rw [List.take_take,List.take_take,min_eq_left (le_of_not_ge deep),
        List.take_append_length,Binary.row_size i a,List.take_append_length] at cuts
    exact ne (row_inj cuts)
  have short' := short.trans_eq (Binary.row_size i a)
  intro y
  suffices (word i j).take n=(word i y).take n ∧ (word i j).take n=(word a y).take n from
    ⟨Motion.records M (size ..) this.1, Motion.records M (size ..) this.2⟩
  unfold word at p ⊢
  simp only [List.take_append_of_le_length short,List.take_append_of_le_length short'] at p ⊢
  exact ⟨trivial,p⟩

end
end FinalWeave.Angle
#print axioms FinalWeave.Angle.trace_cross
#print axioms FinalWeave.Angle.fourth
#print axioms FinalWeave.Angle.typed
#print axioms FinalWeave.Angle.strip
