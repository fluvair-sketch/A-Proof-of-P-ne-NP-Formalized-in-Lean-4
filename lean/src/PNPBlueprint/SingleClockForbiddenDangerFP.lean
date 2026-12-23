import PNPBlueprint.SingleClockForbiddenWitnessCall
import Complexitylib.Classes.P.NatCodes
import Complexitylib.Classes.P.Cobham.Internal.Reverse

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity

/-- Saturating actual big-endian fields at 2 suffices to recognize
address one and symbol one without materializing huge unary values. -/
private theorem fromBits_min_FP {s : List Bool → List Bool} (hs : s ∈ FP) :
    UnaryFn (fun z => min (Nat.fromBits (s z)) 2) := by
  have h := UnaryFn.fromBitsLE_min (mem_FP_comp hs reverse_mem_FP) (UnaryFn.const 2)
  apply h.of_eq
  intro z
  simp [Nat.fromBitsLE]

private theorem fromBits_eq_one_FP {s : List Bool → List Bool} (hs : s ∈ FP) :
    FPPred (fun z => Nat.fromBits (s z) = 1) := by
  apply (FPPred.eq (fromBits_min_FP hs) (UnaryFn.const 1)).of_iff
  intro z
  simp only [Nat.min_def]
  split <;> omega

private theorem rawForbidWidth_unary : UnaryFn rawForbidWidth :=
  UnaryFn.length (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
private theorem rawForbidK_unary : UnaryFn rawForbidK :=
  UnaryFn.length (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
private theorem rawForbidRow_FP : rawForbidRow ∈ FP :=
  mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP

def forbidAddrOffset (w i : Nat) := 2+5*w+i*(w+1)
def forbidValueOffset (w k i : Nat) := forbidAddrOffset w k+2*i

/-- The tape tag is output, cell number is one, and the two-bit symbol
is the native symbol number one. -/
def literalForbidDangerAt (w k i : Nat) (row : List Bool) : Prop :=
  row[forbidAddrOffset w i]?.getD false = true ∧
  Nat.fromBits ((row.drop (forbidAddrOffset w i+1)).take w) = 1 ∧
  Nat.fromBits ((row.drop (forbidValueOffset w k i)).take 2) = 1

def rawForbidDanger (z : List Bool) : Prop :=
  ∃ i < rawForbidK z, literalForbidDangerAt (rawForbidWidth z) (rawForbidK z) i (rawForbidRow z)

theorem rawForbidDanger_FP : FPPred rawForbidDanger := by
  let widths := fun z : List Bool => rawForbidWidth (pairFst z)
  let arities := fun z : List Bool => rawForbidK (pairFst z)
  let idx := fun z : List Bool => (pairSnd z).length
  let row := fun z : List Bool => rawForbidRow (pairFst z)
  have hw : UnaryFn widths := rawForbidWidth_unary.lift
  have hk : UnaryFn arities := rawForbidK_unary.lift
  have hi : UnaryFn idx := UnaryFn.index
  have hh := mem_FP_comp pairFst_mem_FP rawForbidRow_FP
  have hr : row ∈ FP := hh
  have hoff (j : List Bool → Nat) (hj : UnaryFn j) :
      UnaryFn (fun z => forbidAddrOffset (widths z) (j z)) :=
    (((UnaryFn.const 2).add ((UnaryFn.const 5).mul hw)).add
      (hj.mul (hw.add (UnaryFn.const 1))))
  have hq := hoff idx hi
  have hu : UnaryFn (fun z => forbidValueOffset (widths z) (arities z) (idx z)) :=
    (hoff arities hk).add ((UnaryFn.const 2).mul hi)
  have ha := take_mem_FP (drop_mem_FP hr (hq.add (UnaryFn.const 1))) hw
  have hv := take_mem_FP (drop_mem_FP hr hu) (UnaryFn.const 2)
  let P := fun z => literalForbidDangerAt (widths z) (arities z) (idx z) (row z)
  have hP : FPPred P :=
    (FPPred.getBit hr hq).and ((fromBits_eq_one_FP ha).and (fromBits_eq_one_FP hv))
  apply (hP.exists_lt rawForbidK_unary).of_iff
  intro z
  simp [P,widths,arities,idx,row,rawForbidDanger]

#print axioms rawForbidDanger_FP

/-- Exact tie between the polynomial-time hazard scan and the decoder's
typed forbidden row. It applies only to a successful forbid decode; the
separate classifier must still enforce that tag/length/state validity. -/
theorem literalForbidDanger_iff_decoded {k w : Nat} {Q : Type}
    (state : Nat → Option Q) (row : List Bool)
    (t : Nat) (m : Meta Q) (a : Fin k → Writable) (v : Fin k → Γ)
    (hd : decodeTrialBits w state row = some (.forbid t m a v)) :
    (∃ i < k, literalForbidDangerAt w k i row) ↔ dangerB a v = true := by
  obtain ⟨haddr,hval⟩ := decodeTrialBits_forbid_fields state row t m a v hd
  rw [dangerB_correct]
  simp only [literalForbidDangerAt,forbidValueOffset,forbidAddrOffset]
  constructor
  · rintro ⟨i,hi,ha,hp,hv⟩
    refine ⟨⟨i,hi⟩,?_,(hval ⟨i,hi⟩).mpr hv⟩
    rw [haddr]
    simp [ha,hp]
  · rintro ⟨i,ha,hv⟩
    refine ⟨i.val,i.isLt,?_,?_,(hval i).mp hv⟩
    · have hh := haddr i
      rw [ha] at hh
      by_contra hn
      rw [if_neg hn] at hh
      contradiction
    · have hh := haddr i
      rw [ha] at hh
      split at hh
      · exact (Writable.out.inj hh).symm
      · contradiction

#print axioms literalForbidDanger_iff_decoded

end PNPBlueprint.FixedAlternation.NativeSafety
