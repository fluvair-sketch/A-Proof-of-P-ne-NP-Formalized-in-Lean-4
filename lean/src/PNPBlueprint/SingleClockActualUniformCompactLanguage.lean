import PNPBlueprint.SingleClockActualPhasePacketBoot
import PNPBlueprint.SingleClockPhysicalComposeOnImage
import PNPBlueprint.SingleClockUniformCompactAlternation
import Complexitylib.Classes.P.NormalForm

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.TM.UTMBody

/-- The genuine native phase word is computed on every external byte string
from an ordinary initial configuration. The actual producer always packs
the external bytes and the bounded unary fuel into a valid paired packet. -/
theorem actualMeteredPhaseWord_mem_FP : actualMeteredPhaseWord ∈ FP := by
  obtain ⟨n,F,p,HF⟩ := mem_FP_iff_computesInTime_polynomial.mp phaseBootPacket_mem_FP
  have hGneq : phasePacketRunTM.qstart ≠ phasePacketRunTM.qhalt := by
    change Sum.inl _ ≠ Sum.inr _
    exact Sum.inl_ne_inr
  exact mem_FP_iff_computesInTime_polynomial.mpr
    ⟨_,_,_,physicalComposeOnImage F phasePacketRunTM HF hGneq phasePacketRun_exact⟩

theorem actualUniformCompactLanguage_SigmaP_two (k : Nat) (budget : Polynomial Nat) :
    uniformCompactLanguage actualMeteredPhaseWord k budget ∈ SigmaP 2 :=
  uniformCompactLanguage_SigmaP_two actualMeteredPhaseWord_mem_FP k budget


theorem actualPhaseCanonical_checks {j : Nat} (D : TM j) :
    (actualMeteredPhaseWord (encodeDesc (fixedNativeDesc D))).length ≤ (fixedNativeDesc D).w+1 ∧
    Nat.fromBits (actualMeteredPhaseWord (encodeDesc (fixedNativeDesc D))) =
        (rawCompilerCheckpoint D []).state.val := by
  have h := actualMeteredPhaseWord_canonical D
  dsimp only at h
  rw [h]
  refine ⟨by simp [Nat.length_toBits],Nat.fromBits_toBits ?_⟩
  obtain ⟨cp,c,t,hqt,ht,hr,hh,hp⟩ := actualLiteralProbe_for_compiler D
  have hlt := (canonicalProbeStateTape_exact _ (TM.descOfTM_wf (nativePackedCompilerTM D))
    cp c.input c.output (fun i => c.work (Fin.castAdd 3 i)) hp).2
  simpa only [hqt,fixedNativeDesc] using hlt

end PNPBlueprint.FixedAlternation.NativeSafety
