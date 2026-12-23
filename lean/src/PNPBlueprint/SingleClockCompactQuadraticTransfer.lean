import PNPBlueprint.SingleClockUniformCompactNativeFaithfulness
import PNPBlueprint.SingleClockFixedQuadratic

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM

/-- Exact transport of the previously selected native quadratic diagonal
clock into the compact verifier cutoff. This does not dominate arbitrary
polynomial time in the *numerical* length `N`. -/
theorem compactCutoff_covers_quadratic (k N : Nat) (desc : List Bool) :
    (N+1)^2 ≤ 2^uniformShortClockExp k desc N.bits := by
  have hn := Nat.fromBitsLE_lt_pow_length N.bits
  rw [Nat.fromBitsLE_bits] at hn
  have hpow : (N+1)^2 ≤ (2^N.bits.length)^2 := Nat.pow_le_pow_left (by omega) _
  rw [← pow_mul] at hpow
  apply hpow.trans (Nat.pow_le_pow_right (by decide) ?_)
  unfold uniformShortClockExp
  have hb : N.bits.length+1 ≤ compactPacketRadius k desc N.bits := by
    unfold compactPacketRadius
    exact ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  rw [pair_length]
  omega


/-- Transport the genuine compiled-own-packet run into the actual strict
post-prep raw checkpoint. Runtime is paid against its original full
quadratic deadline before being compared to the compact verifier cutoff. -/
theorem nativeQuadraticPacket_rawReplay {Q : Language} {j : Nat} (D : TM j)
    (k pad : Nat)
    (h : PacketRunAt Q (fun N => (N+1)^2) (nativePackedCompilerTM D) pad) :
    let raw := fixedNativeDesc D
    let desc := encodeDesc raw
    let junk := List.replicate pad false
    let packet := selfPacket (nativePackedCompilerTM D) pad
    ∃ T, T ≤ 2^uniformShortClockExp k desc (desc++junk).length.bits ∧
      ∃ c, raw.toTM.reachesIn T (rawCompilerCheckpoint D junk) c ∧ raw.toTM.halted c ∧
        (packet ∈ Q ↔ c.output.cells 1 = Γ.one) := by
  dsimp only
  let M := nativePackedCompilerTM D
  let raw := fixedNativeDesc D
  let desc := encodeDesc raw
  let junk := List.replicate pad false
  let x := desc++junk
  obtain ⟨t,cf,ht,hr,hh,hbit⟩ := h
  let b := nativePackedPrepCost desc.length x.length x.length.bits.length
  have hp : M.reachesIn b (M.initCfg x) (nativeCompilerCheckpoint D raw junk) :=
    nativeCompiler_checkpoint_exact D raw junk
  have htot : M.reachesIn t (M.initCfg x) cf := hr
  have hb : b ≤ t := M.reachesIn_le_halt hp htot hh
  obtain ⟨mid,hm,hs⟩ := reachesIn_prefix_internal htot hb
  have hem : nativeCompilerCheckpoint D raw junk = mid :=
    TM.reachesIn_right_unique hp hm
  rw [← hem] at hs
  have hT : t-b ≤ (x.length+1)^2 := (Nat.sub_le ..).trans ht
  refine ⟨t-b,hT.trans (compactCutoff_covers_quadratic k x.length desc),M.descCfg cf,?_,?_,hbit⟩
  · exact M.descOfTM_reachesIn hs
  · exact (M.descOfTM_halted cf).mpr hh

end PNPBlueprint.FixedAlternation.NativeSafety
