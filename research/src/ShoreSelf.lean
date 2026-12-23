import ShoreOffice

/-! The very same selected compiler, short packet, and quadratic
large-input runtime from the archive. A real run supplies a rejecting
checkpoint and hence the finite interpolation theorem applies to
those actual checker rows, without assuming a matching outer body. -/
namespace KnotRoundTrip.Next.Shore
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section
variable {D : TMDesc} {k t w j : ℕ}
open PNPBlueprint.FixedAlternation
open Coast (Contract Request Linked)
open CoastlineQ (Original)
noncomputable def page (A : TM j) (pad : ℕ) := selfPacket (nativePackedCompilerTM A) pad
noncomputable def suffix (pad : ℕ) := List.replicate pad false
noncomputable def total (A : TM j) (pad : ℕ) := ((encodeDesc (fixedNativeDesc A))++suffix pad).length.bits
noncomputable def span (A : TM j) (pad : ℕ) := uniformShortClockWidth (fixedNativeDesc A).w 2
  (encodeDesc (fixedNativeDesc A)) (total A pad)
noncomputable def lengthBound (A : TM j) (pad : ℕ) :=
  2^uniformShortClockExp 2 (encodeDesc (fixedNativeDesc A)) (total A pad)
noncomputable def real (A : TM j) (pad : ℕ) :=
  PacketRunAt Q (fun n => (n+1)^2) (nativePackedCompilerTM A) pad
variable {A : TM j} {pad : ℕ}

theorem no (r : real A pad) : page A pad∉Q :=
  actualCompact_no_own_acceptance_of_quadratic A 2 pad (Polynomial.X^3) (by decide) r
theorem time_level (A : TM j) (pad : ℕ) :
    span A pad=2*(page A pad).length+3 :=
  (Coast.Native.original_width (total:=total A pad) _ (Coast.Native.room (fixedNativeDesc A))).2.2.1
theorem packet_length (A : TM j) (pad : ℕ) :
    width (page A pad)=Coast.Native.trialBitLength 2 (span A pad) :=
  uniformCanonicalWorker_row_length A 2 pad

theorem negative (r : real A pad) :
    Coast.Native.Negative (fixedNativeDesc A) (span A pad) (lengthBound A pad)
      (rawCompilerCheckpoint A (suffix pad)) := by
  let R := fixedNativeDesc A
  let desc := encodeDesc R
  let B := compactPacketRadius 2 desc (total A pad)
  have h : (fixedNativeDesc A).w<span A pad := Nat.lt_of_succ_le (le_max_left _ _)
  have initial : Coast.Native.metaAtMost B
      (Coast.Native.viewMeta (rawCompilerCheckpoint A (suffix pad))) :=
    fixedNativeRadius_heads A 2 (suffix pad)
  have limit : B+lengthBound A pad<2^span A pad :=
    (uniformShortClock_fits R.w 2 desc (total A pad)).1
  obtain ⟨t,_,c,u,s,f⟩ := nativeQuadraticPacket_rawReplay A 2 pad r
  exact ⟨h,⟨B,initial,limit⟩,t,c,u,s,fun a => no r (f.mpr a)⟩

set_option maxHeartbeats 1600000 in
theorem worker (A : TM j) (pad : ℕ) (C : RawCircuit) (row : Bits) :
    rawTest (page A pad) C.encode row =
    [Coast.Native.testTrialBits (fixedNativeDesc A).toTM
      (rawCompilerCheckpoint A (suffix pad)) (lengthBound A pad) (span A pad)
      (Coast.Native.nativeTrialDecodeState (fixedNativeDesc A))
      (Coast.Native.invariantOfCode (k:=2) (fixedNativeDesc A) (span A pad) C) row] := by
  obtain ⟨a,b⟩ := actualPhaseCanonical_checks A
  have t := uniformCanonicalWorker_testTrial A 2 pad actualMeteredPhaseWord C row a b
  exact t.trans (congrArg (fun v => [v]) (core (fixedNativeDesc A)
    (rawCompilerCheckpoint A (suffix pad)) (span A pad) (lengthBound A pad) C row))

theorem actual_link (r : real A pad) (n : 1024≤(page A pad).length) :
    Nonempty (Linked dom body width (page A pad)) := by
  have v : page A pad∈dom := uniformCompactDomain_own A pad
  refine ⟨⟨fixedNativeDesc A,span A pad,lengthBound A pad,rawCompilerCheckpoint A (suffix pad),
    Coast.Native.nativeTrialDecodeState _,v,n,negative r,time_level _ _,packet_length _ _,
    fun C _ row _ e => (applies _ _ _).mpr ⟨v,?_⟩⟩⟩
  exact (worker A pad C row).trans (congrArg (fun b => [b]) e)

theorem one_sided (r : real A pad) (n : 1024≤(page A pad).length)
    (S : Finset Bits) (s : S.card≤Coast.Native.limit (page A pad).length) :
    ∃ C : RawCircuit, C.encode.length≤(page A pad).length^3 ∧
      ∀ row∈S, rawTest (page A pad) C.encode row=[true] := by
  obtain ⟨C,_,p,t⟩ := Coast.Native.small (negative r)
    (Coast.Native.nativeTrialDecodeState _) n (time_level _ _) S s
  exact ⟨C,p,fun row h => (worker _ _ _ _).trans (congrArg (fun b => [b]) (t _ h))⟩
end
end KnotRoundTrip.Next.Shore
