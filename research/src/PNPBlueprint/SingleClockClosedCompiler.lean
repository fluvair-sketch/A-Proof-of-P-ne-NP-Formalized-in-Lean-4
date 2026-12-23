import PNPBlueprint.SingleClockNativeCompiler
import PNPBlueprint.SingleClockMutable
import PNPBlueprint.ClockDescent.BinaryClock
import Complexitylib.Asymptotics.PolyBound

namespace PNPBlueprint.FixedAlternation
open Complexity Complexity.TM Asymptotics
open Complexity.NTM.SingleTape

private def envTime (d C a s : Nat) : Nat := C * (2*d+3+s)^a

private def envShort (d k C a s : Nat) : Nat :=
  nativePackedTailCost s (2*d+2+s) k (envTime d C a s)

private def envWhole (d k C a s : Nat) : Nat :=
  envShort d k C a s + (2*d+2+s+1) + (2*s+3+(2*d+3)+(s+2)) + 2*d+15

private theorem envPoly (d k C a : Nat) : PolyBound (envWhole d k C a) := by
  have h : PolyBound (envTime d C a) :=
    (PolyBound.const C).mul (((PolyBound.const (2*d+3)).add PolyBound.id).pow a)
  have hh : PolyBound (fun s => macroBound (k+1) (envTime d C a s)) :=
    (PolyBound.const (16*((k+1)+1))).mul (h.add (PolyBound.const 1))
  have hReplay : PolyBound (fun s => packedReplayCost k (envTime d C a s)) :=
    (((PolyBound.const 2).mul (h.mul hh)).add (PolyBound.const (3*k))).add (PolyBound.const 10)
  have hShort : PolyBound (envShort d k C a) :=
    ((PolyBound.id.add ((PolyBound.const (2*d+2)).add PolyBound.id)).add
      (PolyBound.const 6)).add hReplay
  have hSize : PolyBound (fun s => 2*d+2+s+1) :=
    ((PolyBound.const (2*d+2)).add PolyBound.id).add (PolyBound.const 1)
  have hWork : PolyBound (fun s => 2*s+3+(2*d+3)+(s+2)) :=
    ((((PolyBound.const 2).mul PolyBound.id).add (PolyBound.const 3)).add
      (PolyBound.const (2*d+3))).add (PolyBound.id.add (PolyBound.const 2))
  exact (((hShort.add hSize).add hWork).add (PolyBound.const (2*d))).add (PolyBound.const 15)

private theorem packedReplayCost_mono (k : Nat) {U V : Nat} (h : U ≤ V) :
    packedReplayCost k U ≤ packedReplayCost k V := by
  unfold packedReplayCost
  have hm := Nat.mul_le_mul h (macroBound_mono h (k := k+1))
  omega

private theorem env_dominance (d k C a n T : Nat)
    (ht : T ≤ C*(2*d+2+n.bits.length+1)^a) :
    let s := n.size+1
    let b := nativePackedTailCost n.bits.length (2*d+2+n.bits.length) k T
    nativePackedPrepCost d n n.bits.length + 1 + b ≤ 10*(n+1)*s + envWhole d k C a s ∧
    max (2*n.size+3) (max (2*d+3) (n.bits.length+2)) + b ≤ envWhole d k C a s ∧
    (2*d+2+n.bits.length)+1+b ≤ envWhole d k C a s := by
  dsimp only
  let s := n.size+1
  let w := (n+1)*s
  have hb : n.bits.length ≤ s := by rw [Nat.size_eq_bits_len]; omega
  have hT : T ≤ envTime d C a s := by
    apply ht.trans
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    omega
  have hrep := packedReplayCost_mono k hT
  have hTail : nativePackedTailCost n.bits.length (2*d+2+n.bits.length) k T ≤
      envShort d k C a s := by
    unfold envShort nativePackedTailCost
    omega
  have hw₁ : n+1 ≤ w := by
    exact Nat.le_mul_of_pos_right _ (by omega)
  have hw₂ : s ≤ w := by
    exact Nat.le_mul_of_pos_left _ (by omega)
  have hBinary : binaryLengthTime n ≤ 2 + 4*w := by
    apply (binaryLengthTime_le n).trans
    have hp : n * (2*n.size+4) ≤ (n+1) * (4*s) :=
      Nat.mul_le_mul (by omega) (by omega)
    rw [← Nat.mul_assoc, Nat.mul_comm (n+1) 4, Nat.mul_assoc] at hp
    omega
  have hMax : max (2*n.size+3) (max (2*d+3) (n.bits.length+2)) ≤
      2*s+3+(2*d+3)+(s+2) := by
    apply max_le
    · omega
    · apply max_le <;> omega
  refine ⟨?_,?_,?_⟩
  · rw [Nat.mul_assoc]
    change nativePackedPrepCost d n n.bits.length + 1 +
      nativePackedTailCost n.bits.length (2*d+2+n.bits.length) k T ≤
      10*w + envWhole d k C a s
    unfold nativePackedPrepCost envWhole
    omega
  · change _ ≤ envWhole d k C a s
    unfold envWhole
    omega
  · change _ ≤ envWhole d k C a s
    unfold envWhole
    omega

private theorem poly_of_s_pos {f : Nat → Nat} (hf : PolyBound f) :
    ∃ B e : Nat, 0 < B ∧ 1 ≤ e ∧ ∀ s ≥ 1, f s ≤ B*s^e := by
  obtain ⟨C,a,h⟩ := hf.exists_mul_pow_bound
  refine ⟨C*2^a+1,a+1,by omega,by omega,?_⟩
  intro s hs
  calc
    f s ≤ C*(s+1)^a := h s
    _ ≤ C*(2*s)^a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (C*2^a)*s^a := by rw [Nat.mul_pow,Nat.mul_assoc]
    _ ≤ (C*2^a+1)*s^(a+1) :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

/-- The real one-work, two-mutable-head wrapper now exists for every
language in the pinned deterministic P. No agreement or staged verifier
is required for this compiler theorem. -/
theorem native_ownMutableCompiler_certificate {Q : Language} {k a : Nat}
    (D : TM k) (U : Nat → Nat) (hD : D.DecidesInTime Q U)
    (hU : U =O (· ^ a)) :
    let M := nativePackedCompilerTM D
    SmallOwnMutable M ∧ ∃ N, ∀ pad ≥ N, PacketRunAt Q (fun n => (n+1)^2) M pad := by
  obtain ⟨p,hp⟩ := Complexity.BigO.pow_polynomial_bound hU
  obtain ⟨C,r,hC⟩ := (show PolyBound U from ⟨p,hp⟩).exists_mul_pow_bound
  let M := nativePackedCompilerTM D
  let d := (encodeDesc (TM.descOfTM M)).length
  obtain ⟨B,e,hBp,hep,hE⟩ := poly_of_s_pos (envPoly d k C r)
  let A := max 10 B
  obtain ⟨N,hN⟩ := ClockDescent.BinaryClock.scan_plus_packet_eventually_quadratic A e
  have hRun (pad : Nat) :
      ∃ (t : Nat) (cf : Cfg 1 M.Q),
        t ≤ A*((selfPadded M pad).length+1)*((selfPadded M pad).length.size+1) +
          A*((selfPadded M pad).length.size+1)^e ∧
        M.reachesIn t (M.initCfg (selfPadded M pad)) cf ∧ M.halted cf ∧
        (selfPacket M pad ∈ Q ↔ cf.output.cells 1 = Γ.one) ∧
        ∀ s q, M.reachesIn s (M.initCfg (selfPadded M pad)) q →
          (q.work 0).head ≤ B*((selfPadded M pad).length.size+1)^e ∧
          q.output.head ≤ B*((selfPadded M pad).length.size+1)^e := by
    let x := selfPadded M pad
    let z := selfPacket M pad
    have hz : z.length = 2*d+2+x.length.bits.length := pair_length _ _
    obtain ⟨f₀,t₀,ht₀,hr,hh,hyes,hno⟩ := hD z
    have hb : t₀ ≤ C*(2*d+2+x.length.bits.length+1)^r := by
      have ht := ht₀.trans (hC z.length)
      rwa [hz] at ht
    obtain ⟨t,ht,cf,hc,hhalt,hiff,hw⟩ :=
      nativePackedCompiler_run D (TM.descOfTM M) (List.replicate pad false) hr hh
    obtain ⟨htb,hwb,hob⟩ := env_dominance d k C r x.length t₀ hb
    have henv := hE (x.length.size+1) (by omega)
    have ha : 10*(x.length+1)*(x.length.size+1) ≤ A*(x.length+1)*(x.length.size+1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
    have hb' : B*(x.length.size+1)^e ≤ A*(x.length.size+1)^e :=
      Nat.mul_le_mul_right _ (le_max_right _ _)
    refine ⟨t,cf,?_,hc,hhalt,?_,?_⟩
    · have hm : t ≤ 10*(x.length+1)*(x.length.size+1) + envWhole d k C r (x.length.size+1) := by
        refine ht.trans ?_
        simpa [x,z,d,selfPacket,selfPadded,selfDesc,pair_length] using htb
      exact hm.trans (Nat.add_le_add ha (henv.trans hb'))
    · refine ⟨fun hz => hiff.mpr (hyes hz), ?_⟩
      intro h
      by_contra hn
      have hz := hiff.mp h
      rw [hno hn] at hz
      cases hz
    · intro s q hreach
      obtain ⟨hp,hq⟩ := hw s q hreach
      have hwp : (q.work 0).head ≤ envWhole d k C r (x.length.size+1) := by
        apply hp.trans
        simpa [x,z,d,selfPacket,selfPadded,selfDesc,pair_length,nativePacketWorkBound] using hwb
      have hop : q.output.head ≤ envWhole d k C r (x.length.size+1) := by
        apply hq.trans
        simpa [x,z,d,selfPacket,selfPadded,selfDesc,pair_length] using hob
      exact ⟨hwp.trans henv,hop.trans henv⟩
  refine ⟨⟨e,B,0,hep,hBp,?_⟩,N,?_⟩
  · intro pad _ s c h
    obtain ⟨_,_,_,_,_,_,hs⟩ := hRun pad
    exact hs s c h
  · intro pad hpad
    have hn : N ≤ (selfPadded M pad).length := by
      unfold selfPadded
      simp only [List.length_append,List.length_replicate]
      omega
    obtain ⟨t,c,ht,hr,hh,ho,_⟩ := hRun pad
    exact ⟨t,c,ht.trans (hN _ hn),hr,hh,ho⟩

theorem actual_ownMutablePacketWrapper_of_mem_P {Q : Language} (hQ : Q ∈ P) :
    OwnMutablePacketWrapper Q (fun n => (n+1)^2) := by
  obtain ⟨a,k,D,U,hD,hU⟩ := Set.mem_iUnion.mp hQ
  obtain ⟨hM,hN⟩ := native_ownMutableCompiler_certificate D U hD hU
  exact ⟨nativePackedCompilerTM D,hM,hN⟩

/-- Compiler-free single-clock conditional: only packet-class membership
under P=NP and the exact cofinal agreement remain to be supplied. -/
theorem singleClock_native_from_agreement {Q : Language} {C : Nat}
    {clk : TM 8} (hclk : TM.ClockWitness clk C (fun n => (n+1)^2))
    (hPacket : P = NP → Q ∈ P) (hAgree : SmallOwnMutableAgreement Q clk) : P ≠ NP :=
  singleClockShortMutablePacket_P_ne_NP hclk hPacket
    actual_ownMutablePacketWrapper_of_mem_P hAgree

#print axioms singleClock_native_from_agreement
#print axioms native_ownMutableCompiler_certificate
#print axioms actual_ownMutablePacketWrapper_of_mem_P
end PNPBlueprint.FixedAlternation
