import PNPBlueprint.SingleClockPackedReplay
import PNPBlueprint.SingleClockVerdict
import PNPBlueprint.SingleClockShortHandoff
import PNPBlueprint.SingleClockFusedSeq
import PNPBlueprint.SingleClockMutablePrep
import PNPBlueprint.SingleClockShortPacket
import Complexitylib.Models.TuringMachine.Combinators.Internal.Seq

namespace PNPBlueprint.FixedAlternation
open Complexity Complexity.TM
open Complexity.NTM.SingleTape

noncomputable def packetDecisionTM {k : Nat} (D : TM k) : TM 1 :=
  seqTM (packedPacketReplayTM D) (writePackedVerdictTM k)

def packedReplayCost (k T : Nat) : Nat :=
  2*(T * macroBound (k+1) T)+3*k+10

private theorem one_slot {α : Type} (w : Fin 1 → α) : (fun _ => w 0) = w :=
  funext fun i => by rw [Subsingleton.elim i 0]

theorem packetDecision_framed {k : Nat} (D : TM k) (original : Tape)
    (ha : original.StartInvariant) (hi : original.read ≠ Γ.start)
    (packet : List Bool) {T : Nat} {cf : Cfg k D.Q}
    (hr : D.reachesIn T (D.initCfg packet) cf) (hh : D.halted cf) :
    ∃ t, 0 < t ∧ t ≤ packedReplayCost k T ∧ ∃ f,
      (packetDecisionTM D).reachesIn t
        ⟨(packetDecisionTM D).qstart,original,fun _ => Tape.init [],
          Tape.init (packet.map Γ.ofBool)⟩ f ∧
      (packetDecisionTM D).halted f ∧
      (f.output.cells 1 = Γ.one ↔ cf.output.cells 1 = Γ.one) := by
  obtain ⟨t,ht,c,hc,hq,hiEq,hwh,hw,ho,hbit,hbound⟩ :=
    packed_replay_source_ready D original ha hi packet hr hh
  have hO : c.output.head ≤ T*macroBound (k+1) T := (hbound t c le_rfl hc).2
  obtain ⟨z,hstep,hhalt,hin,hw1,hwf,hof,hwr,hor,heCells,hOadd⟩ :=
    packedReplay_stop D c hq (hiEq ▸ hi) hw ho hwh
  have hz := (packedPacketReplayTM D).reachesIn_trans hc (.step hstep .zero)
  have hW : ∀ i, (z.work i).read ≠ Γ.start := by
    intro i; rw [Subsingleton.elim i 0]; exact hwr
  have hzread : z.input.read ≠ Γ.start := (hin.trans hiEq).symm ▸ hi
  have hseq := phaseTransition_eq_self_of_reads_ne_start hzread hW hor
  obtain ⟨u,hu,f,hf,hfh,_,hval⟩ :=
    packedVerdict_framed k z.input (z.work 0) z.output hzread hw1 hwf hof
  unfold verdictCfg at hf
  rw [one_slot z.work] at hf
  have hr' := seqTM_reachesIn_of_reachesIn (packedPacketReplayTM D)
      (writePackedVerdictTM k) hz hhalt
    (show (writePackedVerdictTM k).reachesIn u
      ⟨(writePackedVerdictTM k).qstart,transitionInput z.input,
        fun i => transitionTape (z.work i), transitionTape z.output⟩ f by
      rw [hseq.1,hseq.2.1,hseq.2.2]; exact hf)
  refine ⟨_,by omega,?_,phase2Wrap _ _ f,hr',
    (phase2Wrap_halted_iff _ _ f).mpr hfh,?_⟩
  · unfold packedReplayCost
    omega
  · change f.output.cells 1 = Γ.one ↔ _
    unfold packedVerdict at hval hbit
    rw [heCells] at hval
    exact hval.trans (by rw [hbit])

noncomputable def cleanupReplayTM : TM 1 :=
  seqTM eraseCounterTM parkShortReplayTM

noncomputable def nativePackedCompilerTM {k : Nat} (D : TM k) : TM 1 :=
  seqTM nativePacketPrepTM (fusedSeqTM cleanupReplayTM (packetDecisionTM D))

def nativePackedPrepCost (d n b : Nat) : Nat :=
  binaryLengthTime n + 1 + (n+3 + 1 + (2*d+2 + 1 + (b+1)))

def nativePackedTailCost (nBits m k T : Nat) : Nat :=
  nBits + m + 6 + packedReplayCost k T

private theorem cleanup_frame (inp work out : Tape)
    (hi : inp.read ≠ Γ.start) (ho : out.read ≠ Γ.start)
    (hO : out.StartInvariant) (hW : work.StartInvariant)
    (hb : ∀ j, work.head < j → work.cells j = Γ.blank) :
    cleanupReplayTM.reachesIn ((work.head+1)+1+(out.head+2))
      ⟨cleanupReplayTM.qstart,inp,fun _ => work,out⟩
      (phase2Wrap eraseCounterTM parkShortReplayTM
        (parkShortCfg 2 inp (Tape.init []) {out with head := 0})) := by
  have h1 := eraseCounter_framed inp work out hi ho hW hb
  have h2 := parkShortReplay_framed inp out hi hO
  have hb' : ((Tape.init ([] : List Γ)).move .right).read ≠ Γ.start := by decide
  have h0 := phaseTransition_eq_self_of_reads_ne_start (n := 1) hi (fun _ => hb') ho
  exact seqTM_reachesIn_of_reachesIn eraseCounterTM parkShortReplayTM h1 rfl (by
    change parkShortReplayTM.reachesIn (out.head+2)
      ⟨parkShortReplayTM.qstart,transitionInput inp,
        (fun _ => transitionTape ((Tape.init []).move .right)),transitionTape out⟩ _
    rw [h0.1,h0.2.1,h0.2.2]
    exact h2)

/-- Entire actual native TM1, from physical original input through packet
generation, bounded cleanup, packet replay, and exact decision writeback.
Only the short source run T appears quadratically. Both writable heads
are bounded on every reached configuration of the whole machine. -/
theorem nativePackedCompiler_run {k : Nat} (D : TM k) (d : TMDesc) (junk : List Bool)
    {T : Nat} {cf : Cfg k D.Q}
    (hr : D.reachesIn T (D.initCfg (pair (encodeDesc d) (encodeDesc d ++ junk).length.bits)) cf)
    (hh : D.halted cf) :
    let x := encodeDesc d ++ junk
    let z := pair (encodeDesc d) x.length.bits
    let short := nativePackedTailCost x.length.bits.length z.length k T
    let M := nativePackedCompilerTM D
    ∃ t ≤ nativePackedPrepCost (encodeDesc d).length x.length x.length.bits.length + 1 + short,
      ∃ f, M.reachesIn t (M.initCfg x) f ∧ M.halted f ∧
        (f.output.cells 1 = Γ.one ↔ cf.output.cells 1 = Γ.one) ∧
        ∀ s q, M.reachesIn s (M.initCfg x) q →
          (q.work 0).head ≤ nativePacketWorkBound d junk + short ∧
          q.output.head ≤ z.length + 1 + short := by
  dsimp only
  let x := encodeDesc d ++ junk
  let z := pair (encodeDesc d) x.length.bits
  let short := nativePackedTailCost x.length.bits.length z.length k T
  let rest := fusedSeqTM cleanupReplayTM (packetDecisionTM D)
  obtain ⟨p,tp,htp,hprep,hph,hj,_,hcounter,hhw,hpacket⟩ :=
    nativePacketPrep_hoareFrame d junk
      (Tape.init (x.map Γ.ofBool)) (fun _ => Tape.init []) (Tape.init []) ⟨rfl,rfl,rfl⟩
  have hinv := reachesIn_startInvariant hprep (Tape.StartInvariant.init_ofBool x)
    (fun _ => Tape.StartInvariant.init_nil) Tape.StartInvariant.init_nil
  have hi : p.input.read ≠ Γ.start := hj.2.2.2 _ hj.1
  have hw : (p.work 0).read ≠ Γ.start := hinv.2.1 0 |>.2 _ (by omega)
  have ho : p.output.read ≠ Γ.start := by rw [hpacket.read_blank]; decide
  have hWO : ∀ i, (p.work i).read ≠ Γ.start := by
    intro i; rw [Subsingleton.elim i 0]; exact hw
  have hboundary := phaseTransition_eq_self_of_reads_ne_start hi hWO ho
  change (p.work 0).head = x.length.bits.length+1 at hhw
  have hblank : ∀ j, (p.work 0).head < j → (p.work 0).cells j = Γ.blank := by
    intro j hj'
    have hk : x.length.bits.length ≤ j-1 := by omega
    have h := hcounter.2 (j-1) hk
    rwa [show j-1+1=j by omega] at h
  have he := cleanup_frame p.input (p.work 0) p.output hi ho hinv.2.2 (hinv.2.1 0) hblank
  have hp0 : {p.output with head:=0} = Tape.init (z.map Γ.ofBool) := by
    refine Tape.ext rfl ?_
    exact hpacket.cells_eq_init hinv.2.2.1
  rw [hp0] at he
  rw [one_slot p.work] at he
  obtain ⟨u,hu,hbu,q,hdec,hqh,hout⟩ := packetDecision_framed D p.input hinv.1 hi z hr hh
  obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  subst u
  change v+1 ≤ packedReplayCost k T at hbu
  have hqh' : rest.halted (fusedRight cleanupReplayTM (packetDecisionTM D) q) := by
    change Sum.inr q.state = (Sum.inr (packetDecisionTM D).qhalt : cleanupReplayTM.Q ⊕ (packetDecisionTM D).Q)
    exact congrArg Sum.inr hqh
  have hrest := fusedSeq_run cleanupReplayTM (packetDecisionTM D) he (by rfl)
    (show (packetDecisionTM D).reachesIn (v+1) _ q from hdec)
  have htRest : ((p.work 0).head+1)+1+(p.output.head+2)+(v+1) ≤ short := by
    change ((p.work 0).head+1)+1+(p.output.head+2)+(v+1) ≤
      x.length.bits.length + z.length + 6 + packedReplayCost k T
    have hoh := hpacket.1
    change p.output.head = z.length+1 at hoh
    omega
  have htotal := seqTM_reachesIn_of_reachesIn nativePacketPrepTM rest hprep hph
    (show rest.reachesIn _ ⟨rest.qstart,transitionInput p.input,
      fun i => transitionTape (p.work i),transitionTape p.output⟩ _ by
      rw [hboundary.1,hboundary.2.1,hboundary.2.2]; exact hrest)
  refine ⟨_,?_,phase2Wrap _ _ (fusedRight cleanupReplayTM (packetDecisionTM D) q),
    htotal,(phase2Wrap_halted_iff _ _ _).mpr hqh',hout,?_⟩
  · exact Nat.add_le_add (Nat.add_le_add_right htp 1) htRest
  · intro a cq hq
    have hprepF := nativePacketPrep_mutableBounds d junk tp p hprep
    by_cases hs : a ≤ tp
    · obtain ⟨dp,hpr,_⟩ := reachesIn_prefix_internal hprep hs
      have hwrap := seqTM_reachesIn_phase1Wrap nativePacketPrepTM rest hpr
      have heq := TM.reachesIn_right_unique hq hwrap
      rw [heq]
      obtain ⟨ha,hb⟩ := nativePacketPrep_mutableBounds d junk a dp hpr
      exact ⟨ha.trans (Nat.le_add_right ..),hb.trans (Nat.le_add_right ..)⟩
    · have ha : tp + 1 ≤ a := by omega
      have hUpper := (nativePackedCompilerTM D).reachesIn_le_halt hq htotal
        ((phase2Wrap_halted_iff _ _ _).mpr hqh')
      let u := a - (tp+1)
      have hu : u ≤ ((p.work 0).head+1)+1+(p.output.head+2)+(v+1) := by omega
      obtain ⟨q2,hpre,_⟩ := reachesIn_prefix_internal hrest hu
      have hs2 := seqTM_reachesIn_of_reachesIn nativePacketPrepTM rest hprep hph
        (show rest.reachesIn u ⟨rest.qstart,transitionInput p.input,
            fun i => transitionTape (p.work i),transitionTape p.output⟩ q2 by
          rw [hboundary.1,hboundary.2.1,hboundary.2.2]; exact hpre)
      have hel : tp+1+u = a := by omega
      rw [hel] at hs2
      rw [TM.reachesIn_right_unique hq hs2]
      have hwb := rest.work_head_reachesIn_bound hpre 0
      have hob := rest.output_head_reachesIn_bound hpre
      have hU := hu.trans htRest
      change (q2.work 0).head ≤ (p.work 0).head + u at hwb
      change q2.output.head ≤ p.output.head + u at hob
      exact ⟨hwb.trans (Nat.add_le_add hprepF.1 hU),
        hob.trans (Nat.add_le_add hprepF.2 hU)⟩

theorem packetDecision_framed_false_entry {k : Nat} (D : TM k) (original : Tape)
    (ha : original.StartInvariant) (hi : original.read ≠ Γ.start)
    (packet : List Bool) {T : Nat} {cf : Cfg k D.Q}
    (hr : D.reachesIn T (D.initCfg packet) cf) (hh : D.halted cf)
    (hNo : cf.output.cells 1 ≠ Γ.one) :
    ∃ t > 0, ∃ f,
      (packetDecisionTM D).reachesIn t
        ⟨(packetDecisionTM D).qstart,original,fun _ => Tape.init [],
          Tape.init (packet.map Γ.ofBool)⟩ f ∧
      f.state = Sum.inr (3,0,Γ.blank,false) := by
  obtain ⟨t,ht,c,hc,hq,hiEq,hwh,hw,ho,hbit,hbound⟩ :=
    packed_replay_source_ready D original ha hi packet hr hh
  obtain ⟨z,hstep,hhalt,hin,hw1,hwf,hof,hwr,hor,heCells,hOadd⟩ :=
    packedReplay_stop D c hq (hiEq ▸ hi) hw ho hwh
  have hz := (packedPacketReplayTM D).reachesIn_trans hc (.step hstep .zero)
  have hW : ∀ i, (z.work i).read ≠ Γ.start := by
    intro i; rw [Subsingleton.elim i 0]; exact hwr
  have hzread : z.input.read ≠ Γ.start := (hin.trans hiEq).symm ▸ hi
  have hseq := phaseTransition_eq_self_of_reads_ne_start hzread hW hor
  have hv0 : packedVerdict (k:=k) (z.work 0) ≠ Γ.one := by
    intro hY
    unfold packedVerdict at hY hbit
    rw [heCells] at hY
    exact hNo (hbit ▸ hY)
  obtain ⟨u,hu,ww,oo,hf⟩ :=
    packedVerdict_framed_false_entry k z.input (z.work 0) z.output hzread hw1 hwf hof hv0
  unfold verdictCfg at hf
  rw [one_slot z.work] at hf
  have hr' := seqTM_reachesIn_of_reachesIn (packedPacketReplayTM D)
      (writePackedVerdictTM k) hz hhalt
    (show (writePackedVerdictTM k).reachesIn u
      ⟨(writePackedVerdictTM k).qstart,transitionInput z.input,
        fun i => transitionTape (z.work i), transitionTape z.output⟩ _ by
      rw [hseq.1,hseq.2.1,hseq.2.2]; exact hf)
  exact ⟨_,by omega,_,hr',rfl⟩

theorem nativePackedCompiler_false_entry {k : Nat} (D : TM k) (d : TMDesc) (junk : List Bool)
    {T : Nat} {cf : Cfg k D.Q}
    (hr : D.reachesIn T (D.initCfg (pair (encodeDesc d) (encodeDesc d ++ junk).length.bits)) cf)
    (hh : D.halted cf) (hNo : cf.output.cells 1 ≠ Γ.one) :
    let x := encodeDesc d ++ junk
    let M := nativePackedCompilerTM D
    ∃ t, ∃ f, M.reachesIn t (M.initCfg x) f ∧
      f.state = Sum.inr (Sum.inr (Sum.inr (3,0,Γ.blank,false))) := by
  dsimp only
  let x := encodeDesc d ++ junk
  let z := pair (encodeDesc d) x.length.bits
  let rest := fusedSeqTM cleanupReplayTM (packetDecisionTM D)
  obtain ⟨p,tp,htp,hprep,hph,hj,_,hcounter,hhw,hpacket⟩ :=
    nativePacketPrep_hoareFrame d junk
      (Tape.init (x.map Γ.ofBool)) (fun _ => Tape.init []) (Tape.init []) ⟨rfl,rfl,rfl⟩
  have hinv := reachesIn_startInvariant hprep (Tape.StartInvariant.init_ofBool x)
    (fun _ => Tape.StartInvariant.init_nil) Tape.StartInvariant.init_nil
  have hi : p.input.read ≠ Γ.start := hj.2.2.2 _ hj.1
  have hw : (p.work 0).read ≠ Γ.start := hinv.2.1 0 |>.2 _ (by omega)
  have ho : p.output.read ≠ Γ.start := by rw [hpacket.read_blank]; decide
  have hWO : ∀ i, (p.work i).read ≠ Γ.start := by
    intro i; rw [Subsingleton.elim i 0]; exact hw
  have hboundary := phaseTransition_eq_self_of_reads_ne_start hi hWO ho
  change (p.work 0).head = x.length.bits.length+1 at hhw
  have hblank : ∀ j, (p.work 0).head < j → (p.work 0).cells j = Γ.blank := by
    intro j hj'
    have hk : x.length.bits.length ≤ j-1 := by omega
    have h := hcounter.2 (j-1) hk
    rwa [show j-1+1=j by omega] at h
  have he := cleanup_frame p.input (p.work 0) p.output hi ho hinv.2.2 (hinv.2.1 0) hblank
  have hp0 : {p.output with head:=0} = Tape.init (z.map Γ.ofBool) := by
    refine Tape.ext rfl ?_
    exact hpacket.cells_eq_init hinv.2.2.1
  rw [hp0] at he
  rw [one_slot p.work] at he
  obtain ⟨u,hu,q,hdec,hq⟩ := packetDecision_framed_false_entry D p.input hinv.1 hi z hr hh hNo
  obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  subst u
  have hrest := fusedSeq_run cleanupReplayTM (packetDecisionTM D) he (by rfl)
    (show (packetDecisionTM D).reachesIn (v+1) _ q from hdec)
  have hwhole := seqTM_reachesIn_of_reachesIn nativePacketPrepTM rest hprep hph
    (show rest.reachesIn _ ⟨rest.qstart,transitionInput p.input,
      fun i => transitionTape (p.work i),transitionTape p.output⟩ _ by
      rw [hboundary.1,hboundary.2.1,hboundary.2.2]; exact hrest)
  refine ⟨_,phase2Wrap nativePacketPrepTM rest (fusedRight cleanupReplayTM (packetDecisionTM D) q),hwhole,?_⟩
  change Sum.inr (Sum.inr q.state) = _
  rw [hq] <;> rfl

#print axioms nativePackedCompiler_run
#print axioms packetDecision_framed
end PNPBlueprint.FixedAlternation
