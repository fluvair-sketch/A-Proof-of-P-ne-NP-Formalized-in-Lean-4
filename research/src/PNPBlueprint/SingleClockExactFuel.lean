import PNPBlueprint.SingleClockPhysicalExactProbe

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM

/-- Add one work tape and stamp a mark on that tape at every real base
transition. This is finite control and changes neither the old state
nor its tape actions. -/
def tickFuelTM (M : TM 1) : TM 2 where
  Q := M.Q
  qstart := M.qstart
  qhalt := M.qhalt
  δ := fun q si sw so =>
    let a := M.δ q si (fun _ => sw 0) so
    (a.1,fun i => if i = 0 then a.2.1 0 else .one,a.2.2.1,a.2.2.2.1,
      fun i => if i = 0 then a.2.2.2.2.1 0 else .right,a.2.2.2.2.2)
  δ_right_of_start := by
    intro q si sw so
    obtain ⟨hi,hw,ho⟩ := M.δ_right_of_start q si (fun _ => sw 0) so
    refine ⟨hi,fun i h => ?_,ho⟩
    by_cases h0 : i = 0
    · subst i
      simpa using hw 0 h
    · simp [h0]

def fuelFront (v : Nat) : Tape := ⟨v+1,regCells v⟩

def tickFuelCfg (M : TM 1) (c : Cfg 1 M.Q) (v : Nat) : Cfg 2 (tickFuelTM M).Q :=
  ⟨c.state,c.input,fun i => if i = 0 then c.work 0 else fuelFront v,c.output⟩

private theorem fuelFront_step (v : Nat) :
    (fuelFront v).writeAndMove .one .right = fuelFront (v+1) := by
  apply Tape.ext
  · rfl
  · simpa [fuelFront,Tape.writeAndMove,Tape.write,Tape.move] using regCells_update_succ v

theorem tickFuel_step {M : TM 1} {c f : Cfg 1 M.Q} (v : Nat) (h : M.step c = some f) :
    (tickFuelTM M).step (tickFuelCfg M c v) = some (tickFuelCfg M f (v+1)) := by
  have hn := M.state_ne_qhalt_of_step h
  simp only [TM.step,if_neg hn,Option.some.injEq] at h
  subst f
  rw [TM.step]
  have h0 : (tickFuelCfg M c v).state ≠ (tickFuelTM M).qhalt := hn
  rw [if_neg h0]
  simp only [tickFuelCfg,tickFuelTM,if_pos rfl,if_true,Option.some.injEq]
  have hread : (fun _ : Fin 1 => (c.work 0).read) = (fun i => (c.work i).read) :=
    funext fun i => by rw [Subsingleton.elim i 0]
  rw [hread]
  congr 1
  funext i
  split
  · next he => subst i; rfl
  · exact fuelFront_step v

theorem tickFuel_run {M : TM 1} {c f : Cfg 1 M.Q} {t : Nat}
    (hr : M.reachesIn t c f) (v : Nat) :
    (tickFuelTM M).reachesIn t (tickFuelCfg M c v) (tickFuelCfg M f (v+t)) := by
  induction hr generalizing v with
  | zero => simpa using TM.reachesIn.zero
  | @step c mid t f hs _ ih =>
    rw [show v+(t+1)=(v+1)+t by omega]
    exact .step (tickFuel_step v hs) (ih (v+1))

/-- On the literal true short description d, the fixed prep routine itself
generates the exact unary checkpoint fuel, by writing one mark per step.
No length summation, binary-to-unary conversion, or approximate clock. -/
theorem tickFuel_nativePrep (d : TMDesc) :
    let x := encodeDesc d
    let V := nativePackedPrepCost x.length x.length x.length.bits.length
    let start := tickFuelCfg nativePacketPrepTM (nativePacketPrepTM.initCfg x) 0
    let f := tickFuelCfg nativePacketPrepTM (prepCheckpoint (d:=d) []) V
    (tickFuelTM nativePacketPrepTM).reachesIn V start f ∧
    (tickFuelTM nativePacketPrepTM).halted f ∧
    (f.work 1).cells = regCells V ∧ (f.work 1).head = V+1 := by
  dsimp only
  have h := nativePacketPrep_checkpoint_exact d []
  simp only [List.append_nil] at h
  exact ⟨by simpa using tickFuel_run h 0,rfl,rfl,rfl⟩

theorem nativeCheckpointFuel_le (n : Nat) :
    nativePackedPrepCost n n n.bits.length ≤ 25*(n+1)^2 := by
  have hlog : n.size ≤ n+1 :=
    (Nat.size_le_log_two_add_one n).trans (Nat.add_le_add_right (Nat.log_le_self 2 n) _)
  have hbits : n.bits.length ≤ n+1 := by simpa [Nat.size_eq_bits_len] using hlog
  have hm := Nat.mul_le_mul_left n (show 2*n.size+4 ≤ 2*(n+1)+4 by omega)
  have hB := binaryLengthTime_le n
  unfold nativePackedPrepCost
  nlinarith


#print axioms nativeCheckpointFuel_le
#print axioms tickFuel_step
#print axioms tickFuel_run
#print axioms tickFuel_nativePrep


private theorem tickFuelCfg_clock (M : TM 1) (c : Cfg 1 M.Q) (v : Nat) :
    (tickFuelCfg M c v).work 1 = fuelFront v := by
  simp [tickFuelCfg]

/-- A fixed physical park stage, after the exact native tick stream. -/
def nativeFuelReadyTM : TM 2 :=
  seqTM (tickFuelTM nativePacketPrepTM) (rewindWorkTM (1 : Fin 2))

theorem rewind_after_stamped {F : TM 2} {s f : Cfg 2 F.Q} {V : Nat}
    (hr : F.reachesIn V s f) (hh : F.halted f) (hc : f.work 1 = fuelFront V)
    (hi : f.input.read ≠ Γ.start)
    (hw : (f.work 0).read ≠ Γ.start ∧ 1 ≤ (f.work 0).head)
    (hout : f.output.read ≠ Γ.start ∧ 1 ≤ f.output.head) :
    let R := rewindWorkTM (1 : Fin 2)
    ∃ c : Cfg 2 (seqTM F R).Q, ∃ t ≤ 2*V+4,
      (seqTM F R).reachesIn t (phase1Wrap F R s) c ∧ (seqTM F R).halted c ∧
      c.input = f.input ∧ c.work 0 = f.work 0 ∧ c.output = f.output ∧ c.work 1 = regTape V := by
  dsimp only
  let R := rewindWorkTM (1 : Fin 2)
  have hfront : (f.work 1).read ≠ Γ.start := hc.symm ▸
    (@regCells_ne_start V (V+1) (Nat.succ_le_succ (Nat.zero_le V)))
  have hworks : ∀ i, (f.work i).read ≠ Γ.start := by
    intro i; fin_cases i
    · exact hw.1
    · exact hfront
  have hip : transitionInput f.input = f.input := transitionInput_eq_self hi
  have hwp : (fun i => transitionTape (f.work i)) = f.work :=
    funext fun i => transitionTape_eq_self (hworks i)
  have hop : transitionTape f.output = f.output := transitionTape_eq_self hout.1
  let P : Tape → (Fin 2 → Tape) → Tape → Prop := fun inp work out =>
    inp = f.input ∧ work 0 = f.work 0 ∧ out = f.output ∧ (work 1).cells = regCells V
  have hP : ∀ inp work out inp' work' out', P inp work out →
      (work' 1).cells = (work 1).cells → (work' 1).head = 1 →
      (∀ i, i ≠ 1 → work' i = work i) → inp' = inp →
      out'.cells = out.cells → out'.head = out.head → P inp' work' out' := by
    rintro inp work out inp' work' out' ⟨h₁,h₂,h₃,h₄⟩ hc _ hw' hi' ho' hoh'
    have hOut : out' = out := Tape.ext hoh' ho'
    exact ⟨hi'.trans h₁,(hw' 0 (by decide)).trans h₂,hOut.trans h₃,hc.trans h₄⟩
  have hspec := rewindWorkTM_hoareTime_frame (1 : Fin 2) (V+1) (P := P) hP
  have hrest : ∀ i : Fin 2, i ≠ 1 → (f.work i).read ≠ Γ.start ∧ 1 ≤ (f.work i).head := by
    intro i h; fin_cases i
    · exact hw
    · exact False.elim (h rfl)
  obtain ⟨q,t,ht,hq,hqh,hhead,hI,hW,hO,hClock⟩ :=
    hspec f.input f.work f.output
      ⟨by rw [hc]; rfl,fun j hj => by rw [hc]; exact @regCells_ne_start V j hj,
        by rw [hc]; exact Nat.le_refl (V+1),hi,hout.1,hout.2,hrest,rfl,rfl,rfl,by rw [hc]; rfl⟩
  have hq' := hq
  change R.reachesIn t ⟨R.qstart, f.input, f.work, f.output⟩ q at hq'
  have hq'' : R.reachesIn t
      ⟨R.qstart, transitionInput f.input,fun i => transitionTape (f.work i),transitionTape f.output⟩ q := by
    simpa only [hip,hwp,hop] using hq'
  have hrun := seqTM_reachesIn_of_reachesIn F R hr hh hq''
  refine ⟨phase2Wrap F R q,V+1+t,by omega,hrun,?_,hI,hW,hO,Tape.ext hhead hClock⟩
  exact congrArg Sum.inr hqh

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
theorem nativeFuelReady_run (d : TMDesc) :
    let x := encodeDesc d
    let V := nativePackedPrepCost x.length x.length x.length.bits.length
    let p := prepCheckpoint (d:=d) []
    let start := phase1Wrap (tickFuelTM nativePacketPrepTM) (rewindWorkTM (1 : Fin 2))
      (tickFuelCfg nativePacketPrepTM (nativePacketPrepTM.initCfg x) 0)
    ∃ c : Cfg 2 nativeFuelReadyTM.Q, ∃ t ≤ 2*V+4,
      nativeFuelReadyTM.reachesIn t start c ∧ nativeFuelReadyTM.halted c ∧
      c.input = p.input ∧ c.work 0 = p.work 0 ∧ c.output = p.output ∧ c.work 1 = regTape V := by
  dsimp only
  let x := encodeDesc d
  let V := nativePackedPrepCost x.length x.length x.length.bits.length
  let p := prepCheckpoint (d:=d) []
  let f := tickFuelCfg nativePacketPrepTM p V
  let F := tickFuelTM nativePacketPrepTM
  let R := rewindWorkTM (1 : Fin 2)
  obtain ⟨hr,hh,_,_⟩ := tickFuel_nativePrep d
  have hi : f.input.read ≠ Γ.start := by
    exact (Tape.StartInvariant.init_ofBool (x++[])).2 _ (by change 1 ≤ x.length+1; omega)
  have hw : (f.work 0).read ≠ Γ.start ∧ 1 ≤ (f.work 0).head := by
    let b := (x++[]).length.bits
    change (Tape.init (b.map Γ.ofBool)).cells (b.length+1) ≠ Γ.start ∧ 1 ≤ b.length+1
    exact ⟨(Tape.StartInvariant.init_ofBool b).2 (b.length+1) (by omega),by omega⟩
  have hout : f.output.read ≠ Γ.start ∧ 1 ≤ f.output.head := by
    let b := pair x (x++[]).length.bits
    change (Tape.init (b.map Γ.ofBool)).cells (b.length+1) ≠ Γ.start ∧ 1 ≤ b.length+1
    exact ⟨(Tape.StartInvariant.init_ofBool b).2 (b.length+1) (by omega),by omega⟩
  have hc : f.work 1 = fuelFront V := tickFuelCfg_clock nativePacketPrepTM p V
  exact rewind_after_stamped hr hh hc hi hw hout

#print axioms nativeFuelReady_run

end PNPBlueprint.FixedAlternation.NativeSafety
