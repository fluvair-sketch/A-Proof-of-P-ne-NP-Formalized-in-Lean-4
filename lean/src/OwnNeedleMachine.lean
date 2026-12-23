import OwnNeedleProbe
import Complexitylib.Models.TuringMachine.OutputSemantics
import Complexitylib.Models.TuringMachine.SpaceTime.Internal.Reachability
import Complexitylib.Encoding.Pairing

/-! Read a paired TM input by probing its private second component.
The simulated state has no input tape. A prefix or marker round uses
a fixed ignored answer, and a private round uses the exact original
offset. Missing private bits are the blank symbol. -/
namespace CoastlineQ.Own.Needle
open Complexity Complexity.TM
open scoped Classical
noncomputable section

variable {k : ℕ} (M : TM k) (p : Bits)

structure Memory (M : TM k) where
  q : M.Q
  pos : ℕ
  work : Fin k → Tape
  output : Tape

def project (z : Cfg k M.Q) : Memory M :=
  ⟨z.state,z.input.head,z.work,z.output⟩

def offset (i : ℕ) := i-1-(delimit p).length

def readAt (i : ℕ) (v : Option Bool) : Γ :=
  match i with
  | 0 => Γ.start
  | j+1 =>
    if j<(delimit p).length then (((delimit p)[j]?).map Γ.ofBool).getD Γ.blank
    else (v.map Γ.ofBool).getD Γ.blank

theorem input (c : Bits) (i : ℕ) :
    readAt p i (c[offset p i]?)=(Tape.init ((pair p c).map Γ.ofBool)).cells i := by
  cases i with
  | zero => rfl
  | succ j =>
    rw [Tape.init_cells_succ,List.getElem?_map,pair,readAt,offset,Nat.add_sub_cancel]
    by_cases l : j<(delimit p).length
    · rw [ite_eq_left l,List.getElem?_append_left l]
    rw [ite_eq_right l,List.getElem?_append_right (Nat.le_of_not_gt l)]

def movePos (h : ℕ) : Dir3 → ℕ
  | .left => h-1
  | .right => h+1
  | .stay => h

theorem movement (o : Tape) (d : Dir3) :
    movePos o.head d=(o.move d).head := by cases d <;> rfl

def result (o : Tape) : Bits :=
  if h : ∃ y, o.HasOutput y then h.choose else []

theorem result_eq {o : Tape} {y : Bits} (h : o.HasOutput y) : result o=y := by
  have u : ∃ z, o.HasOutput z := ⟨_,h⟩
  rw [result,dite_eq_left u]
  exact TM.Tape.HasOutput.eq u.choose_spec h

def action (z : Memory M) (b : Option Bool) : Memory M :=
  let a := M.δ z.q (readAt p z.pos b) (fun i => (z.work i).read) z.output.read
  ⟨a.1,movePos z.pos a.2.2.2.1,
    fun i => (z.work i).writeAndMove (a.2.1 i).toΓ (a.2.2.2.2.1 i),
    z.output.writeAndMove a.2.2.1.toΓ a.2.2.2.2.2⟩

def sim : Probe (Memory M) Bits where
  boot := ⟨M.qstart,0,fun _ => Tape.init [],Tape.init []⟩
  out z := if z.q=M.qhalt then some (result z.output) else none
  ask z := offset p z.pos
  next := action M p

variable {c : Bits} {t : ℕ} {z f : Cfg k M.Q}

theorem machineStep (h : M.step z=some f)
    (cells : z.input.cells=(Tape.init ((pair p c).map Γ.ofBool)).cells) :
    (sim M p).step c (project M z)=project M f := by
  have live := M.state_ne_qhalt_of_step h
  have read : readAt p z.input.head (c[offset p z.input.head]?)=z.input.read := by
    rw [Tape.read,cells]
    exact input p _ _
  rw [TM.step,ite_eq_right live] at h
  rw [←Option.some.inj h]
  simp only [Probe.step,sim,project,ite_eq_right live,action,read,movement]

theorem state_eq (r : M.reachesIn t (M.initCfg (pair p c)) f) :
    (sim M p).state c t=project M f := by
  have follow {a b : Cfg k M.Q} {n : ℕ} (run : M.reachesIn n a b) :
      ∀ s, M.reachesIn s (M.initCfg (pair p c)) a → (sim M p).state c s=project M a →
        (sim M p).state c (s+n)=project M b := by
    induction run with
    | zero => exact fun _ _ e => e
    | @step a u n b h _ ih =>
      intro s past e
      rw [show s+(n+1)=s+1+n by omega]
      apply ih (s+1) (M.reachesIn_snoc past h)
      rw [Probe.state,e]
      exact machineStep M p h (TM.input_cells_eq_of_reachesIn past)
  simpa only [Nat.zero_add] using follow r 0 .zero rfl

theorem at_halt (r : M.reachesIn t (M.initCfg (pair p c)) f)
    (stop : M.halted f) {y : Bits} (out : f.output.HasOutput y) :
    (sim M p).answer c t=some y := by
  rw [Probe.answer,state_eq M p r]
  change (if f.state=M.qhalt then some (result f.output) else none)=_
  rw [ite_eq_left (show f.state=M.qhalt from stop),result_eq out]

theorem depth_eq (r : M.reachesIn t (M.initCfg (pair p c)) f)
    (stop : M.halted f) {y : Bits} (out : f.output.HasOutput y) :
    (sim M p).depth c=t := by
  obtain ⟨le,answer,_⟩ := (sim M p).exact (at_halt M p r stop out)
  obtain ⟨a,pre,_⟩ := TM.reachesIn_prefix_internal r le
  have stopped : M.halted a := by
    by_contra live
    rw [Probe.answer,state_eq M p pre] at answer
    change (if a.state=M.qhalt then some (result a.output) else none)=some y at answer
    rw [ite_eq_right (show a.state≠M.qhalt from live)] at answer
    contradiction
  exact le_antisymm le (M.reachesIn_le_halt r pre stopped)

theorem simulate : ∃ (σ : Type) (P : Probe σ Bits), ∀ c : Bits, ∀ t f,
    M.reachesIn t (M.initCfg (pair p c)) f → M.halted f →
      ∀ y, f.output.HasOutput y → P.answer c t=some y :=
  ⟨Memory M,sim M p,fun _ _ _ r h _ out => at_halt M p r h out⟩

theorem computes {F : Bits → Bits} {T : ℕ → ℕ} (h : M.ComputesInTime F T) :
    ∃ (σ : Type) (P : Probe σ Bits), ∀ c : Bits,
      P.answer c (T (pair p c).length)=some (F (pair p c)) := by
  refine ⟨Memory M,sim M p,fun c => ?_⟩
  obtain ⟨f,t,le,path,stop,out⟩ := h (pair p c)
  exact (sim M p).frozen (at_halt M p path stop out) le

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.input
#print axioms CoastlineQ.Own.Needle.state_eq
#print axioms CoastlineQ.Own.Needle.depth_eq
#print axioms CoastlineQ.Own.Needle.simulate
#print axioms CoastlineQ.Own.Needle.computes
