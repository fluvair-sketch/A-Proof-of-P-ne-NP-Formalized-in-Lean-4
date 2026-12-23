import QuantGroups
import CoastSound

/-! Two distinct upstream formulas. Every lookup job can be assigned
one of them. Each formula by itself fails a concrete native KEEP even
on the correct machine. The extra q3 action is never on a real run. -/
namespace CoastlineQ.Quant.PairDemo
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (Bits Meta Addr Ink query nextMeta viewMeta nativeTrialDecodeState)
open scoped Classical
noncomputable section

def desc (b : Bool) : TMDesc :=
  { Neighbor.desc b with
    entries := (Neighbor.desc b).entries ++ [⟨3,.blank,.blank,.blank,Neighbor.answerAct true⟩] }

def P (b : Bool) : Packet :=
  ⟨desc b,83,2^82,(desc b).toTM.initCfg Neighbor.x,nativeTrialDecodeState (desc b)⟩

def G (flag : Bool) : BoolFormula :=
  if flag then .disj (.neg (.var 165)) (.neg (.var 164)) else .disj (.neg (.var 165)) (.var 248)

set_option linter.unusedVariables false in
def S (b flag : Bool) : Finset Bits :=
  (Native.words (Native.width 83)).filter (fun x => (G flag).eval (Table.atBit x)=true)

def rule (flag : Bool) (q i : ℕ) : Bool :=
  if flag then (!(q%2 == 1) || !(q/2%2 == 1)) else (!(q%2 == 1) || (i%2 == 1))

def upstream (b flag : Bool) : Native.BoolInv 2 (P b).D.toTM.Q :=
  fun _ m _ _ => rule flag m.state.val m.inputHead

private theorem high (w v : ℕ) : (Nat.toBits (w+2) v)[w]? = some (v/2%2 == 1) := by
  induction w with
  | zero => rfl
  | succ w ih => rw [Nat.toBits,List.getElem?_cons_succ];exact ih

theorem highBit (D : TMDesc) (t : ℕ) (m : Meta D.toTM.Q) (a : Addr) (v : Ink) :
    (query D 83 t m a v)[164]? = some (m.state.val/2%2 == 1) := by
  rw [Native.format,Native.typedInvHeader]
  simp only [List.append_assoc]
  rw [NativeJoin.index_right _ _ _ 81 (by rw [Nat.length_toBits]),
    List.getElem?_append_left (by rw [Nat.length_toBits];decide)]
  exact high 81 _

theorem formula (D : TMDesc) (flag : Bool) (t : ℕ) (m : Meta D.toTM.Q) (a : Addr) (v : Ink) :
    (G flag).eval (Table.atBit (query D 83 t m a v)) = rule flag m.state.val m.inputHead := by
  have low : (query D 83 t m a v)[165]? = some (m.state.val%2 == 1) :=
    NativeJoin.state_bit D (by decide : 0<83) t m a v
  have index : (query D 83 t m a v)[248]? = some (m.inputHead%2 == 1) :=
    Neighbor.pointer D (by decide : 0<83) t m a v
  cases flag <;> simp [G,BoolFormula.eval,Table.atBit,low,index,highBit,rule]

theorem reader_eq (b flag : Bool) : reader (P b) id (S b flag) = upstream b flag := by
  funext t m a v
  apply Bool.eq_iff_iff.mpr
  rw [read]
  change query (P b).D 83 t m a v ∈ S b flag ↔ rule flag m.state.val m.inputHead = true
  rw [S,Finset.mem_filter,Native.words_iff,Native.fixed,formula,and_iff_right rfl]

/-- The new instruction preserves all genuine runs, including the terminal padding. -/
theorem same_run (b : Bool) (u : Bits) (t : ℕ) :
    Elevator.Third.run (P b).D.toTM u t = Elevator.Third.run (Neighbor.machine b) u t := by
  have step : Elevator.Third.run (P b).D.toTM u 2 =
      Elevator.Third.run (Neighbor.machine b) u 2 := by
    cases u with
    | nil => rfl
    | cons a u => cases a <;> rfl
  obtain ⟨c,path,stop,_⟩ := Neighbor.actual b u
  have halt : (Neighbor.machine b).halted (Elevator.Third.run (Neighbor.machine b) u 2) := by
    rw [show Elevator.Third.run (Neighbor.machine b) u 2=c from Elevator.Third.sim _ path]
    exact stop
  have final : (P b).D.toTM.halted (Elevator.Third.run (P b).D.toTM u 2) := by
    rw [step]
    exact halt
  by_cases late : 2≤t
  · rw [Elevator.Third.after _ _ late final,Elevator.Third.after _ _ late halt,step]
  · rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> rfl

theorem goodMachine : Origin.reliable (P false).D.toTM Neighbor.inputTask := by
  intro u neg pos
  apply Origin.sound (Elevator.History.correct_of_time Neighbor.timed) u neg
  obtain ⟨t,halt,one⟩ := pos
  rw [same_run] at halt one
  exact ⟨t,halt,one⟩

theorem same_keys (b : Bool) :
    QuantOrigin.keys (P b).D.toTM Neighbor.inputTask =
      QuantOrigin.keys (Neighbor.machine b) Neighbor.inputTask := by
  ext k
  refine (QuantOrigin.mem_keys (M := (P b).D.toTM) (L := Neighbor.inputTask) (k := k)).trans ?_
  refine Iff.trans ?_
    (QuantOrigin.mem_keys (M := Neighbor.machine b) (L := Neighbor.inputTask) (k := k)).symm
  simp only [Origin.represents,Origin.survives,Elevator.Third.read,same_run]
  rfl

theorem job_count (b : Bool) :
    (Groups.jobs (P b).D.toTM Neighbor.inputTask).card = 255 := by
  have h := Groups.count (P b).D.toTM Neighbor.inputTask
  have n : Fintype.card (P b).D.toTM.Q = 5 := Fintype.card_fin 5
  have count : (QuantOrigin.keys (P b).D.toTM Neighbor.inputTask).card = 2 := by
    rw [same_keys]
    exact (QuantOrigin.neighbor_minimum b).1
  rw [count,n] at h
  omega

/-- In particular this lookup is realized on the empty *negative* word
even for the incorrect description. No reliability premise is used. -/
theorem empty (b : Bool) :
    Origin.represents (P b).D.toTM Neighbor.inputTask (⟨1,by decide⟩ : Fin 5)
      Γ.blank Γ.blank Γ.blank := by
  obtain ⟨u,j,r,no,lt,stop,s,i,w,o,h,last⟩ := Origin.empty b
  refine ⟨u,j,r,no,lt,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [same_run];exact stop
  · rw [same_run];exact s
  · rw [Elevator.Third.read,same_run];exact i
  · rw [same_run];exact w
  · rw [same_run];exact o
  · rw [same_run];exact h
  · intro k a z
    rw [same_run]
    exact last _ a z

theorem reliable_iff (b : Bool) : Origin.reliable (P b).D.toTM Neighbor.inputTask ↔ b=false := by
  constructor
  · intro rel
    have e := Origin.excludes rel
      (fun eq => (by decide : (1:ℕ) ≠ 2) (congrArg Fin.val eq)) (empty b)
    cases b
    · rfl
    · exact (e rfl).elim
  · rintro rfl
    exact goodMachine

theorem timing (b : Bool) : Staged.Timing (P b) (fun _ _ => true) := by
  refine ⟨?_,fun _ _ _ _ => rfl⟩
  intro a _ _
  apply (NativeJoin.pair_iff _ _).mpr
  intro i h pos
  rw [Staged.initial,pos]
  cases h with
  | zero => exact (by decide : Γ.start ≠ Γ.one)
  | succ => exact (by decide : Γ.blank ≠ Γ.one)

set_option maxHeartbeats 7400000 in
theorem actions (b : Bool) (q : Fin 5) (si sw so : Γ) :
    let y := (P b).D.toTM.δ q si (fun _ => sw) so
    (y.1.val=2 ∨ (y.1.val=1 ∧ si=Γ.start ∧ y.2.2.2.1=Dir3.right)) ∧
    (so≠Γ.one → y.2.2.1.toΓ=Γ.one →
      (q.val=1 ∧ sw=Γ.blank ∧ so=Γ.blank ∧ (si=Γ.one ∨ si=Γ.blank)) ∨ q.val=3) := by
  cases b <;> fin_cases q <;> cases si <;> cases sw <;> cases so <;> decide

theorem post (b flag : Bool) (m : Meta (P b).D.toTM.Q) (v : NativeJoin.Old) :
    rule flag (Staged.after (P b) m v).state.val (Staged.after (P b) m v).inputHead = true := by
  let w := v (.inr false)
  let o := v (.inr true)
  change rule flag (nextMeta (P b).D.toTM (P b).cfg.input.cells m w o).state.val
    (nextMeta (P b).D.toTM (P b).cfg.input.cells m w o).inputHead = true
  obtain q|⟨q,s,r⟩ := (actions b m.state ((P b).cfg.input.cells m.inputHead) w o).1
  · simp only [nextMeta,q]
    cases flag <;> rfl
  · have hit : Native.moveIndex m.inputHead
        ((P b).D.toTM.δ m.state ((P b).cfg.input.cells m.inputHead) (fun _ => w) o).2.2.2.1 = 1 := by
      rw [r,Neighbor.origin s];rfl
    simp only [nextMeta,q,hit]
    cases flag <;> rfl

theorem inductionRows (b flag : Bool) :
    Groups.inductionRows (P b) (fun _ _ => true) (S b flag) := by
  intro r _
  unfold Staged.duty
  cases Native.decodeTrialBits (k:=2) (P b).w (P b).state r with
  | none => trivial
  | some z =>
    cases z with
    | initial a =>
      intro _
      rw [reader_eq]
      cases flag <;> rfl
    | closure t m a v =>
      intro _ _
      rw [reader_eq]
      exact post b flag m v
    | forbid => trivial

theorem first (b : Bool) : Groups.inductionRows (P b) (fun _ _ => true) (S b false) :=
  inductionRows b false

theorem second (b : Bool) : Groups.inductionRows (P b) (fun _ _ => true) (S b true) :=
  inductionRows b true

/-- Jobs involving state 3 get the second formula. The remaining jobs
get the first formula, including the separate carried-ONE case. -/
theorem per (b : Bool) : ∀ i ∈ Groups.jobs (P b).D.toTM Neighbor.inputTask,
    ∃ flag : Bool, Groups.good (P b) (fun _ _ => true) (S b flag) i := by
  intro i member
  cases i with
  | none =>
    refine ⟨false,first b,?_⟩
    intro r l t m a v dec live risk
    exact Bool.false_ne_true risk.1.symm
  | some k =>
    refine ⟨decide (k.1.val=3),inductionRows b _,?_⟩
    intro r l t m a v dec live risk
    obtain ⟨rfl,_,_,mark⟩ := risk
    have missed := ((Groups.member _).mp member).2
    have prev := live.2.2.2.2.1
    rw [reader_eq] at prev
    obtain ⟨up,safe⟩ := (NativeJoin.late_iff _ _ _ _ _ _).mp (NativeJoin.heads_available prev)
    have old : v (.inr true) ≠ Γ.one :=
      (NativeJoin.pair_iff _ _).mp (safe rfl) 1 m.outHead rfl
    change rule (decide (m.state.val=3)) m.state.val m.inputHead = true at up
    rcases (actions b m.state ((P b).cfg.input.cells m.inputHead)
        (v (.inr false)) (v (.inr true))).2 old mark with ⟨q,w,o,s⟩|q
    · have forced : m.inputHead%2=1 := by simpa [rule,q] using up
      have blank := s.resolve_left (Neighbor.odd _ forced)
      apply missed
      apply QuantOrigin.mem_keys.mpr
      refine ⟨live.2.1,?_⟩
      change Origin.represents (P b).D.toTM Neighbor.inputTask m.state
        ((P b).cfg.input.cells m.inputHead) (v (.inr false)) (v (.inr true))
      have state : m.state=(⟨1,by decide⟩ : Fin 5) := Fin.ext q
      rw [state,blank,w,o]
      exact empty b
    · simp [rule,q] at up

def record (q h : ℕ) : Bits :=
  Nat.toBits 2 1 ++ Nat.toBits 83 1 ++ Nat.toBits 83 q ++
  Nat.toBits 83 h ++ Nat.toBits 83 1 ++ Nat.toBits 83 1 ++
  Native.keepAddressBits 83 (.out 1) ++ Native.keepAddressBits 83 (.work 1) ++
  [true,false,true,false,true,false,true,false]

theorem length (b : Bool) (q h : ℕ) : record q h ∈ rows (P b) := by
  change (record q h).length = Native.trialBitLength 2 83
  simp [record,Nat.length_toBits,Native.address_size,Native.trialBitLength]

def direct (b flag : Bool) (r : Bits) : Bool :=
  Native.testTrialBits (P b).D.toTM (P b).cfg (P b).d (P b).w (P b).state
    (NativeJoin.late (upstream b flag) (fun _ _ => true)) r

theorem readout (b flag : Bool) (r : Bits) :
    Staged.passes (P b) id (fun _ _ => true) r (S b flag) ↔ direct b flag r = true := by
  rw [Staged.passes,Staged.protectedAt,reader_eq]
  rfl

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem raw (b flag : Bool) :
    direct b flag (record 1 2) = (!flag) ∧ direct b flag (record 3 3) = flag := by
  cases b <;> cases flag <;> decide +kernel

theorem witnesses (b flag : Bool) :
    record 1 2 ∈ rows (P b) ∧ record 3 3 ∈ rows (P b) ∧
    (Staged.passes (P b) id (fun _ _ => true) (record 1 2) (S b flag) ↔ flag=false) ∧
    (Staged.passes (P b) id (fun _ _ => true) (record 3 3) (S b flag) ↔ flag=true) := by
  refine ⟨length b _ _,length b _ _,?_⟩
  rw [readout,readout,(raw b flag).1,(raw b flag).2]
  cases flag <;> decide

theorem neither (b flag : Bool) :
    ¬∀ r ∈ rows (P b), Staged.passes (P b) id (fun _ _ => true) r (S b flag) := by
  intro all
  obtain ⟨u,v,x,y⟩ := witnesses b flag
  exact Bool.false_ne_true ((x.mp (all _ u)).symm.trans (y.mp (all _ v)))

end
end CoastlineQ.Quant.PairDemo
#print axioms CoastlineQ.Quant.PairDemo.goodMachine
#print axioms CoastlineQ.Quant.PairDemo.reliable_iff
#print axioms CoastlineQ.Quant.PairDemo.job_count
#print axioms CoastlineQ.Quant.PairDemo.per
#print axioms CoastlineQ.Quant.PairDemo.neither
