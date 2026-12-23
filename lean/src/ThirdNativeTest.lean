import ThirdFence

/-! A native, nonvacuous old-row test. One unreachable state
writes a real ONE. Retaining the state bit removes that row.
This is a calibration machine, not a decider for the historical Q. -/
namespace CoastlineQ.NativeJoin.Test
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
noncomputable section

def beginAction : DescAct := ⟨2,.one,.blank,.right,.right,.right⟩
def post (b : Γw) : DescAct := ⟨4,.one,b,.stay,.stay,.stay⟩
def sample : TMDesc :=
  ⟨3,0,4,[⟨0,.start,.start,.start,beginAction⟩,
    ⟨2,.zero,.blank,.blank,post .zero⟩,
    ⟨2,.one,.blank,.blank,post .zero⟩,
    ⟨2,.blank,.blank,.blank,post .zero⟩,
    ⟨1,.blank,.blank,.blank,post .one⟩]⟩

def D := sample.toTM
def start := D.initCfg []
def packet : Bits := List.replicate 16 false
def state (i : ℕ) : Option D.Q :=
  if h : i<9 then some (⟨i,h⟩ : Fin 9) else none
def deadline : ℕ := 2^34

theorem actual (x : Bits) :
    ∃ c : Cfg 1 D.Q, D.reachesIn 2 (D.initCfg x) c ∧ D.halted c ∧
      c.output.cells 1=Γ.zero ∧ (c.work 0).cells 1=Γ.one := by
  let k := (D.step (D.initCfg x)).getD (D.initCfg x)
  let v := (D.step k).getD k
  refine ⟨v,TM.reachesIn.step (c'':=k) ?_ (TM.reachesIn.step ?_ .zero),?_⟩
  · rfl
  · cases x with
    | nil => rfl
    | cons a x => cases a <;> rfl
  · cases x with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons a x => cases a <;> exact ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 2200000 in
theorem fence : Closed D (evenState sample) := by
  refine ⟨rfl,?_⟩
  change ∀ (q : Fin 9) (x a b : Γ), evenState sample q=true → q≠D.qhalt →
    evenState sample (D.δ q x (fun _ => a) b).1=true ∧
      (b≠Γ.one → (D.δ q x (fun _ => a) b).2.2.1.toΓ≠Γ.one)
  intro q x a b h _
  fin_cases q <;> cases x <;> cases a <;> cases b <;> revert h <;> decide

theorem receipt :
    (printed 35).encode.length=3596 ∧ packet.length^3=4096 ∧
      RawCircuit.decode? (printed 35).encode=some (printed 35) ∧
      accepts sample 35 start deadline state 2 packet (printed 35) := by
  refine ⟨state_price (by decide : 0<35),by decide,
    issue sample (by decide : 0<35) start deadline state packet fence rfl ?_ (by decide)⟩
  intro i
  cases i with
  | zero => exact (by decide : Γ.start≠Γ.one)
  | succ i => exact (by decide : Γ.blank≠Γ.one)

def permissive : RawCircuit := [permit 0 0]
def loose := finish permissive 35 (root 35) (root 35)
def exampleRow : Bits :=
  Nat.toBits 2 1 ++ Nat.toBits 35 1 ++ Nat.toBits 35 1 ++
    Nat.toBits 35 1 ++ Nat.toBits 35 1 ++ Nat.toBits 35 1 ++
    keepAddressBits 35 (.out 1) ++ keepAddressBits 35 (.work 1) ++
    [true,false,true,false,true,false,true,false]

theorem short : loose.encode.length=3458 ∧ trialBitLength 2 35=257 ∧
    exampleRow.length=257 := by
  refine ⟨?_,rfl,?_⟩
  · rw [loose,cost];decide
  · simp [exampleRow,Nat.length_toBits,address_size]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem rejected :
    testTrialBits D start deadline 35 state (invariantOfCode (k:=2) sample 35 loose)
      exampleRow=false := by
  decide +kernel

theorem contrast :
    ¬accepts sample 35 start deadline state 2 packet loose ∧
    testTrialBits D start deadline 35 state (invariantOfCode (k:=2) sample 35 (printed 35))
      exampleRow=true := by
  have e := short.2.2.trans short.2.1.symm
  exact ⟨fun h => Bool.false_ne_true (rejected.symm.trans (h.2 _ e)),receipt.2.2.2.2 _ e⟩

end
end CoastlineQ.NativeJoin.Test
#print axioms CoastlineQ.NativeJoin.Test.actual
#print axioms CoastlineQ.NativeJoin.Test.receipt
#print axioms CoastlineQ.NativeJoin.Test.contrast
