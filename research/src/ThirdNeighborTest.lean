import ThirdNeighborCode

/-! Global correctness changes whether the same guard passes. Both
machines have the same full physical run on every nonempty word. -/
namespace CoastlineQ.Neighbor
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native NativeJoin
open scoped Classical
noncomputable section
def state (b : Bool) (i : ℕ) : Option (machine b).Q :=
  if h : i<5 then some (⟨i,h⟩ : Fin 5) else none

def record (h : ℕ) : Bits :=
  Nat.toBits 2 1 ++ Nat.toBits 35 1 ++ Nat.toBits 35 1 ++
    Nat.toBits 35 h ++ Nat.toBits 35 1 ++ Nat.toBits 35 1 ++
    keepAddressBits 35 (.out 1) ++ keepAddressBits 35 (.work 1) ++
    [true,false,true,false,true,false,true,false]

def verify (b : Bool) (C : RawCircuit) (r : Bits) :=
  testTrialBits (machine b) (start b) Test.deadline 35 (state b)
    (invariantOfCode (k:=2) (desc b) 35 C) r

def paid (b : Bool) :=
  accepts (desc b) 35 (start b) Test.deadline (state b) 2 Test.packet (code 35)

theorem length (h : ℕ) : (record h).length=trialBitLength 2 35 := by
  simp [record,Nat.length_toBits,address_size,trialBitLength]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem specific :
    verify false Test.loose (record 2)=false ∧
    verify true (code 35) (record 3)=false ∧
    verify true (code 35) (record 2)=true := by
  decide +kernel

theorem paid_iff (b : Bool) :
    paid b ↔ Elevator.History.Correct (machine b) inputTask := by
  rw [correct]
  constructor
  · intro h
    cases b with
    | false => rfl
    | true =>
      exact False.elim (Bool.false_ne_true (specific.2.1.symm.trans
        (h.2 _ (length 3))))
  · rintro rfl
    exact (complete (by decide : 0<35) Test.packet (by decide) _ _).2

theorem same (a : Bool) (u : Bits) (t : ℕ) :
    Elevator.Third.run (machine false) (a::u) t=Elevator.Third.run (machine true) (a::u) t := by
  have stop (b : Bool) : (machine b).halted (Elevator.Third.run (machine b) (a::u) 2) := by
    obtain ⟨c,r,h,_⟩ := actual b (a::u)
    rw [show Elevator.Third.run (machine b) (a::u) 2=c from Elevator.Third.sim _ r]
    exact h
  by_cases l : 2≤t
  · rw [Elevator.Third.after _ _ l (stop false),Elevator.Third.after _ _ l (stop true)]
    cases a <;> rfl
  · rcases (show t=0 ∨ t=1 by omega) with rfl|rfl <;> rfl

theorem from_other (b : Bool) :
    paid b ↔ Elevator.Third.Verdict (machine b) [] false := by
  rw [paid_iff,correct]
  exact ⟨fun e => by subst b;exact result false [],fun e => Elevator.Third.unique (result b []) e⟩

theorem contrast :
    (code 35).encode.length=3644 ∧ Test.packet.length^3=4096 ∧
    (∀ t, Elevator.Third.run (machine false) x t=Elevator.Third.run (machine true) x t) ∧
    (∀ b, Elevator.Third.Verdict (machine b) x false ∧
      Elevator.Third.Verdict (machine b) [true,false] true) ∧
    paid false ∧ ¬paid true ∧
    verify false Test.loose (record 2)=false ∧
    verify false (code 35) (record 2)=true ∧
    verify false (code 35) (record 3)=true ∧
    verify true (code 35) (record 3)=false := by
  have h : paid false := (paid_iff _).mpr (Elevator.History.correct_of_time timed)
  exact ⟨price (by decide : 0<35),Test.receipt.2.1,same false [true],
    fun b => ⟨result b _,result b _⟩,h,
    fun e => Bool.false_ne_true (((correct _).mp ((paid_iff _).mp e)).symm),
    specific.1,h.2 _ (length 2),h.2 _ (length 3),specific.2.1⟩

end
end CoastlineQ.Neighbor
#print axioms CoastlineQ.Neighbor.paid_iff
#print axioms CoastlineQ.Neighbor.from_other
#print axioms CoastlineQ.Neighbor.contrast
