import OwnSliceBankCore

/-! The threshold-dependent part is literally a two-gate suffix.
Its first gate reads high equality and the masked low bound, and
its second gate conjoins the high bound and original acceptance. -/
namespace CoastlineQ.Own.Slice
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Quant
open Bus (Inputs Has Calc Reading)
open scoped Classical
noncomputable section

private theorem append_two {X : Type} {S : Inputs X} {D : RawCircuit}
    {A B C : X → Prop} (top : D.TopologicallyWellFormed S.w)
    (base : Has S D A) (condition : Has S D B) (conclusion : Has S D C) :
    ∃ U : RawCircuit, U.length = 2 ∧ (D++U).WellFormed S.w ∧
      ∀ x, Binary.observe (D++U) (S.bits x) = true ↔ A x ∧ (B x → C x) := by
  obtain ⟨i,hi,a⟩ := base
  obtain ⟨j,hj,b⟩ := condition
  obtain ⟨k,hk,c⟩ := conclusion
  let U : RawCircuit := [NativeJoin.permit j k,NativeJoin.cap i (S.w+D.length)]
  refine ⟨U,rfl,⟨by simp [U],?_⟩,?_⟩
  · unfold U
    rw [RawCircuit.topologicallyWellFormed_append_internal,RawCircuit.topologicallyWellFormed_cons,
      RawCircuit.topologicallyWellFormed_cons]
    exact ⟨top,⟨hj,hk⟩,⟨hi.trans (Nat.lt_succ_self _),Nat.lt_succ_self _⟩,fun u => Fin.elim0 u⟩
  intro x
  have first := NativeJoin.allow (b x) (c x)
  have final := NativeJoin.output (NativeJoin.requireBoth (first.1 (a x)) first.2).2
  rw [List.append_assoc,S.size] at final
  change (D++U).eval? (S.bits x) = _ at final
  rw [Binary.observe,final]
  by_cases present : B x <;> simp [present]

theorem bank_exact (P : Packet) (H b : ℕ) (l : b ≤ P.w) (clock : H < 2^(b+b))
    (C : RawCircuit) (wf : C.WellFormed (width P.w)) :
    ∃ D : RawCircuit, D.length ≤ C.length+12*(P.w+2^b+1) ∧
      ∀ t < H, ∃ U : RawCircuit, U.length = 2 ∧ (D++U).WellFormed (width P.w) ∧
        ∀ i m a v, NativeFits P.w i m a →
          (inv P (D++U) i m a v = true ↔
            inv P C i m a v = true ∧ i ≤ t+1 ∧ ¬ (i = t+1 ∧ a = heads m)) := by
  obtain ⟨D,pins,fee⟩ := Bank.prepare P b l C wf
  refine ⟨D,fee,fun t ht => ?_⟩
  have high := Bank.quotient b (show t+1 < 2^(b+b) from lt_of_le_of_lt ht clock)
  have low := Nat.mod_lt (t+1) (Nat.two_pow_pos b)
  obtain ⟨U,size,ok,run⟩ := append_two pins.top (pins.high _ high)
    (pins.equal _ high) (pins.low _ low)
  refine ⟨U,size,ok,fun i m a v fit => ?_⟩
  let x : Reading P.D P.w := ⟨i,m,a,v,fit⟩
  exact (run x).trans (Bank.split P b C x (t+1))

theorem bank (P : Packet) (H b : ℕ) (l : b ≤ P.w) (clock : H < 2^(b+b))
    (C : RawCircuit) (wf : C.WellFormed (width P.w)) :
    ∃ D : RawCircuit, D.length ≤ C.length+12*(P.w+2^b+1) ∧
      ∀ t < H, ∃ U : RawCircuit, U.length ≤ 2 ∧ (D++U).WellFormed (width P.w) ∧
        ∀ i m a v, NativeFits P.w i m a →
          (inv P (D++U) i m a v = true ↔
            inv P C i m a v = true ∧ i ≤ t+1 ∧ ¬ (i = t+1 ∧ a = heads m)) := by
  obtain ⟨D,fee,run⟩ := bank_exact P H b l clock C wf
  refine ⟨D,fee,fun t ht => ?_⟩
  obtain ⟨U,size,ok⟩ := run t ht
  exact ⟨U,size.le,ok⟩

/-- If the high index is fixed, pay the last two gates for each
low index now. No upper bound on j is needed when its slice is empty. -/
theorem bank_high (P : Packet) (H b j : ℕ) (l : b ≤ P.w) (clock : H < 2^(b+b))
    (C : RawCircuit) (wf : C.WellFormed (width P.w)) :
    ∃ D : RawCircuit, D.TopologicallyWellFormed (width P.w) ∧
      D.length ≤ C.length+14*(P.w+2^b+1) ∧
      ∀ t < H, (t+1)/2^b = j → Has (Bus.panel P.D P.w) D
        (fun x => inv P C x.t x.m x.a x.v = true ∧ x.t ≤ t+1 ∧
          ¬ (x.t = t+1 ∧ x.a = heads x.m)) := by
  obtain ⟨D,pins,fee⟩ := Bank.prepare P b l C wf
  let a := j % 2^b
  have small : a < 2^b := Nat.mod_lt j (Nat.two_pow_pos _)
  let test (r : ℕ) (x : Reading P.D P.w) :=
    Bank.upper P b C a x ∧ (x.t/2^b = a → Bank.lower P b r x)
  have each (r : ℕ) (m : r ∈ Finset.range (2^b)) : Calc (Bus.panel P.D P.w) D 2 (test r) :=
    (pins.high _ small).calc.and ((pins.equal _ small).calc.imp
      (pins.low r (Finset.mem_range.mp m)).calc)
  obtain ⟨E,e,read⟩ := Bus.batch (P := test) _ each pins.top
  refine ⟨E,e.top,?_,fun t ht matchHigh => ?_⟩
  · have used := e.fee
    rw [Finset.card_range] at used
    omega
  have high := Bank.quotient b (show t+1 < 2^(b+b) from lt_of_le_of_lt ht clock)
  have index : a = (t+1)/2^b := by unfold a; rw [← matchHigh,Nat.mod_eq_of_lt high]
  apply (read ((t+1)%2^b) (Finset.mem_range.mpr (Nat.mod_lt _ (Nat.two_pow_pos b)))).change
  intro x
  unfold test
  rw [index]
  exact Bank.split P b C x _

end
end CoastlineQ.Own.Slice
#print axioms CoastlineQ.Own.Slice.bank_exact
#print axioms CoastlineQ.Own.Slice.bank
#print axioms CoastlineQ.Own.Slice.bank_high
