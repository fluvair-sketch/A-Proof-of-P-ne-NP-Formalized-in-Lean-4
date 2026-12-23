import OwnCubeRefundEndpoint

/-! One genuine gain of a binary place. At the new precision the
matrix changes by one integer row direction. Freezing the old
rates would save M-(q+1); repricing at a common precision costs
M more even when the increment is folded into the same output. -/
namespace CoastlineQ.Own.Cube.OriginCut.Refund
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open PNP.Determinant (Dyadic Divisible)
open Pairs (Input)
open IndexSAT

variable {p : Bits} {n u q : ℕ}
    (s : Supply) (P : Pairs p n) (z : Bits) (f : Slot (3*u) → Input n)

theorem charged (inj : Function.Injective f) (pos : 0<u)
    (bits : 4*(3*u)≤q) :
    ∃ w : PNP.ArithmeticTransfer.Joint s u, Settled s P z f q w ∧
      ∀ k, w.charge k=k*2^(3*u) := by
  obtain ⟨int,yes,high,_⟩ := deliver s P z f inj (by omega) (by omega : 2≤q)
  obtain ⟨w,time,a,d,g,l,r,acc,cost⟩ :=
    identity_bill s _ int _ (final_run s P z f inj)
  have ok := (acc _).mpr yes
  exact ⟨w,⟨time,a,d,g,⟨l,r⟩,ok,(acc _).trans high,(cost _).2.2,
    fun net => (shared w pos bits ok net).1⟩,fun k => (cost k).2.2⟩

def Upgrade (s : Supply) (P : Pairs p n) (z : Bits)
    (f : Slot (3*u) → Input n) (q : ℕ) :=
  let M := 2^(3*u)
  ∃ old new : PNP.ArithmeticTransfer.Joint s u, ∃ tick : Bill (E:=3*u) (delta s P z f q),
    Settled s P z f q old ∧ Settled s P z f (q+1) new ∧ old.run=new.run ∧
    (¬old.precise (q+1)) ∧ new.precise (q+1) ∧
    tick.G=0 ∧ tick.L=0 ∧ (delta s P z f q).rank=1 ∧
    material new.second=material old.second+material tick ∧
    material new.second=material old.second*material old.second ∧
    tick.price (q+1)=q+1 ∧
    old.charge q + tick.price (q+1) < (q+1)*M ∧
    old.charge q + tick.price (q+1) + (M-(q+1)) = new.charge (q+1) ∧
    old.charge (q+1) = new.charge (q+1) ∧
    new.charge (q+1) = old.charge q + M ∧
    (∀ v : PNP.ArithmeticTransfer.Joint s u, v.run = old.run → v.precise (q+1) →
      old.charge q+M≤v.charge (q+1)) ∧
    ∀ net : Network new, old.charge q+M≤rankCost net.parts (q+1)

theorem upgrade (inj : Function.Injective f) (sat : z∈Complexity.SAT.language)
    (pos : 0<u) (bits : 4*(3*u)≤q) (cheap : q+1<2^(3*u)) : Upgrade s P z f q := by
  obtain ⟨old,beginning,rates⟩ := charged s P z f inj pos bits
  obtain ⟨new,finish,_⟩ := charged s P z f inj pos (bits.trans (Nat.le_succ q))
  obtain ⟨_,_,_,tick,g,l,price⟩ := one_row s P z f inj (by omega) (by omega : 2≤q)
  have exact : material tick=delta s P z f q := by
    have eq := tick.identity
    rw [g,l,add_zero,add_zero] at eq
    exact eq.symm
  have simpler := (increment s P z f inj (by omega) (by omega : 2≤q)).2.2
  rw [ite_eq_left sat] at simpler
  have extra : new.charge (q+1) = old.charge q+2^(3*u) := by
    rw [finish.total,beginning.total,Nat.succ_mul]
  refine ⟨old,new,tick,beginning,finish,beginning.timeline.trans finish.timeline.symm,
    fun a => beginning.later.mp a sat,finish.now,g,l,simpler,?_,?_,price _,?_,?_,?_,extra,?_,?_⟩
  · rw [beginning.second,finish.second,exact,delta];abel
  · rw [beginning.second,finish.second,next s P z f q (by omega)]
  · rw [price,beginning.total,Nat.succ_mul q (2^(3*u))]
    exact Nat.add_lt_add_left cheap _
  · rw [extra,price,Nat.add_assoc,Nat.add_sub_of_le cheap.le]
  · rw [rates,finish.total]
  · intro v _ accurate
    rw [beginning.total,←Nat.succ_mul]
    exact PNP.ArithmeticTransfer.joint_lower v pos (bits.trans (Nat.le_succ _)) accurate
  intro net
  rw [beginning.total,←Nat.succ_mul]
  exact finish.lower net

theorem first_upgrade (inj : Function.Injective f) (sat : z∈Complexity.SAT.language)
    (wide : 2≤u) : Upgrade s P z f (4*(3*u)) := by
  have enough := Block.cheap (by omega : 6≤3*u)
  exact upgrade s P z f inj sat (by omega) le_rfl (by omega)

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.charged
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.upgrade
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.first_upgrade
