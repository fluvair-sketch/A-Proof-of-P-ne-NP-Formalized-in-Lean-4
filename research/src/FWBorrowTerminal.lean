import FWBorrowIssued

/-! The finite trace really grows before its last step.  At its endpoint
    a cheap disjunction which clears both old rows has a mixed failure on
    a previously registered row. No new step is needed to observe it. -/
namespace FinalWeave.Borrow
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native Feedback.Native
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own Quant
open CoastlineQ.Own.Cube (Fault)
open CoastlineQ.Own.Cube.Bundle (Trail)
open Cube.Pinned (GoodAt)
open scoped Classical
noncomputable section
variable {j l n : ℕ} {A : TM j} {C D G : RawCircuit} {x y p c : Bits}
    {F H : Bits → Bits} {T : Finset Bits}

theorem last_row (a : Trail.Final F H p n T) (cost : c.length≤p.length^3) :
    ∃ k<n, ¬demand p c (Trail.failure F H p k) := by
  by_contra! all
  apply a.core.whole
  refine ⟨c,cost,fun r m => ?_⟩
  obtain ⟨k,lt,rfl⟩ := a.appears.mp (Finset.mem_toList.mp m)
  exact all k lt

theorem stops (a : Trail.Final F H p n T) :
    (∀ k<n, (Trail.log F H p k).tests.length=k ∧
      Trail.failure F H p k∉(Trail.log F H p k).tests) ∧
    Trail.log F H p (n+1) = Trail.log F H p n ∧
    ∀ c : Bits, c.length≤p.length^3 →
      ∃ r∈(Trail.log F H p n).tests, ¬demand p c r := by
  refine ⟨fun k h => ⟨(a.prefixAt k h.le).2.1,(a.rows k h).2.2.1⟩,?_,?_⟩
  · have dead : Cube.Core p (Trail.log F H p n).tests.toFinset := a.stop.symm ▸ a.core
    exact ((a.prefixAt n le_rfl).1).halt dead F H
  intro c fee
  obtain ⟨k,h,bad⟩ := last_row a fee
  exact ⟨_,(a.mem le_rfl).mpr ⟨k,h,rfl⟩,bad⟩

theorem old_mixed (a : Trail.Final F H (Shore.page A l) n T)
    (one : Fault (Shore.page A l) C.encode x)
    (other : Fault (Shore.page A l) D.encode y)
    (fee : G.encode.length ≤ (Shore.page A l).length^3)
    (implements : ∀ w : Bits, w.length=width (Select.packet A l).w →
      Binary.observe G w=(Binary.observe C w || Binary.observe D w))
    (cleared : demand (Shore.page A l) G.encode x ∧ demand (Shore.page A l) G.encode y) :
    let p := Shore.page A l
    ∃ k<n, let r := Trail.failure F H p k
      r∈(Trail.log F H p n).tests ∧ r≠x ∧ r≠y ∧
      demand p C.encode r ∧ demand p D.encode r ∧ ¬demand p G.encode r ∧
      mixed (Select.packet A l) C D r := by
  intro p
  obtain ⟨k,lt,bad⟩ := last_row a fee
  let r := Trail.failure F H p k
  change ¬demand p G.encode r at bad
  have left : r≠x := fun eq => bad (eq.symm ▸ cleared.1)
  have right : r≠y := fun eq => bad (eq.symm ▸ cleared.2)
  have valid : p∈Shore.dom := NativeSafety.uniformCompactDomain_own A l
  have passC := (one.pass valid r).mpr left
  have passD := (other.pass valid r).mpr right
  have miss := mt (Cube.Block.worker A l G r).mpr bad
  have eq := ShoreGuard.reads (Select.packet A l) G (output C D Bool.or)
    (fun w h => (congrArg (fun b => b=true) (implements w h)).to_iff)
  rw [eq] at miss
  exact ⟨k,lt,(a.mem le_rfl).mpr ⟨k,lt,rfl⟩,left,right,passC,passD,bad,
    (new_failure ((Cube.Block.worker A l C r).mp passC)
      ((Cube.Block.worker A l D r).mp passD)).mp miss⟩

end
end FinalWeave.Borrow
#print axioms FinalWeave.Borrow.last_row
#print axioms FinalWeave.Borrow.stops
#print axioms FinalWeave.Borrow.old_mixed
