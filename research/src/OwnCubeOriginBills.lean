import OwnCubeOriginLeaders
import OwnPortCharge

/-! Exact charges using the original Replay.Run and ArithmeticTransfer.Joint.
The history consists of actual changes of the first compatible label
under successively longer signed requests. Its value need not be
reinterpreted as an execution time. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

open PNP.Replay (Slot Square Run Bill)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Pairs (Input)
namespace IndexSAT
variable {p : Bits} {n u : ℕ}
    (s : Supply) (P : Pairs p n) (f : Slot (3*u) → Input n)

def entry (k : ℕ) : Square (3*u) := Matrix.of fun i j =>
  if leader s P f k i=j then 1 else 0

def change (k : ℕ) := entry s P f (k+1)-entry s P f k

def history (k : ℕ) : Run (3*u) where
  replay := ⟨1,fun _ => -entry s P f 0⟩
  fast := ⟨k,fun j => change s P f j.val⟩

theorem replaced (k : ℕ) : (history s P f k).Zhat=entry s P f k-entry s P f 0 := by
  change (∑ j : Fin k, change s P f j.val)=_
  rw [Fin.sum_univ_eq_sum_range (change s P f)]
  unfold change
  rw [Finset.sum_range_sub]

theorem shared (k : ℕ) :
    (history s P f k).Zhat-(history s P f k).F=entry s P f k := by
  rw [replaced]
  change entry s P f k-entry s P f 0-(∑ _ : Fin 1, -entry s P f 0)=_
  rw [Fin.sum_univ_one]
  abel

theorem left (k : ℕ) :
    ∃ b : Bill (E:=3*u) (PNP.KernelTensor.matrix s.middle u+(history s P f k).F-
      (history s P f k).Zhat),
      b.G=0 ∧ b.L=0 ∧ ∀ q, b.price q=q*(fixup s P f k).card := by
  have eq : PNP.KernelTensor.matrix s.middle u+(history s P f k).F-
      (history s P f k).Zhat=(1 : Square (3*u))-entry s P f k := by
    rw [PNP.KernelTensor.matrix_eq s.legal,←shared s P f k]
    abel
  apply Port.support_bill
  · intro i outside j
    have m : i∈paid s P f k := by simpa [fixup] using outside
    rw [eq,Matrix.sub_apply,Matrix.one_apply,entry,Matrix.of_apply,
      (fixed s P f k i).mp m,sub_self]
  rw [eq]
  intro i j
  refine ⟨(if i=j then (1:ℤ) else 0)-(if leader s P f k i=j then 1 else 0),?_⟩
  rw [pow_zero,one_mul,Matrix.sub_apply,Matrix.one_apply,entry,Matrix.of_apply,Int.cast_sub]
  by_cases a : i=j <;> by_cases b : leader s P f k i=j <;> simp [a,b]

theorem right (k : ℕ) :
    ∃ b : Bill (E:=3*u) ((history s P f k).Zhat-(history s P f k).F),
      b.G=0 ∧ b.L=0 ∧ ∀ q, b.price q=q*(paid s P f k).card := by
  have count : (paid s P f k).card=Port.labels (leader s P f k) := by
    unfold Port.labels paid
    congr 1
    ext j
    simp
  rw [count]
  apply Port.rows_bill (leader s P f k) (fun i j => if i=j then 1 else 0)
  intro i j
  rw [shared,entry,Matrix.of_apply]
  by_cases h : leader s P f k i=j <;> simp [h]

theorem bills (k : ℕ) :
    ∃ w : PNP.ArithmeticTransfer.Joint s u, w.run=history s P f k ∧ (∀ q, w.precise q) ∧
      (∀ q, w.first.price q=q*(fixup s P f k).card) ∧
      (∀ q, w.second.price q=q*(paid s P f k).card) ∧
      ∀ q, w.charge q=q*2^(3*u) := by
  obtain ⟨a,ag,al,totalA⟩ := left s P f k
  obtain ⟨b,bg,bl,totalB⟩ := right s P f k
  refine ⟨⟨_,a,b⟩,rfl,Port.Board.exact_joint s _ a b ag al bg bl,totalA,totalB,fun q => ?_⟩
  change a.price q+b.price q=_
  rw [totalA,totalB,←Nat.mul_add,accounting]

theorem minimal (hu : 0<u) (k q : ℕ) (bits : 4*(3*u)≤q) :
    IsLeast {v : ℕ | ∃ w : PNP.ArithmeticTransfer.Joint s u, w.run=history s P f k ∧ w.precise q ∧
      w.charge q=v} (q*2^(3*u)) := by
  obtain ⟨w,r,ok,_,_,pay⟩ := bills s P f k
  refine ⟨⟨w,r,ok _,pay q⟩,?_⟩
  rintro v ⟨z,_,valid,rfl⟩
  exact PNP.ArithmeticTransfer.joint_lower z hu bits valid

end IndexSAT

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.shared
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.bills
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.minimal
