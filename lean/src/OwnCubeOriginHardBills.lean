import OwnCubeOriginDepth

/-! Reprice the history produced by the guarded reader itself.
The replacement is an ordered list of changes of actual labels.
A SAT-dependent jump can move the whole remaining price between
the two bills, with no change to their sum. -/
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

open PNP.Weaving (Supply)
open PNP.Replay (Square Slot Run Bill)
open Complexity.SAT
open Pairs (Input)
namespace IndexSAT.Switch
variable {p : Bits} {n u : ℕ} (s : Supply) (P : Pairs p n)
    (z : Bits) (f : Slot (3*u) → Input n)

def table (k : ℕ) : Square (3*u) := Matrix.of fun i j =>
  if leader s P z f k i=j then 1 else 0

def step (k : ℕ) := table s P z f (k+1)-table s P z f k

def run (k : ℕ) : Run (3*u) where
  replay := ⟨1,fun _ => -table s P z f 0⟩
  fast := ⟨k,fun j => step s P z f j.val⟩

theorem read (k : ℕ) : table s P z f k=entry s P f (level n z k) := by
  rw [table,equal];rfl

theorem actual_run (k : ℕ) :
    (run s P z f k).F=(history s P f (level n z k)).F ∧
    (run s P z f k).Zhat=(history s P f (level n z k)).Zhat := by
  have start : table s P z f 0=entry s P f 0 := by
    rw [read,level]
    split <;> rfl
  constructor
  · change (∑ _ : Fin 1, -table s P z f 0)=(∑ _ : Fin 1, -entry s P f 0)
    rw [start]
  rw [replaced]
  change (∑ i : Fin k, step s P z f i.val)=_
  rw [Fin.sum_univ_eq_sum_range (step s P z f)]
  unfold step
  rw [Finset.sum_range_sub,start,read]

theorem bills (k : ℕ) :
    ∃ w : PNP.ArithmeticTransfer.Joint s u, w.run=run s P z f k ∧ (∀ q, w.precise q) ∧
      (∀ q, w.first.price q=q*(fixup s P z f k).card) ∧
      (∀ q, w.second.price q=q*(paid s P z f k).card) ∧
      ∀ q, w.charge q=q*2^(3*u) := by
  obtain ⟨original,fast⟩ := actual_run s P z f k
  have one : ∃ a : Bill (E:=3*u) (PNP.KernelTensor.matrix s.middle u+
        (run s P z f k).F-(run s P z f k).Zhat), a.G=0 ∧ a.L=0 ∧
        ∀ q, a.price q=q*(fixup s P z f k).card := by
    rw [original,fast,fixup,paid_eq]
    exact left s P f _
  have two : ∃ a : Bill (E:=3*u) ((run s P z f k).Zhat-(run s P z f k).F),
      a.G=0 ∧ a.L=0 ∧ ∀ q, a.price q=q*(paid s P z f k).card := by
    rw [original,fast,paid_eq]
    exact right s P f _
  obtain ⟨a,ag,al,ca⟩ := one
  obtain ⟨b,bg,bl,cb⟩ := two
  refine ⟨⟨_,a,b⟩,rfl,Port.Board.exact_joint s _ a b ag al bg bl,ca,cb,fun q => ?_⟩
  change a.price q+b.price q=_
  rw [ca,cb,←Nat.mul_add,fixup,paid_eq]
  exact congrArg (q*·) (accounting s P f _)

theorem minimum (pos : 0<u) (k q : ℕ) (bits : 4*(3*u)≤q) :
    IsLeast {v : ℕ | ∃ w : PNP.ArithmeticTransfer.Joint s u,
      w.run=run s P z f k ∧ w.precise q ∧ w.charge q=v} (q*2^(3*u)) := by
  obtain ⟨w,r,ok,_,_,pay⟩ := bills s P z f k
  refine ⟨⟨w,r,ok _,pay q⟩,?_⟩
  rintro v ⟨d,_,valid,rfl⟩
  exact PNP.ArithmeticTransfer.joint_lower d pos bits valid

theorem counts (inj : Function.Injective f) :
    let m := 2^(3*u)
    (fixup s P z f (n+n)).card=(if z∈SAT.language then m-1 else 0) ∧
    (paid s P z f (n+n)).card=(if z∈SAT.language then 1 else m) ∧
    (fixup s P z f (n+n+1)).card=0 ∧ (paid s P z f (n+n+1)).card=m := by
  have identity (k) : (fixup s P z f k).card+(paid s P z f k).card=2^(3*u) := by
    rw [fixup,paid_eq]
    exact accounting s P f _
  have a := identity (n+n)
  have b := identity (n+n+1)
  rw [cost_before s P z f inj] at a
  rw [cost_after s P z f inj] at b
  refine ⟨?_,cost_before s P z f inj,by omega,cost_after s P z f inj⟩
  split <;> split at a <;> first | contradiction | omega

theorem final (inj : Function.Injective f) :
    table s P z f (n+n+1)=PNP.KernelTensor.matrix s.middle u := by
  have hits (i) : leader s P z f (n+n+1) i=i := by
    have selected : leader s P z f (n+n+1) i ∈
        Finset.univ.filter (fun j => response s P (f i) (f j) z (n+n+1)=true) :=
      Finset.min'_mem _ _
    have yes := (Finset.mem_filter.mp selected).2
    exact (inj ((after s P (f i) _ z (Nat.lt_succ_self _)).mp yes)).symm
  rw [PNP.KernelTensor.matrix_eq s.legal]
  ext i j
  simp [table,Matrix.one_apply,hits]
end IndexSAT.Switch

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.Switch.actual_run
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.Switch.bills
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.Switch.minimum
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.Switch.counts
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.Switch.final
