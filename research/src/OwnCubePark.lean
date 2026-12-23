import OwnCubeHome
import OwnPark
import OwnDonorHead

/-! This guard restricts only the input head and the control.
It is inductive even across transitions into the halt state.
It does not claim that a halted output is correct on its own. -/
namespace CoastlineQ.Own.Cube.Pinned
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Coast.Native
open Quant
open scoped Classical
noncomputable section

variable {k : ℕ} (A : TM k) (i : ℕ)

def allowed (m : Meta (machine A).toTM.Q) :=
  m.inputHead=Park.origin A ∧ (Park.colors A).valid m.state

def copies := 7*(Anchor.states (machine A)).length+10

theorem fits : Park.origin A < 2^(Select.packet A i).w := by
  have h := (Bare.initial A i).1
  change Park.origin A≤(Shore.page A i).length+1 at h
  change Park.origin A < 2^Shore.span A i
  rw [Shore.time_level]
  exact lt_of_le_of_lt (by omega) Nat.lt_two_pow_self

theorem first :
    allowed A (Stop.project (Select.packet A i).w (viewMeta (Select.packet A i).cfg)) := by
  refine ⟨Park.clip (fits A i),?_⟩
  let q := (nativeCompilerCheckpoint A (machine A) (Shore.suffix i)).state
  change (Park.lift _ (Park.native A)).valid (Control.code _ q)
  rw [Park.life]
  rfl

theorem step (norm : Reset.marked A) (m : Meta (machine A).toTM.Q)
    (v : NativeJoin.Old) (go : m.state≠(machine A).toTM.qhalt) (ready : allowed A m) :
    allowed A (Stop.project (Select.packet A i).w (Staged.after (Select.packet A i) m v)) := by
  let p := (Select.packet A i).cfg.input.cells m.inputHead
  have early : p≠Γ.start := by
    unfold p
    rw [ready.1]
    exact Bare.away A i
  let d := (machine A).toTM.δ m.state p (fun _ => v (.inr false)) (v (.inr true))
  obtain ⟨valid,h⟩ := Park.lifted _ (Park.native A) (Park.native_ok A norm)
    m.state p (v (.inr false)) (v (.inr true)) go ready.2
  refine ⟨?_,valid⟩
  change Stop.clip (Select.packet A i).w (moveIndex m.inputHead d.2.2.2.1)=Park.origin A
  have dir : d.2.2.2.1=idleDir p := h.1
  rw [dir,idleDir,ite_eq_right early,moveIndex,ready.1,Park.clip (fits A i)]

theorem build :
    ∃ D : RawCircuit, D.WellFormed (width (Select.packet A i).w) ∧
      D.length≤copies A*((Select.packet A i).w+1) ∧
      Across.sees (Select.packet A i) (allowed A) (inv (Select.packet A i) D) := by
  let P := Select.packet A i
  have codec := (Select.codec A i).fit
  have inp := Anchor.input (D:=machine A) _ (fits A i)
  have ctrl := Park.state (D:=machine A) codec (Park.colors A).valid
  have rule : Early.Tests P.D P.w (copies A*(P.w+1)) (fun _ m _ _ => allowed A m) := by
    apply (inp.both ctrl).adjust
    · change 6*P.w+3+((6*P.w+7)*(Anchor.states (machine A)).length+1)+1≤_
      unfold copies
      nlinarith
    intros; rfl
  exact Across.render (P:=P) rule

end
end CoastlineQ.Own.Cube.Pinned
#print axioms CoastlineQ.Own.Cube.Pinned.first
#print axioms CoastlineQ.Own.Cube.Pinned.step
#print axioms CoastlineQ.Own.Cube.Pinned.build
