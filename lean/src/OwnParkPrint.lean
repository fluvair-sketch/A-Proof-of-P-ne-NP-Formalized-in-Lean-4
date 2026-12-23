import OwnFields
import OwnColor

/-! Cost of the parked input and conditional output-head constraints. -/
namespace CoastlineQ.Own.Park
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast
open Quant.Early
open Anchor (states constant control)
open scoped Classical
noncomputable section
variable {D : TMDesc} {w : ℕ}

theorem output (fit : D.w<w) :
    Tests D w (6*w+3) (fun _ m _ _ => m.outHead=1) := by
  apply Anchor.word (D:=D) (4*w) 1 Native.Meta.outHead (by unfold Native.width;omega)
    (Nat.one_lt_two_pow (by omega))
  intro t m a v h
  refine ⟨h.2.2.2.1,Nat.toBits w t ++ Nat.toBits w m.state.val ++
    Nat.toBits w m.inputHead ++ Nat.toBits w m.workHead,
    (Native.keepAddressBits w (a 0) ++ Native.keepAddressBits w (a 1)) ++
    (Native.initialValueBits (v 0) ++ Native.initialValueBits (v 1)),?_,?_⟩
  · simp only [Native.format,Native.typedInvHeader,List.append_assoc]
  simp only [List.length_append,Nat.length_toBits];omega

theorem state (fit : D.w<w) (P : D.toTM.Q → Prop) :
    Tests D w ((6*w+7)*(states D).length+1) (fun _ m _ _ => P m.state) := by
  apply (Tests.collect (D:=D) (states D) (fun q _ m _ _ => m.state=q → P q)
    (fun q _ => (control fit q).implies (constant (P q)))).adjust le_rfl
  intro _ m _ _
  exact ⟨fun h => h m.state (by simp [states]) rfl,fun h _ _ e => e ▸ h⟩

def park {Q : Type} (F : Color Q) (a : ℕ) (m : Native.Meta Q) :=
  m.inputHead=a ∧ F.valid m.state ∧ (F.one m.state → m.outHead=1)

theorem print (F : Color D.toTM.Q) (fit : D.w<w) {a : ℕ} (small : a<2^w) :
    Tests D w ((14*(states D).length+16)*(w+1)) (fun _ m _ _ => park F a m) := by
  have s := (state fit F.valid).both ((state fit F.one).implies (output fit))
  apply ((Anchor.input a small).both s).adjust
  · simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.mul_comm w (states D).length]
    omega
  intros; rfl

end
end CoastlineQ.Own.Park
#print axioms CoastlineQ.Own.Park.print
