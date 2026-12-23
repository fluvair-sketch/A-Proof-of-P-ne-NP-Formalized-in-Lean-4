import OwnCharge
import OwnEnter
import OwnExit

/-! Uniform residual compiler bound on every source run, without
assuming either qualification or agreement with a decision language. -/
namespace CoastlineQ.Own.Finish
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation PNPBlueprint.FixedAlternation.NativeSafety
open KnotRoundTrip.Next
noncomputable section

theorem macro_formula (k t : ℕ) : macroPos k t = 6*k*t^2+6*t := by
  induction t with
  | zero => simp [macroPos]
  | succ t ih =>
    rw [macroPos,ih,macroLen,blockStart,blockWidth,Nat.add_sub_cancel]
    ring

def duration (j n b t : ℕ) := b+n+3*j+15+6*(j+1)*t^2+6*t

theorem duration_eq (j n b t : ℕ) :
    duration j n b t = b+n+3*j+15+macroPos (j+1) t := by
  rw [duration,macro_formula,Nat.add_assoc]

theorem bound (j n b t : ℕ) (small : b≤n) :
    1 + nativePackedTailCost b n j t ≤ Charge.steps j n t := by
  let K := (j+2)^2
  let S := (n+t+1)^2
  have a : j+2≤K := by unfold K;nlinarith
  have v : n+t+1≤S := by unfold S;nlinarith
  have h : t*(t+1)≤S := by
    rw [show S=(n+t+1)*(n+t+1) from pow_two _]
    exact Nat.mul_le_mul (by omega) (by omega)
  have time := Nat.mul_le_mul a h
  have ctl : j+2≤K*S := a.trans (Nat.le_mul_of_pos_right _ (by omega))
  have size : n+t+1≤K*S := v.trans (Nat.le_mul_of_pos_left _ (by omega))
  change 1 + (b+n+6+(2*(t*macroBound (j+1) t)+3*j+10)) ≤ 512*K*S
  rw [show 2*(t*macroBound (j+1) t) = 32*((j+2)*(t*(t+1))) by unfold macroBound;ring,
    Nat.mul_assoc 512]
  omega

variable {j t : ℕ} (A : TM j) (pad : ℕ) {f : Cfg j A.Q}

theorem coarse (r : A.reachesIn t (A.initCfg (Shore.page A pad)) f) (a : A.halted f) :
    ∃ s ≤ Charge.steps j (Shore.page A pad).length t, ∃ z,
      (machine A).toTM.reachesIn s (rawCompilerCheckpoint A (Shore.suffix pad)) z ∧
      (machine A).toTM.halted z ∧ (z.output.cells 1=Γ.one ↔ f.output.cells 1=Γ.one) := by
  let M := nativePackedCompilerTM A
  let d := encodeDesc (machine A)
  let x := d ++ Shore.suffix pad
  let prep := nativePackedPrepCost d.length x.length x.length.bits.length
  obtain ⟨u,fee,z,path,stop,bit,_⟩ := nativePackedCompiler_run A (machine A) (Shore.suffix pad) r a
  have start : M.reachesIn prep (M.initCfg x) (nativeCompilerCheckpoint A (machine A) (Shore.suffix pad)) :=
    nativeCompiler_checkpoint_exact A (machine A) (Shore.suffix pad)
  have le : prep≤u := M.reachesIn_le_halt start path stop
  obtain ⟨mid,pre,post⟩ := TM.reachesIn_prefix_internal path le
  have same := TM.reachesIn_right_unique start pre
  rw [←same] at post
  refine ⟨u-prep,?_,M.descCfg z,M.descOfTM_reachesIn post,(M.descOfTM_halted _).mpr stop,bit⟩
  have len : (Shore.page A pad).length = 2*d.length+2+x.length.bits.length := pair_length _ _
  change u ≤ prep+1+nativePackedTailCost x.length.bits.length (Shore.page A pad).length j t at fee
  apply le_trans _ (bound j (Shore.page A pad).length x.length.bits.length t (by omega))
  omega

end
end CoastlineQ.Own.Finish
#print axioms CoastlineQ.Own.Finish.duration_eq
#print axioms CoastlineQ.Own.Finish.coarse
