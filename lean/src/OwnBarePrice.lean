import OwnBarePrefixReturn
import OwnSlicePrice
import OwnScale

/-! The number of source steps is fixed by the page length alone.
    Its serialized cost and physical stop time both fit a cubic allowance. -/
namespace CoastlineQ.Own.Bare
open Complexity Complexity.TM Complexity.NTM.SingleTape
open KnotRoundTrip.Next
noncomputable section

variable {j : ℕ} (A : TM j)

theorem trim (pad : ℕ) {r R : ℕ} {f : Cfg 1 (machine A).toTM.Q}
    (p : (machine A).toTM.reachesIn r (Select.packet A pad).cfg f)
    (clock : r≤(Select.packet A pad).d)
    (radius : Motion.radius (machine A).toTM (Select.packet A pad).cfg r R) (pos : 1≤R) :
    r<2^(Select.packet A pad).w ∧ 1≤min R (2^(Select.packet A pad).w-1) ∧
      Motion.radius (machine A).toTM (Select.packet A pad).cfg r
        (min R (2^(Select.packet A pad).w-1)) := by
  obtain ⟨B,base,room⟩ := Select.space A pad
  have wide : 0<(Select.packet A pad).w := by
    change 0<Shore.span A pad
    rw [Shore.time_level]
    omega
  have two := Nat.one_lt_two_pow (Nat.ne_of_gt wide)
  refine ⟨by omega,by omega,fun i u => ?_⟩
  obtain ⟨a,c,o⟩ := Motion.natural p base u
  obtain ⟨aa,cc,oo⟩ := radius _ u
  exact ⟨le_min aa (a.trans (by omega)),le_min cc (c.trans (by omega)),
    le_min oo (o.trans (by omega))⟩

private theorem stop_bound (pad : ℕ) {t : ℕ} (ht : 0<t) :
    stopAt A pad t ≤ Charge.steps j (Shore.page A pad).length t := by
  have lead : delay A pad ≤ 2*(Shore.page A pad).length+6 := by
    have size : (Shore.page A pad).length =
        2*(encodeDesc (machine A)).length+2+(Shore.total A pad).length := pair_length _ _
    unfold delay
    omega
  have cap := MacroPath.length_bound (j+1) 0 t
  have exactTime : MacroPath.duration (j+1) 0 t = macroPos (j+1) t := by
    simpa only [macroPos,Nat.zero_add] using MacroPath.positions (j+1) 0 t
  rw [exactTime,Nat.zero_add] at cap
  have live : 1 ≤ macroPos (j+1) t := by rw [Finish.macro_formula];omega
  have run : macroPos (j+1) t-1+1 ≤ t*macroBound (j+1) t := by
    rw [Nat.sub_add_cancel live]
    exact cap
  exact (Charge.estimate (j:=j) (n:=(Shore.page A pad).length) (t:=t)
    (s:=macroPos (j+1) t-1) (r:=0) (b:=0) lead run (Nat.zero_le _) (Nat.zero_le _)).1

private theorem many (pad : ℕ) {t : ℕ} (large : 2≤t) :
    t^2≤(returnTimes A pad t).card*2 := by
  rw [return_count,pow_two,Nat.mul_assoc]
  have h : 3≤3*(j+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  apply le_trans _ (Nat.mul_le_mul_right (t*(t-1)) h)
  rw [←Nat.mul_assoc,Nat.mul_comm 3 t,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem enough (k m : ℕ) (kp : 0<k) :
    ∃ K N : ℕ, 0<K ∧ ∀ pad : ℕ, N≤(Shore.page A pad).length →
      ∃ t : ℕ, 2≤t ∧ (Shore.page A pad).length^3≤K*(returnTimes A pad t).card ∧
        m≤(Shore.page A pad).length ∧ stopAt A pad t≤(Select.packet A pad).d ∧
        (k*((Shore.page A pad).length+t+1))^2≤(Shore.page A pad).length^3 := by
  let B := max k (Charge.coef j)
  have kb : k≤B := le_max_left _ _
  have bp : 0<B := kp.trans_le kb
  refine ⟨(16*B)^2*2,max m (max 16 ((8*B)^2)),by positivity,fun pad g => ?_⟩
  let n := (Shore.page A pad).length
  let t := Slice.fuel B n
  obtain ⟨start,big⟩ := max_le_iff.mp g
  obtain ⟨sixteen,large⟩ := max_le_iff.mp big
  obtain ⟨pos,paid,lower⟩ := Slice.funds bp large
  have two : 2≤t := by
    apply (Nat.le_div_iff_mul_le (show 0<4*B by positivity)).mpr
    have ample : 8*B≤Nat.sqrt n := Nat.le_sqrt'.mpr large
    have cnt := Nat.mul_le_mul_left n ample
    have gt := Nat.le_mul_of_pos_left (8*B) (by omega : 0<n)
    unfold Size.width
    omega
  refine ⟨t,two,?_,start,?_,(Nat.pow_le_pow_left (Nat.mul_le_mul_right _ kb) _).trans paid⟩
  · rw [Nat.mul_assoc,Nat.mul_comm 2]
    exact lower.trans (Nat.mul_le_mul_left _ (many A pad two))
  · have deadline : (Select.packet A pad).d=2^(2*n+2) :=
      congrArg (fun i => (2:ℕ)^i) (Coast.Native.original_width (total:=Shore.total A pad) _
        (Coast.Native.room (machine A))).2.1
    have factor : Charge.coef j≤B^2 := by
      rw [pow_two]
      exact (le_max_right k (Charge.coef j)).trans (Nat.le_mul_of_pos_right _ bp)
    calc
      stopAt A pad t ≤ Charge.steps j n t := stop_bound A pad pos
      _ ≤ (B*(n+t+1))^2 := by rw [mul_pow];exact Nat.mul_le_mul_right _ factor
      _ ≤ n^3 := paid
      _ ≤ 2^(n-1) := ScaleBound.growth n sixteen
      _ ≤ 2^(2*n+2) := Nat.pow_le_pow_right (by decide) (by omega)
      _ = (Select.packet A pad).d := deadline.symm

end
end CoastlineQ.Own.Bare
#print axioms CoastlineQ.Own.Bare.trim
#print axioms CoastlineQ.Own.Bare.enough
