import OwnRadius
import OwnWindow

/-! At the original cubic bit price one can pay for a segment
of length proportional to N sqrt N. These estimates concern the
residual native machine, not the number of steps of A. -/
namespace CoastlineQ.Own.Bus
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (width)
open Quant
open scoped Classical
noncomputable section
variable {n w T : ℕ} {C : RawCircuit} {D : TMDesc}

theorem invoice (clock : w=2*n+3) (state : 2^D.w≤n) (big : 16≤n)
    (wf : C.WellFormed (width w)) (l : C.length≤expense D w (n+1) T+3*w+4) :
    C.encode.length≤16200*(n+T)^2 := by
  have max_eq : base D (n+1) T=n+1+T := max_eq_right (by omega)
  unfold expense at l
  rw [max_eq] at l
  have tight : width w+C.length+2≤90*(n+T) := by unfold width;omega
  apply (RawCircuit.encode_length_le _ _ _ rfl wf.2).trans
  calc
    _ ≤ 2*(width w+C.length+2)^2 := by nlinarith
    _ ≤ 2*(90*(n+T))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left tight 2)
    _ = 16200*(n+T)^2 := by ring

theorem priced (clock : w=2*n+3) (state : 2^D.w≤n) (big : 16≤n)
    (wf : C.WellFormed (width w)) (l : C.length≤expense D w (n+1) T+3*w+4) :
    tally C≤180*(n+T)+1 := by
  apply Nat.succ_le_succ
  by_contra! lt
  have a := (Nat.mul_self_lt_mul_self lt).trans_le (Nat.sqrt_le _)
  have h := Nat.mul_le_mul_left 2 (invoice clock state big wf l)
  exact (Nat.not_lt_of_ge (by nlinarith : 2*C.encode.length≤(180*(n+T))*(180*(n+T)))) a

theorem cheap (big : 65536≤n) (early : T≤Size.width n/256) :
    16200*(n+T)^2≤n^3 := by
  have root : 256≤Nat.sqrt n := Nat.le_sqrt.mpr big
  have low : 256*n≤Size.width n := by rw [Nat.mul_comm];exact Nat.mul_le_mul_left _ root
  have high : 128*(n+T)≤Size.width n := by omega
  calc
    _ ≤ (128*(n+T))^2 := by nlinarith
    _ ≤ (Size.width n)^2 := Nat.pow_le_pow_left high 2
    _ ≤ n^3 := Size.square n

variable {j : ℕ} (A : TM j) (x : Qualified A)

theorem true_time {f : Cfg 1 (machine A).toTM.Q}
    (path : (machine A).toTM.reachesIn T (packet A x).cfg f) (halt : (machine A).toTM.halted f)
    (big : max 65536 (2^(machine A).w)≤length A x) :
    Size.width (length A x)/256<T := by
  obtain ⟨l,state⟩ := max_le_iff.mp big
  apply lt_of_not_ge
  intro early
  have lim := early.trans (Nat.div_le_self _ _)
  have g := until_halt (P:=packet A x) (Own.legal A x).2 (Size.initial A x)
    (Size.room A x lim) path halt
  obtain ⟨C,w,p,v⟩ := g
  have cost := invoice (D:=machine A) (T:=T) (Size.clock A x) state (by omega) w p
  exact no_guard A x ⟨C,⟨w,cost.trans (cheap l early)⟩,v⟩

end
end CoastlineQ.Own.Bus
#print axioms CoastlineQ.Own.Bus.priced
#print axioms CoastlineQ.Own.Bus.true_time
