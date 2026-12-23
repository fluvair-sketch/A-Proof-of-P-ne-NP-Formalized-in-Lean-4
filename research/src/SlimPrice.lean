import SlimBuild
import PNPBlueprint.ClockDescent.BinaryClock

/-! A rejecting trajectory of H ticks needs O(N + H log N) gates
when the actual heads fit in a quadratic window. Both the high-bit
comparisons and the unary locations of every parent are paid. -/
namespace KnotRoundTrip.Next.Shore.Slim
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open Coast.Table (atBit)
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open BoolFormula (var conj disj neg tru fls)
open scoped Classical
noncomputable section
variable {D : TMDesc} {n k j w u x H : ℕ} {X : Type}

def depth (n : ℕ) := 2*n.size+2
def budget (n H : ℕ) := 200000000*(n.size+1)^2*(n+H+1)^2
theorem depth_small (n : ℕ) : depth n+1≤2*n+3 := by
  have u : n.size≤n := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold depth;omega

theorem basic (n : ℕ) : (n+1)^2<2^(depth n) := by
  calc
    _ ≤ (2^n.size)^2 := Nat.pow_le_pow_left (Nat.lt_size_self n) _
    _ = 2^(2*n.size) := by rw [←Nat.pow_mul,Nat.mul_comm n.size]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by unfold depth;omega)

theorem space (h : H≤n^2) : n+1+H<2^(depth n) :=
  lt_of_le_of_lt (by nlinarith : n+1+H≤(n+1)^2) (basic n)

theorem clock (h : H≤n^2) : H≤2^(2*n+2) := by
  have t := (space h).le
  have e := Nat.pow_le_pow_right (by decide : 0<2)
    (show depth n≤2*n+2 by have := depth_small n;omega)
  exact (Nat.le_add_left _ _).trans (t.trans e)

theorem price (n H : ℕ) :
    Coast.Table.price (Coast.Native.width (2*n+3)) (count (2*n+3) (depth n) H)≤budget n H := by
  let G := count (2*n+3) (depth n) H
  let W := Coast.Native.width (2*n+3)
  have m : W+G+2≤10000*(n.size+1)*(n+H+1) := by
    unfold W G Coast.Native.width count depth
    nlinarith
  calc
    _ ≤ 2*(W+G+2)^2 := by change Coast.Table.price W G≤_;unfold Coast.Table.price;nlinarith
    _ ≤ 2*(10000*(n.size+1)*(n+H+1))^2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left m _)
    _ = _ := by unfold budget;ring

theorem inside (p : budget n H≤n^3) : H≤n^2 := by
  have h : (n+H+1)^2≤n^3 := le_trans
    (Nat.le_mul_of_pos_left _ (by positivity)) p
  by_contra! z
  have t : n^4≤(n+H+1)^2 := by
    rw [show (4:ℕ)=2*2 by decide,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by omega) _
  have v : (n^2+1)^2≤(n+H+1)^2 := Nat.pow_le_pow_left (by omega) _
  nlinarith [show n^3≤n^4 by
    by_cases q : n=0
    · simp [q]
    exact Nat.pow_le_pow_right (by omega) (by omega)]

theorem proved {P : Packet} (clk : P.w=2*n+3) (fit : P.D.w<depth n)
    (loc : metaAtMost (n+1) (viewMeta P.cfg))
    (neg : Negative P.D P.w P.d P.cfg) {f : Cfg 1 P.D.toTM.Q}
    (go : P.D.toTM.reachesIn H P.cfg f) (done : P.D.toTM.halted f)
    (cap : H≤P.d) (window : H≤n^2) :
    ∃ C, Clip.solves P C ∧ C.encode.length≤budget n H := by
  obtain ⟨C,a,_,b⟩ := upper neg fit loc (space window)
    (by rw [clk];exact depth_small n) go done cap
  rw [clk] at b
  exact ⟨C,a,b.trans (price n H)⟩

end
end KnotRoundTrip.Next.Shore.Slim
