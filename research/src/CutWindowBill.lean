import CutShield

/-! The bill for a cut prepared independently of the row family.
The constant uses the fixed machine only. -/
namespace KnotRoundTrip.Next.Shore.Cut
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open CoastlineQ.NativeJoin (prior prior_at heads_available Loc Old)
open scoped Classical
noncomputable section
variable {P : Packet} {j t u H n k B G : ℕ} {r : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}
  {A : BoolInv 2 P.D.toTM.Q} {C : RawCircuit}

variable {F : Verdict.Rule P.D.toTM}

open PNPBlueprint.ClockDescent.BinaryClock (size_power_le_quadruple)
def coef (D : TMDesc) := 50000+6*Verdict.scale D
def window (n H : ℕ) := (n+1+H).size
def ready (D : TMDesc) (n H : ℕ) :=
  2^D.w≤n ∧ 2*(coef D*(n.size+1)*(n+H+1))^2≤n^3

theorem estimate (clk : P.w=2*n+3) (l : H≤n^2) :
    Coast.Table.price (Coast.Native.width P.w) (bound P (window n H))≤
      2*(coef P.D*(n.size+1)*(n+H+1))^2 := by
  let y := n+H+1
  let x := n.size+1
  let u := window n H
  have ub : u≤Slim.depth n := Nat.size_le.mpr (Slim.space l)
  have m := size_power_le_quadruple (n+1+H)
  rw [Nat.pow_succ] at m
  have r : 2^u+1≤5*y := by unfold u window y;omega
  have q : u+2≤4*x := by unfold x; unfold Slim.depth at ub;omega
  have v := Nat.mul_le_mul r q
  have g : P.w+1≤6*y := by unfold y;omega
  have a : Coast.Native.width P.w+2≤43*y := by unfold Coast.Native.width y;omega
  have b := Nat.mul_le_mul_left (Verdict.scale P.D) g
  have i : y≤x*y := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h := Nat.mul_le_mul_left (Verdict.scale P.D) i
  have e : Coast.Native.width P.w+bound P u+2≤coef P.D*x*y := by
    unfold bound Slim.count coef
    nlinarith
  calc
    _ ≤ 2*(Coast.Native.width P.w+bound P u+2)^2 := by
      unfold Coast.Table.price u;nlinarith
    _ ≤ 2*(coef P.D*x*y)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)

theorem cap {D : TMDesc} (h : ready D n H) : H≤n^2 := by
  apply Slim.inside
  refine le_trans ?_ h.2
  have c : 200000000≤2*(coef D)^2 := by
    have l : 10000≤coef D := by unfold coef;omega
    exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left l 2)
  rw [Slim.budget,Nat.mul_pow,Nat.mul_pow]
  have u := Nat.mul_le_mul_right ((n.size+1)^2*(n+H+1)^2) c
  nlinarith
theorem elements {D : TMDesc} (h : ready D n H) :
    D.w<window n H+1 ∧ n+1+H<2^window n H ∧ window n H+1≤2*n+3 := by
  have e := Nat.lt_size.mpr (show 2^D.w≤n+1+H from h.1.trans (by omega))
  have y : window n H≤Slim.depth n := Nat.size_le.mpr (Slim.space (cap h))
  exact ⟨Nat.lt_succ_of_lt e,Nat.lt_size_self _,(Nat.succ_le_succ y).trans (Slim.depth_small n)⟩

theorem later (D : TMDesc) (c d : ℕ) :
    ∃ N, ∀ n≥N, ready D n (c*n*(n.size+1)^d) := by
  let K := 2*(coef D*(c+2))^2
  obtain ⟨m,h⟩ := Level.absorb K (2*(d+1))
  refine ⟨max m (2^D.w),fun n u => ?_⟩
  obtain ⟨l,e⟩ := max_le_iff.mp u
  have pos : 1≤n := (show 1≤2^D.w from Nat.two_pow_pos _).trans e
  have t : n≤n*(n.size+1)^d := Nat.le_mul_of_pos_right _ (by positivity)
  have a : n+c*n*(n.size+1)^d+1≤ (c+2)*n*(n.size+1)^d := by nlinarith
  refine ⟨e,?_⟩
  calc
    _ ≤ 2*(coef D*(n.size+1)*((c+2)*n*(n.size+1)^d))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ a) _)
    _ = K*(n.size+1)^(2*(d+1))*n^2 := by
      rw [Nat.mul_comm 2 (d+1),Nat.pow_mul,Nat.pow_succ _ d];unfold K;ring
    _ ≤ n*n^2 := Nat.mul_le_mul_right _ (h n l)
    _ = n^3 := by ring

end
end KnotRoundTrip.Next.Shore.Cut
