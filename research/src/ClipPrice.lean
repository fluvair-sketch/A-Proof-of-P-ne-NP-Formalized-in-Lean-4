import ClipBuild

/-! A completely paid guard from any sufficiently short rejecting
run. The terminal test is included. No extra post-halt hypotheses. -/
namespace KnotRoundTrip.Next.Shore.Clip
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open CoastlineQ.NativeJoin (Old Loc prior prior_at)
open scoped Classical
noncomputable section
variable {P : Packet} {H t j n : ℕ} {U : Finset Writable}
  {ctrl : ℕ → Meta P.D.toTM.Q} {ink : ℕ → Writable → Γ}
  {A : BoolInv 2 P.D.toTM.Q} {m : Meta P.D.toTM.Q} {a : Addr}
  {v : Old} {r : Bits}

theorem estimate {w : ℕ} (clk : w=2*n+3) (l : 0<n) :
    Coast.Table.price (Coast.Native.width w) (bill w H) ≤
      32000000*n^2*(H+1)^2 := by
  let g := bill w H
  let W := Coast.Native.width w
  have m : W≤41*n := by unfold W Coast.Native.width;omega
  have u : g≤3096*(H+1)*n := by
    calc
      _ ≤ 516*(H+1)*(6*n) := Nat.mul_le_mul_left _ (by omega)
      _ = 3096*(H+1)*n := by ring
  have v : W+g+2≤4000*(H+1)*n := by
    have s : n≤(H+1)*n := Nat.le_mul_of_pos_left n (by omega)
    rw [Nat.mul_assoc] at u
    rw [Nat.mul_assoc];omega
  calc
    _ ≤ 2*(W+g+2)^2 := by change Coast.Table.price W g≤_;unfold Coast.Table.price;nlinarith
    _ ≤ 2*(4000*(H+1)*n)^2 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left v _)
    _ = _ := by ring

theorem under {L : ℕ} (l : H≤L) (a : 0<L) (room : 128000000*n^2≤L) :
    32000000*n^2*(H+1)^2 ≤ L^3 := by
  calc
    _ ≤ 32000000*n^2*(2*L)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 128000000*n^2*L^2 := by ring
    _ ≤ L*L^2 := Nat.mul_le_mul_right _ room
    _ = L^3 := by ring

theorem allowed {L : ℕ} (p : Negative P.D P.w P.d P.cfg)
    {f : Cfg 1 P.D.toTM.Q} (go : P.D.toTM.reachesIn H P.cfg f)
    (stop : P.D.toTM.halted f) (t : H≤P.d)
    (clk : P.w=2*n+3) (l : 0<n) (budget : 32000000*n^2*(H+1)^2≤L^3) :
    ∃ C, solves P C ∧ C.encode.length≤L^3 := by
  obtain ⟨C,u,_,c⟩ := upper p go stop t
  exact ⟨C,u,c.trans ((estimate clk l).trans budget)⟩

theorem cubic (p : Negative P.D P.w P.d P.cfg)
    {f : Cfg 1 P.D.toTM.Q} (go : P.D.toTM.reachesIn H P.cfg f)
    (stop : P.D.toTM.halted f) (t : H≤P.d)
    (clk : P.w=2*n+3) (l : 0<n) (budget : 32000000*(H+1)^2≤n) :
    ∃ C, solves P C ∧ C.encode.length≤n^3 := by
  refine allowed p go stop t clk l ?_
  rw [show 32000000*n^2*(H+1)^2=32000000*(H+1)^2*n^2 by ring,
    show n^3=n*n^2 by ring]
  exact Nat.mul_le_mul_right _ budget

end
end KnotRoundTrip.Next.Shore.Clip
