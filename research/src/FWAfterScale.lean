import FWLoopEnd

/-! Compare the complete row-name count bound with one half of the
    original scale, keeping three bits in reserve. -/
namespace FinalWeave.AfterScale
open KnotRoundTrip.Next CoastlineQ.Own

private theorem slack (u : ℕ) (wide : 5≤u) : 3*u+6 ≤ 2^u := by
  induction u,wide using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [pow_succ]
    omega

theorem room {u J : ℕ} (b : CoastlineQ.Own.Port.Board (3*u))
    (pos : 0<J) (large : 100*J≤u) (scale : b.page.length=J*2^u) :
    2*((2^(3*u)+1)^(Shore.width b.page)) < 2^(2^(3*u)/2-3) := by
  let w := Shore.width b.page
  have wide : 5≤u := by omega
  have width : 0<w := by
    unfold w
    rw [Crossing.dim b.valid,Coast.Native.trialBitLength]
    omega
  have lower : 2*w*(3*u+6)<2^(3*u) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (slack u wide))
      (Cube.ring_count (b:=b) pos large scale)
  rw [show 2*w*(3*u+6) = 2*((3*u+1)*w) + 10*w by ring] at lower
  have exp : 1+(3*u+1)*w < 2^(3*u)/2-3 := by omega
  have base : 2^(3*u)+1 ≤ 2^(3*u+1) := by
    have p := Nat.two_pow_pos (3*u)
    rw [pow_succ]
    omega
  apply lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left base w))
  rw [←pow_mul,show 2*2^((3*u+1)*w)=(2:ℕ)^(1+(3*u+1)*w) by rw [pow_add,pow_one]]
  exact Nat.pow_lt_pow_right (by decide) exp

end FinalWeave.AfterScale
#print axioms FinalWeave.AfterScale.room
