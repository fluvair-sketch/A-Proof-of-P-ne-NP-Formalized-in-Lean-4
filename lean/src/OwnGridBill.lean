import OwnGrid

/-! A single linear bound for all paid stages of the grid. -/
namespace CoastlineQ.Own.Plain
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section

def scaleCost (D : TMDesc) (u p : ℕ) := Motion.startup D p+Motion.phaseCost D u p+400

theorem charge {D : TMDesc} {u p w b R k e s n : ℕ}
    (q : s≤2*(R+1)+2*k) (lines : e=k+1)
    (l : n≤Motion.startup D p*(w+1)+100*w+28*2^b+112 +
      (40*(w+1)+(Motion.phaseCost D u p+50)*e+(24*s+1)+1)+1) :
    n≤scaleCost D u p*(w+2^b+R+k+1) := by
  have h := Nat.mul_le_mul_left (Motion.startup D p)
    (show w+1≤w+2^b+R+k+1 by omega)
  have i := Nat.mul_le_mul_left (Motion.phaseCost D u p)
    (show e≤w+2^b+R+k+1 by omega)
  have one := Nat.two_pow_pos b
  rw [Nat.add_mul (Motion.phaseCost _ _ _)] at l
  unfold scaleCost
  rw [Nat.add_mul,Nat.add_mul (Motion.startup _ _)]
  omega

end
end CoastlineQ.Own.Plain
#print axioms CoastlineQ.Own.Plain.charge
