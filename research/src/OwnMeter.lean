import OwnCharge

/-! One absolute constant for each fixed finite table and pair
of period parameters. The variable term is linear times one
binary length, before original unary serialization. -/
namespace CoastlineQ.Own.Charge
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast
open scoped Classical
noncomputable section

def work (z : ℕ) := z*(z.size+1)
def slope (j : ℕ) := 4+((coef j).size+3)*(2*coef j+1)
def factor (D : TMDesc) (u p j : ℕ) := Motion.fee D u p*slope j+29
def multiplier (D : TMDesc) (u p j : ℕ) := 2*factor D u p j

theorem size_mul (c a : ℕ) : (c*a).size≤c.size+a.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact (Nat.mul_le_mul_left _ (Nat.lt_size_self a).le).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self _) (Nat.two_pow_pos _))

theorem size_steps (j n t : ℕ) :
    (steps j n t).size+1≤((coef j).size+3)*((n+t+1).size+1) := by
  unfold steps
  rw [pow_two]
  have a := size_mul (coef j) ((n+t+1)*(n+t+1))
  have b := size_mul (n+t+1) (n+t+1)
  rw [Nat.mul_add ((coef j).size+3),Nat.mul_one ((coef j).size+3),Nat.add_mul (coef j).size]
  omega

variable {D : TMDesc} {w n j t r k b : ℕ}
theorem units (clock : w=2*n+3) (wide : b≤(steps j n t).size)
    (radius : r≤span j n t) (changes : k≤span j n t) :
    w+1+(b+1)*(r+k+1)≤slope j*work (n+t+1) := by
  let z := n+t+1
  have l : z≤work z := Nat.le_mul_of_pos_right z (Nat.succ_pos _)
  have i : w+1≤4*work z := by change n+t+1≤_ at l;omega
  have d : r+k+1≤(2*coef j+1)*z := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    change r≤coef j*z at radius
    change k≤coef j*z at changes
    have bz : 0<z := Nat.succ_pos _
    omega
  have low : b+1≤((coef j).size+3)*(z.size+1) :=
    (Nat.succ_le_succ wide).trans (size_steps j n t)
  apply (Nat.add_le_add i (Nat.mul_le_mul low d)).trans
  change _≤slope j*work z
  unfold work slope
  exact le_of_eq (by ring)

theorem cost (D : TMDesc) (u p : ℕ) (clock : w=2*n+3) (wide : b≤(steps j n t).size)
    (radius : r≤span j n t) (changes : k≤span j n t) :
    Native.width w + Motion.cost D u p w b r k + 2≤factor D u p j*work (n+t+1) := by
  have s := Nat.mul_le_mul_left (Motion.fee D u p) (units clock wide radius changes)
  rw [←Nat.mul_assoc] at s
  change Motion.cost _ _ _ _ _ _ _ ≤ _ at s
  have l : n+t+1≤work (n+t+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold factor Native.width
  rw [Nat.add_mul]
  omega

theorem bill (D : TMDesc) (u p : ℕ) (clock : w=2*n+3) (wide : b≤(steps j n t).size)
    (radius : r≤span j n t) (changes : k≤span j n t) :
    Table.price (Native.width w) (Motion.cost D u p w b r k)≤
      (multiplier D u p j*work (n+t+1))^2 := by
  let m := Motion.cost D u p w b r k
  have h := cost D u p clock wide radius changes
  calc
    _ ≤ 2*(Native.width w+m+2)^2 := by change Table.price (Native.width w) m≤_;unfold Table.price;nlinarith
    _ ≤ 2*(factor D u p j*work (n+t+1))^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)
    _ ≤ _ := by unfold multiplier;rw [Nat.mul_assoc];nlinarith

end
end CoastlineQ.Own.Charge
#print axioms CoastlineQ.Own.Charge.units
#print axioms CoastlineQ.Own.Charge.bill
