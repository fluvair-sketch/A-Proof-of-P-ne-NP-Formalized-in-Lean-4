import Std

/-! A 9-label prefix block. Finite integer arithmetic only.
All reductions are checked by the kernel. We use explicit 9-term sums. -/
namespace KnotRoundTrip.Nine
abbrev I := Fin 9
abbrev Mat := I → I → Int

def p : I → I
  | 0 => 3 | 1 => 5 | 2 => 7 | 3 => 6 | 4 => 8 | 5 => 1 | 6 => 0 | 7 => 2 | 8 => 4
def rev : I → I
  | 0 => 6 | 1 => 5 | 2 => 7 | 3 => 0 | 4 => 8 | 5 => 1 | 6 => 3 | 7 => 2 | 8 => 4
def c (i : I) : I := i+8

def pref (i j : I) : Int := if 0 < j ∧ j ≤ i then 1 else 0
def A (i j : I) := pref i j-pref (p i) j
def B (i j : I) := pref (p i) j-pref (c i) j
def dot (x : I → Int) := x 0+x 1+x 2+x 3+x 4+x 5+x 6+x 7+x 8
def mul (M N : Mat) : Mat := fun i j => dot (fun k => M i k * N k j)
def residual (M : Mat) (i j : I) := M i j - mul (mul M M) M i j

theorem genuine : (∀ i, rev (p i)=i ∧ p (rev i)=i) ∧ p 0≠c 0 := by decide +kernel

theorem visible :
    A 0 1 - mul A A 0 1 = -1 ∧ residual A 0 1 = -3 := by decide +kernel

set_option maxHeartbeats 6000000 in
theorem hidden : ∀ i j, residual A i j % 3=0 ∧ residual B i j % 3=0 := by
  decide +kernel
end KnotRoundTrip.Nine
