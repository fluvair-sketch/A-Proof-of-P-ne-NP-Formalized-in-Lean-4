import Sliding
import CrossBound

/-! # Counting complete guessed answers, not guessed bits

On A times B, any guessed output vector may be the sum of an arbitrary
function of the left block and an arbitrary function of the right block.
Only equality to this entire word is credited. Replacing a genuine witness
check by this easier event gives an upper bound, never a lower bound.
-/
namespace RectangleCount
open GateSelf WalshCube Finset
open scoped Classical
noncomputable section
variable {n r : ℕ}

abbrev L (n : ℕ) := Vec n
abbrev R (n r : ℕ) := Vec (n+r)

def area (A : Finset (L n)) (B : Finset (R n r)) : ℚ := (A.card:ℚ) * B.card

def mass (A : Finset (L n)) (B : Finset (R n r)) (E : L n → R n r → Prop) : ℚ :=
  ∑ u ∈ A, ∑ v ∈ B, if E u v then 1 else 0

def count (A : Finset (L n)) (B : Finset (R n r)) (f : L n → Vec r) (g : R n r → Vec r) : ℚ :=
  mass A B (fun u v => Sliding.block u v = f u + g v)

def wave (A : Finset (L n)) (B : Finset (R n r)) (f : L n → Vec r) (g : R n r → Vec r)
    (a : Vec r) := ∑ u ∈ A, ∑ v ∈ B, chi a (Sliding.block u v) * chi a (f u) * chi a (g v)

theorem product (a x y : Vec r) : chi a (x+y) = chi a x * chi a y := by
  have sum : dot a (x+y) = dot a x + dot a y := by
    simp only [dot,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  unfold chi
  rw [sum]
  have casesF : ∀ z : F, z=0 ∨ z=1 := by decide
  rcases casesF (dot a x) with h|h <;> rcases casesF (dot a y) with k|k <;>
    simp [h,k,show (1:F)+1=0 by decide]

theorem inversion (A : Finset (L n)) (B : Finset (R n r)) (f : L n → Vec r) (g : R n r → Vec r) :
    (∑ a, wave A B f g a) = (Fintype.card (Vec r) : ℚ) * count A B f g := by
  unfold wave count mass
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have one (a : Vec r) : chi a (Sliding.block u v) * chi a (f u) * chi a (g v) =
      chi a (Sliding.block u v) * chi a (f u + g v) := by rw [mul_assoc,product]
  rw [Finset.sum_congr rfl (fun a _ => one a),WalshCube.orth]
  by_cases h : Sliding.block u v = f u + g v <;> simp [h]

theorem constant (A : Finset (L n)) (B : Finset (R n r)) (f : L n → Vec r) (g : R n r → Vec r) :
    wave A B f g 0 = area A B := by
  simp [wave,zero_char,area]

theorem signed (A : Finset (L n)) (B : Finset (R n r)) (f : L n → Vec r) (g : R n r → Vec r)
    (a : Vec r) (ha : a≠0) :
    (wave A B f g a)^2 ≤ area A B * Fintype.card (R n r) :=
  CrossBound.square (U:=L n) (V:=R n r) (fun u v => chi a (Sliding.block u v))
    (by
      intro x y
      have t := Sliding.orth (n:=n) a ha x y
      by_cases h : x=y <;> simpa only [h,ite_true,ite_false] using t) A B
    (fun u => chi a (f u)) (fun v => chi a (g v))
    (fun u => chi_mul_self _ _) (fun v => chi_mul_self _ _)

/-- A rational discrepancy budget avoids taking roots in the kernel proof. -/
theorem bound (A : Finset (L n)) (B : Finset (R n r)) (f : L n → Vec r) (g : R n r → Vec r)
    (t : ℚ) (pos : 0 ≤ t) (large : area A B * Fintype.card (R n r) ≤ t^2) :
    |(Fintype.card (Vec r) : ℚ)*count A B f g - area A B| ≤
      ((Fintype.card (Vec r) : ℚ)-1)*t := by
  rw [← inversion,← constant A B f g,← Finset.sum_erase_eq_sub (Finset.mem_univ (0:Vec r))]
  let S := Finset.univ.erase (0:Vec r)
  calc
    _ ≤ ∑ a ∈ S, |wave A B f g a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ S, t := by
      refine Finset.sum_le_sum fun a ha => ?_
      have h := (signed A B f g a (Finset.mem_erase.mp ha).1).trans large
      nlinarith [sq_abs (wave A B f g a),abs_nonneg (wave A B f g a)]
    _ = _ := by
      have size : S.card + 1 = Fintype.card (Vec r) := by
        simpa [S] using Finset.card_erase_add_one (s:=Finset.univ) (a:=(0:Vec r)) (Finset.mem_univ _)
      have s : (S.card:ℚ)+1 = Fintype.card (Vec r) := by exact_mod_cast size
      rw [Finset.sum_const,nsmul_eq_mul,← s];ring
end
end RectangleCount
