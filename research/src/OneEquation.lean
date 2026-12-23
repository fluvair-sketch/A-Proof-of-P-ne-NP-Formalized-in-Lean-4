import K15Board

/-! # One cleared Cauchy evaluation

There is no auxiliary witness in the reduction to an integer equation.
The premise on the cleared columns is a certificate about public numbers.
The congruence argument works at every finite size and with no oracle.
-/
namespace OneEquation
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

/-- The cleared reciprocal for row i is a unit at p_i, while every
other cleared reciprocal vanishes there. -/
structure Frame (p c : I → ℕ) : Prop where
  large : ∀ i, 5 ≤ p i
  unit : ∀ i, Nat.Coprime (c i) (p i)
  hide : ∀ i j, i ≠ j → p i ∣ c j

variable {p c : I → ℕ}

theorem proj (f : Frame p c) (v : I → ℕ) (i : I) :
    (∑ j, c j * v j) % p i = (c i * v i) % p i := by
  classical
  have div : p i ∣ ∑ j ∈ univ.erase i, c j * v j := by
    apply Finset.dvd_sum
    intro j mem;exact dvd_mul_of_dvd_left (f.hide i j (Ne.symm (Finset.mem_erase.mp mem).1)) _
  rw [← Finset.add_sum_erase univ _ (Finset.mem_univ i), Nat.add_mod,
    Nat.mod_eq_zero_of_dvd div, Nat.add_zero, Nat.mod_mod]

theorem recover (f : Frame p c) {v w : I → ℕ} (hv : ∀ i, v i ≤ 3) (hw : ∀ i, w i ≤ 3) :
    (∑ j, c j * v j) = (∑ j, c j * w j) ↔ v=w := by
  constructor
  · intro equal;funext i
    have a : c i * v i ≡ c i * w i [MOD p i] := by
      show (c i * v i) % p i = (c i * w i) % p i
      rw [← proj f,← proj f,equal]
    have lt := f.large i
    have left := hv i;have right := hw i
    have e := Nat.ModEq.cancel_left_of_coprime (f.unit i).symm a
    exact (Nat.mod_eq_of_lt (show v i < p i by omega)).symm.trans
      (Eq.trans e (Nat.mod_eq_of_lt (show w i < p i by omega)))
  · rintro rfl;rfl

def weight (c : I → ℕ) (A : I → J → ℕ) (j : J) := ∑ i, c i * A i j

theorem same_witness (f : Frame p c) (A : I → J → ℕ) (x : J → ℕ)
    (small : ∀ i, ∑ j, A i j * x j ≤ 3) :
    (∑ j, weight c A j * x j) = (∑ i, c i) ↔ ∀ i, ∑ j, A i j * x j = 1 := by
  have collect : (∑ j, weight c A j * x j) = (∑ i, c i * ∑ j, A i j * x j) := by
    simp only [weight,Finset.sum_mul,Finset.mul_sum,mul_assoc]
    rw [Finset.sum_comm]
  rw [collect]
  have e := recover f (v:=fun i => ∑ j, A i j * x j) (w:=fun _ => 1) small (fun _ => by decide)
  simp only [mul_one,funext_iff] at e
  exact e
end OneEquation
