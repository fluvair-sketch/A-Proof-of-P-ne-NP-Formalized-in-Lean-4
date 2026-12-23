import QCost

/-! Integer code length versus actual comparable transcripts. A
prefix-free family is the degree-one case. -/
namespace KnotRoundTrip.Next.Inside.Coding
open Finset
open scoped Classical
noncomputable section
variable {A : Type} [Fintype A] {s : ℕ}

def share (f : A → List (Fin s)) (x : A) :=
  credit f x*s^(spent f-(f x).length)

theorem fits (f : A → List (Fin s)) (x : A) : (f x).length≤spent f :=
  single_le_sum (f:=fun i => (f i).length) (fun _ _ => Nat.zero_le _) (mem_univ x)

theorem conserved (f : A → List (Fin s)) :
    ((∏ x, degree f x)*(∏ x, share f x))*s^(spent f) =
      (bank A*s^(spent f))^Fintype.card A := by
  have eq (x) : (degree f x*share f x)*s^(f x).length=bank A*s^(spent f) := by
    rw [share,←mul_assoc,paid,mul_assoc,←pow_add,Nat.sub_add_cancel (fits f x)]
  calc
    _ = ∏ x, (degree f x*share f x)*s^(f x).length := by
      rw [prod_mul_distrib,prod_mul_distrib,prod_pow_eq_pow_sum];rfl
    _ = _ := by simp only [eq,prod_const,card_univ]

theorem comparison_rate (f : A → List (Fin s)) (pos : 0<s)
    {k : ℕ} (size : Fintype.card A=2^k) :
    ((Fintype.card A)^2)^Fintype.card A ≤ (entries f)^Fintype.card A*s^(spent f) := by
  let n := Fintype.card A
  let C := bank A*s^(spent f)
  let a := ∏ x, degree f x
  let b := ∏ x, share f x
  have l : n^n*a ≤ (entries f)^n := by
    simpa only [card_univ,entries] using am univ (degree f) k (by rwa [card_univ])
  have r : n^n*b ≤ C^n := by
    apply le_trans _ (Nat.pow_le_pow_left (weighted_kraft f _ (fits f)) n)
    have eq := am univ (share f) k (by rwa [card_univ])
    rw [card_univ] at eq;exact eq
  have v : 0<C := Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos pos)
  apply Nat.le_of_mul_le_mul_right _ (show 0<C^n from Nat.pow_pos v)
  change (n^2)^n*C^n≤(entries f)^n*s^(spent f)*C^n
  calc
    _ = (n^n*a)*(n^n*b)*s^(spent f) := by
      have z : a*b*s^(spent f)=C^n := conserved f
      rw [←z,pow_right_comm n 2 n]
      ring
    _ ≤ ((entries f)^n*C^n)*s^(spent f) := Nat.mul_le_mul_right _ (Nat.mul_le_mul l r)
    _ = _ := by ring

end
end KnotRoundTrip.Next.Inside.Coding
