import DenseWidth

/-! Exact size of every part of the source and the public question.
In particular even the shared, quadratic list of exclusions is charged. -/
namespace KnotRoundTrip.Next.Dense
open Complexity Complexity.SAT BarrierRoundTrip Finset
open scoped Classical
noncomputable section

def boardSize (k : ℕ) := 3*size k+12

theorem pins (k : ℕ) : Fintype.card (Wire k)=4*k := by
  simp [Wire,Fintype.card_prod];ring

theorem mass (k : ℕ) : (∑ w : Wire k, atWire w)+2*k=12*k^2 := by
  have h (i : Fin k) : (∑ p : Bool × Bool, atWire (i,p))=4*k+16*i.val+6 := by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,atWire,Bool.false_eq_true,ite_false,ite_true];ring
  unfold Wire
  rw [Fintype.sum_prod_type]
  simp only [h,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,←Finset.mul_sum]
  nlinarith [sum_index k]

theorem paid (k : ℕ) : (fence k).encode.length=192*k^3+128*k^2 := by
  have e (l : List (Wire k × Wire k)) : (CNF.encode (l.map ban)).length=
      (l.map fun p => 2*atWire p.1+2*atWire p.2+10).sum := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      rw [List.map_cons,CNF.encode_cons,List.length_append,ih,List.map_cons,List.sum_cons]
      simp only [ban,List.length_append,Clause.length_encode,List.foldr_cons,List.foldr_nil,
        List.length_cons,List.length_nil,Lit.encodeRaw_length,Lit.negVar]
      omega
  rw [fence,e,pairs,Finset.sum_map_toList,Fintype.sum_prod_type]
  simp only [sum_add_distrib,sum_const,card_univ,pins,smul_eq_mul,←Finset.mul_sum]
  nlinarith [congrArg (fun y => 16*k*y) (mass k)]

theorem exact_length (k : ℕ) :
    size k=2*(2^k)*(13*k^2+9*k+2)+10*2^k*k^2+192*k^3+128*k^2 := by
  rw [size,center,CNF.encode_append,List.length_append,paid,gap_size,gapCount,side,bytes];ring

theorem scale {k : ℕ} (p : 0<k) :
    2^k≤gapCount k ∧ gapCount k≤size k ∧ size k≤378*gapCount k ∧
      2^k≤boardSize k ∧ boardSize k≤1146*gapCount k := by
  have m : k≤2^k := Nat.lt_two_pow_self.le
  have a : 2^k≤gapCount k := by
    unfold gapCount
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have x : k^2≤gapCount k := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have y : k^3≤gapCount k := by
    rw [gapCount,pow_succ',pow_two]
    exact Nat.mul_le_mul_right _ m
  have r : 2^k*k≤gapCount k := Nat.mul_le_mul_left (2^k) (by nlinarith : k≤k^2)
  have l : gapCount k≤size k := by
    rw [gapCount,exact_length];nlinarith
  have h : size k≤378*gapCount k := by
    rw [exact_length]
    unfold gapCount at x y a r ⊢
    nlinarith
  have big := Nat.two_pow_pos k
  unfold boardSize
  omega

end
end KnotRoundTrip.Next.Dense
