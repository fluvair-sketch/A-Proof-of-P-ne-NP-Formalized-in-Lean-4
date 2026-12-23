import OwnCubeRefundReprice

/-! Exact doubling can remove one common denominator bit.
At integer height a duplicate is even. In the latter case the
other integer terms already have to pay the whole target. The
test retains the same aggregate small error at the original q. -/
namespace CoastlineQ.Own.Cube.OriginCut.Refund
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open PNP.Determinant (Dyadic Divisible)
open Pairs (Input)
open IndexSAT

variable {s : Supply} {E n b d q : ℕ} {X Y : Square E}

theorem gains_bit (h : Dyadic (b+1) X) : Dyadic b (X+X) := by
  intro i j
  obtain ⟨z,eq⟩ := h i j
  refine ⟨z,?_⟩
  rw [Matrix.add_apply,←eq,pow_succ]
  ring

theorem twice_even (h : Dyadic 0 X) : Divisible 1 (X+X) := by
  intro i j
  obtain ⟨z,eq⟩ := h i j
  rw [pow_zero,one_mul] at eq
  exact ⟨z,by rw [Matrix.add_apply,eq,pow_one];ring⟩

theorem reduce_power (h : Divisible q X) (cap : b≤q) : Divisible b X := by
  intro i j
  obtain ⟨a,exact⟩ := h i j
  refine ⟨(2 : ℤ)^(q-b)*a,?_⟩
  rw [exact,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,←mul_assoc,←pow_add,Nat.add_sub_of_le cap]

theorem divisible_sum (a : Divisible b X) (c : Divisible b Y) : Divisible b (X+Y) := by
  intro i j
  obtain ⟨r,hr⟩ := a i j
  obtain ⟨u,hu⟩ := c i j
  exact ⟨r+u,by rw [Matrix.add_apply,hr,hu,Int.cast_add,mul_add]⟩

variable (w : PNP.ArithmeticTransfer.Joint s n) (parts : Fin d → Piece (3*n))

theorem original_diagonal :
    (1 : Square (3*n)) = material w.first+material w.second+
      (w.first.G+w.second.G)+(w.first.L+w.second.L) := by
  have base : (1 : Square (3*n)) =
      (PNP.KernelTensor.matrix s.middle n+w.run.F-w.run.Zhat)+(w.run.Zhat-w.run.F) := by
    rw [PNP.KernelTensor.matrix_eq s.legal];abel
  refine base.trans ((congrArg₂ (·+·) w.first.identity w.second.identity).trans ?_)
  change (material w.first+w.first.G+w.first.L)+(material w.second+w.second.G+w.second.L)=_
  abel

theorem remainder (pos : 0<n) (precision : 4*(3*n)≤q) (ok : w.precise q)
    (level : b≤q) {copied : Square (3*n)} (repeatable : Divisible b copied)
    (account : material w.first+material w.second=(∑ i, (parts i).matrix)+copied) :
    b*2^(3*n)≤rankCost parts b := by
  let G := copied+(w.first.G+w.second.G)
  have required : Divisible b G := divisible_sum repeatable (reduce_power ok.1 level)
  have diag : (1 : Square (3*n)) =
      (∑ i, (parts i).matrix)+G+(w.first.L+w.second.L) := by
    rw [original_diagonal w,account,add_assoc (∑ i, (parts i).matrix) copied]
  obtain ⟨a,c⟩ := PNP.Analytic.det_window _ ok.2
    (PNP.Replay.window (show 1≤3*n by omega) precision)
  have result := PNP.WeightedDet.bound b (fun i => (parts i).height)
    (fun i => (parts i).matrix) G (w.first.L+w.second.L)
    (fun i => (parts i).clears) required diag a c
  rw [Fintype.card_fin] at result
  exact result

theorem double_integer (pos : 0<n) (precision : 4*(3*n)≤q) (ok : w.precise q)
    (flat : ∀ i, (parts i).height=0) {bonus : Square (3*n)} (integer : Dyadic 0 bonus)
    (account : material w.first+material w.second=(∑ i, (parts i).matrix)+(bonus+bonus)) :
    2^(3*n)≤∑ i, (parts i).matrix.rank ∧ q*2^(3*n)≤sumCost parts q := by
  have le := remainder w parts pos precision ok (by omega : 1≤q) (twice_even integer) account
  simp only [rankCost,flat,Nat.add_zero,one_mul] at le
  refine ⟨le,?_⟩
  apply le_trans (Nat.mul_le_mul_left q le) _
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by rw [flat,Nat.add_zero];exact Nat.mul_le_mul_left _ (Piece.rank_cap _)

theorem after_double (pos : 0<n) (precision : 4*(3*n)≤q) (ok : w.precise q)
    (src : Fin d → Square (3*n)) (height : Fin d → ℕ)
    (valid : ∀ i, Dyadic (height i+1) (src i))
    (account : material w.first+material w.second=∑ i, (src i+src i)) :
    q*2^(3*n)≤∑ i, (q+height i)*(src i+src i).rank := by
  have diag := original_diagonal w
  rw [account] at diag
  obtain ⟨a,c⟩ := PNP.Analytic.det_window _ ok.2
    (PNP.Replay.window (show 1≤3*n by omega) precision)
  have bound := PNP.WeightedDet.bound q height (fun i => src i+src i)
    (w.first.G+w.second.G) (w.first.L+w.second.L) (fun i => gains_bit (valid i))
    ok.1 diag a c
  rw [Fintype.card_fin] at bound
  exact bound

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.gains_bit
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.remainder
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.double_integer
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.after_double
