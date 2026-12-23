import OwnCubePressPaired

/-! Grant the complete net paired jumps from many prior histories
for free. Allow all original signed errors and arbitrary new
pieces. The new pieces alone must pay the full weighted bound.
There is no bound on the original old charge or on the runs. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

open Bundle (Record Process)
open Port (Board)
open Refund (material sumCost rankCost)
open PNP.Determinant (Divisible)
variable {s : Supply} {u j l k E d D : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {B : Board (3*u)} (r : Record q A l B)

theorem room (bits : 4*E≤k) (size : 4*(2*d+1)≤2^(2*E)) :
    (Fintype.card (Slot E) : ℝ)^2*((d:ℝ)*(2*(1/(2:ℝ)^k))+1/(2:ℝ)^k)≤1/4 := by
  have n : 2^(2*E)*(2*d+1)*4≤2^k := by
    calc
      _ = 2^(2*E)*(4*(2*d+1)) := by ring
      _ ≤ 2^(2*E)*2^(2*E) := Nat.mul_le_mul_left _ size
      _ = (2:ℕ)^(4*E) := by rw [←pow_add,show 2*E+2*E=4*E by omega]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) bits
  have real : (2:ℝ)^(2*E)*(2*(d:ℝ)+1)*4≤(2:ℝ)^k := by exact_mod_cast n
  rw [Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat,←pow_mul,Nat.mul_comm E 2]
  calc
    _ = ((2:ℝ)^(2*E)*(2*(d:ℝ)+1))/2^k := by ring
    _ ≤ _ := by rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul];exact real

theorem many (big : 2≤u) (size : d≤2^(3*u)) :
    4*(2*d+1)≤2^(2*(3*u)) := by
  have a : 12≤2^(3*u) := (by decide : 12≤2^4).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [two_mul (3*u),pow_add]
  exact (show 4*(2*d+1)≤12*2^(3*u) by omega).trans (Nat.mul_le_mul_right _ a)

theorem grants (W : Fin d → ℕ → PNP.ArithmeticTransfer.Joint s u)
    (col : Fin d → Slot (3*u) → Slot (3*u)) (parts : Fin D → Piece (3*u))
    (G L : Square (3*u)) (ok : ∀ a t, (W a t).precise k)
    (bits : 4*(3*u)≤k) (size : 4*(2*d+1)≤2^(2*(3*u)))
    (large : Divisible k G) (small : ∀ i j, |L i j|≤1/(2:ℝ)^k)
    (eq : (1:Square (3*u))=(∑ a, paired r (W a) (col a))+(∑ i, (parts i).matrix)+G+L) :
    k*2^(3*u)≤rankCost parts k ∧ rankCost parts k≤sumCost parts k := by
  obtain ⟨hi,lo,res,div,err⟩ := sum_residue
    (fun a => paired r (W a) (col a)) (fun a => paired_residue r (W a) (ok a) (col a))
  have signed : (1:Square (3*u))=(∑ i, (parts i).matrix)+(hi+G)+(lo+L) := by
    rw [res] at eq
    exact eq.trans (by abel)
  have tiny (i j) : |(lo+L) i j|≤(d:ℝ)*(2*(1/(2:ℝ)^k))+1/(2:ℝ)^k := by
    rw [Matrix.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (err i j) (small i j))
  obtain ⟨pos,lim⟩ := PNP.Analytic.det_window _ tiny (room bits size)
  have paid := PNP.WeightedDet.bound k (fun i => (parts i).height)
    (fun i => (parts i).matrix) (hi+G) (lo+L) (fun i => (parts i).clears)
    (Refund.divisible_sum div large) signed pos lim
  rw [Fintype.card_fin] at paid
  exact ⟨paid,Refund.rank_le _ _⟩

theorem grant_whole (big : 2≤u)
    (W : Slot (3*u) → ℕ → PNP.ArithmeticTransfer.Joint s u)
    (col : Slot (3*u) → Slot (3*u) → Slot (3*u)) (parts : Fin D → Piece (3*u))
    (G L : Square (3*u)) (ok : ∀ a t, (W a t).precise k)
    (bits : 4*(3*u)≤k) (large : Divisible k G) (small : ∀ i j, |L i j|≤1/(2:ℝ)^k)
    (eq : (1:Square (3*u))=(∑ a, paired r (W a) (col a))+(∑ i, (parts i).matrix)+G+L) :
    k*2^(3*u)≤sumCost parts k := by
  obtain ⟨a,b⟩ := grants r W col parts G L ok bits (many big le_rfl) large small eq
  exact a.trans b

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.room
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.many
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.grants
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.grant_whole
