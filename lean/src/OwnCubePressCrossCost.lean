import OwnCubePressWidth

/-! The material from both jumps is drawn from one common left
space whenever the intermediate contributions are complementary.
This implication also charges dyadic heights and allows the two
signed tolerances of the original arithmetic transfer. -/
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

namespace Charges
open Bundle (Record Process)
open Port (Board)
open Refund (material)
open PNP.Determinant (Dyadic)
variable {E j l d h k u : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {B : Board E} (r : Record q A l B)
    {X : ℕ → Square E}

theorem same_space (a b : Slot E → Slot E) (shared : Left X d) :
    (jump r a X-jump r b X).rank≤d := by
  obtain ⟨U,V,law⟩ := shared
  let D (col : Slot E → Slot E) : _root_.Matrix (Fin d) (Slot E) ℝ :=
    Matrix.of fun i j => V (r.clock j+1) i (col j)-V (r.clock j+2) i (col j)
  have eq (col) : U*D col=jump r col X := by
    ext i j
    simp only [jump,Matrix.of_apply,←law,Matrix.mul_apply,D,mul_sub,Finset.sum_sub_distrib]
  rw [←eq,←eq,←Matrix.mul_sub]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

theorem charged (pos : 1≤E) (bits : 4*E≤k) (a b : Slot E → Slot E)
    (shared : Left X d) (int : Dyadic h (jump r a X-jump r b X))
    (close : Near k (jump r a X-jump r b X)) : k*2^E≤(k+h)*d := by
  obtain ⟨G,L,eq,big,small⟩ := close
  have lower := PNP.Analytic.rank_height_of_decomposition _ G L int big eq small
    (PNP.Replay.window pos bits)
  rw [Fintype.card_fin] at lower
  exact lower.trans (Nat.mul_le_mul_left _ (same_space r a b shared))

theorem two_bank (pos : 1≤E) (bits : 4*E≤k) (a b : Slot E → Slot E)
    (shared : Left X 2) (int : Dyadic h (jump r a X-jump r b X))
    (close : Near k (jump r a X-jump r b X)) :
    k*(2^E-2)≤2*h := by
  have low := charged r pos bits a b shared int close
  rw [Nat.mul_sub]
  omega

theorem paid_left {B : Board (3*u)} (a : Record q A l B) {s : Supply}
    (w : ℕ → PNP.ArithmeticTransfer.Joint s u) (left right : Slot (3*u) → Slot (3*u))
    (balance : ∀ t, material (w t).second=1-material (w t).first)
    (shared : Left (fun t => material (w t).first) d)
    (full : draw a w left right=1) : 2^(3*u)≤d := by
  have le := same_space a left right shared
  have zero : jump a right (fun _ => (1:Square (3*u)))=0 := by ext i j;simp [jump]
  rw [draw,funext balance,jump_sub,zero,zero_sub,←sub_eq_add_neg] at full
  rw [full,Matrix.rank_one,Fintype.card_fin] at le
  exact le
end Charges

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.same_space
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.charged
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.two_bank
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.paid_left
