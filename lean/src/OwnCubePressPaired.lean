import OwnCubePressPay

/-! No optimality or canonical billing hypothesis here. Take any
precise family of Joint certificates, including different runs.
The jump of the two material parts at a common cell is a multiple
of the precision lattice plus a small remainder. The choice of
the tested column may depend on the actual event. -/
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
open Refund (material)
open PNP.Determinant (Divisible)

variable {s : Supply} {u j l k : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {B : Board (3*u)} (r : Record q A l B)
    (w : ℕ → PNP.ArithmeticTransfer.Joint s u)

def paired (col : Slot (3*u) → Slot (3*u)) :=
  jump r col (fun t => material (w t).first+material (w t).second)

theorem paired_same (col : Slot (3*u) → Slot (3*u)) :
    paired r w col=draw r w col col := by
  ext i a
  simp only [paired,draw,jump,Matrix.add_apply,Matrix.of_apply]
  abel

theorem paired_residue (ok : ∀ t, (w t).precise k) (col : Slot (3*u) → Slot (3*u)) :
    ∃ G L : Square (3*u), paired r w col=G+L ∧ Divisible k G ∧
      ∀ i j, |L i j|≤2*(1/(2:ℝ)^k) := by
  let high := fun t => (w t).first.G+(w t).second.G
  let low := fun t => (w t).first.L+(w t).second.L
  refine ⟨-jump r col high,-jump r col low,?_,?_,?_⟩
  · have eq (t) : material (w t).first+material (w t).second=1-high t-low t := by
      have id : (1:Square (3*u))=material (w t).first+material (w t).second+high t+low t :=
        Refund.original_diagonal _
      rw [id];abel
    rw [paired,funext eq]
    ext i a
    simp only [jump,Matrix.of_apply,Matrix.sub_apply,Matrix.neg_apply,Matrix.add_apply]
    abel
  · intro i a
    obtain ⟨x,hx⟩ := (ok (r.clock a+1)).1 i (col a)
    obtain ⟨y,hy⟩ := (ok (r.clock a+2)).1 i (col a)
    refine ⟨y-x,?_⟩
    rw [Matrix.neg_apply,jump,Matrix.of_apply]
    unfold high
    rw [hx,hy,Int.cast_sub];ring
  intro i a
  rw [Matrix.neg_apply,abs_neg,jump,Matrix.of_apply,two_mul]
  exact (abs_sub _ _).trans (add_le_add ((ok _).2 i _) ((ok _).2 i _))

variable {E d : ℕ}
theorem sum_residue (Y : Fin d → Square E)
    (each : ∀ a, ∃ G L : Square E, Y a=G+L ∧ Divisible k G ∧
      ∀ i j, |L i j|≤2*(1/(2:ℝ)^k)) :
    ∃ G L : Square E, (∑ a, Y a)=G+L ∧ Divisible k G ∧
      ∀ i j, |L i j|≤(d:ℝ)*(2*(1/(2:ℝ)^k)) := by
  choose G L h using each
  refine ⟨∑ a, G a,∑ a, L a,?_,?_,?_⟩
  · rw [←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => (h a).1)
  · intro i j
    choose z hz using fun a => (h a).2.1 i j
    refine ⟨∑ a, z a,?_⟩
    rw [Matrix.sum_apply,Int.cast_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => hz _)
  intro i j
  rw [Matrix.sum_apply]
  calc
    _ ≤ ∑ a, |L a i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin d, 2*(1/(2:ℝ)^k) := Finset.sum_le_sum (fun a _ => (h a).2.2 _ _)
    _ = _ := by simp

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.paired_residue
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.sum_residue
