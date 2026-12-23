import OwnCubePressPivot

/-! Extract the jump at each actual failure, using a single column
of the posted matrix per event. Every open broadcast separately
has rank at most one. The matrix of the jumps is the identity,
for every choice of the tested column. -/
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
variable {E j l : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {B : Board E} (r : Record q A l B)

def jump (col : Slot E → Slot E) (H : ℕ → Square E) : Square E :=
  Matrix.of fun i k => H (r.clock k+1) i (col k)-H (r.clock k+2) i (col k)

theorem jump_neg (col : Slot E → Slot E) (H : ℕ → Square E) :
    jump r col (fun t => -H t)= -jump r col H := by
  ext i k
  simp only [jump,Matrix.of_apply,Matrix.neg_apply]
  abel

theorem jump_sub (col : Slot E → Slot E) (U V : ℕ → Square E) :
    jump r col (fun t => U t-V t)=jump r col U-jump r col V := by
  ext i k
  simp only [jump,Matrix.of_apply,Matrix.sub_apply]
  abel

theorem broadcast_width (S : Finset (Slot E)) :
    (broadcast S).rank≤1 := by
  let U : _root_.Matrix (Slot E) (Fin 1) ℝ := Matrix.of fun i _ => if i∈S then 1 else 0
  let V : _root_.Matrix (Fin 1) (Slot E) ℝ := Matrix.of fun _ _ => 1
  have eq : broadcast S=U*V := by
    ext i k
    rw [Matrix.mul_apply,Fin.sum_univ_one];simp [broadcast,U,V]
  rw [eq]
  exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_width U)

theorem jump_broadcast (col : Slot E → Slot E) :
    jump r col (fun t => broadcast (opened r t))=1 := by
  ext i k
  obtain ⟨step,no⟩ := one_step r k
  simp only [jump,Matrix.of_apply,step,broadcast,Finset.mem_insert,Matrix.one_apply]
  by_cases hit : i=k
  · subst i;simp [no]
  simp [hit]

def retained (col : Slot E → Slot E) := Finset.univ.filter fun i => col i=i

theorem jump_diag (col : Slot E → Slot E) :
    jump r col (fun t => diag (opened r t))=diag (retained col) := by
  ext i k
  obtain ⟨step,no⟩ := one_step r k
  simp only [jump,Matrix.of_apply,step,diag,Finset.mem_insert]
  by_cases hit : i=k
  · subst i;simp [no,retained,eq_comm]
  simp [hit]

theorem jump_mask (col : Slot E → Slot E) :
    jump r col (fun t => mask (opened r t))=1-diag (retained col) := by
  have eq (t : ℕ) : mask (opened r t)=broadcast (opened r t)-(diag (opened r t)-1) := by
    have h := (split_mask (opened r t)).1
    calc
      _ = 1 - (1-mask (opened r t)) := by abel
      _ = _ := by rw [h];abel
  simp_rw [eq]
  rw [jump_sub,jump_broadcast,jump_sub,jump_diag]
  have zero : jump r col (fun _ => (1:Square E))=0 := by
    ext i k;simp [jump]
  rw [zero,sub_zero]

theorem actual_jumps {p z : Bits} {n : ℕ} (s : Supply) (P : Pairs p n)
    (f : Slot E → Input n) (dir : Bool) (sat : z∈SAT.language)
    (inj : Function.Injective f) (col : Slot E → Slot E) :
    let H := fun t => sectionPlane s P z f (opened r t) dir
    jump r col H=1-diag (retained col) ∧
    ((∀ i, col i≠i) → jump r col H=1) ∧
    jump r id H=0 := by
  have eq (c) : jump r c (fun t => sectionPlane s P z f (opened r t) dir)=
      1-diag (retained c) := by
    simp_rw [fun t => observed s P z f (opened r t) dir inj sat]
    exact jump_mask r c
  refine ⟨eq col,fun away => ?_,?_⟩
  · rw [eq]
    ext i k;simp [diag,retained,away]
  rw [eq]
  ext i k;simp [diag,retained,Matrix.one_apply]

theorem common_width {d : ℕ}
    (U : _root_.Matrix (Slot E) (Fin d) ℝ)
    (V : ℕ → _root_.Matrix (Fin d) (Slot E) ℝ)
    (same : ∀ t, U*V t=broadcast (opened r t)) : 2^E≤d := by
  let W : _root_.Matrix (Fin d) (Slot E) ℝ :=
    Matrix.of fun i k => V (r.clock k+1) i k-V (r.clock k+2) i k
  have net : U*W=jump r id (fun t => broadcast (opened r t)) := by
    ext i k
    simp only [jump,Matrix.of_apply,id_eq,←same,Matrix.mul_apply,W,mul_sub,Finset.sum_sub_distrib]
  rw [jump_broadcast] at net
  have le := Matrix.rank_mul_le_left U W
  rw [net,Matrix.rank_one,Fintype.card_fin] at le
  exact le.trans (Matrix.rank_le_width _)

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.broadcast_width
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.jump_broadcast
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.actual_jumps
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.common_width
