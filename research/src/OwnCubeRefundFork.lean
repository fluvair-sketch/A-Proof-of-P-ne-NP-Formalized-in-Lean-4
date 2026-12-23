import OwnCubeRefundBranches

/-! An old class with both children creates exactly two paid
directions in the first-disagreement table. Pick one row in
each child and one column in its opposite child to obtain an
identity submatrix. The same children give the upper factor. -/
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

namespace WeaveBack
variable {p : Bits} {n E : ℕ} (s : Supply) (P : Pairs p n)
    (f : Slot E → Input n) (b : Fin (4*E) → Fin n) (k : ℕ)

def children := forks s P f b k ×ˢ (Finset.univ : Finset Bool)

local notation "A" => key s P f b k
local notation "B" => sample s P f b k
local notation "C" => children s P f b k

theorem count : (C).card=(forks s P f b k).card*2 := by
  rw [children,Finset.card_product,Finset.card_univ,Fintype.card_bool]

theorem witnessed (c : Key × Bool) (inC : c∈C) :
    ∃ i, A i=c.1 ∧ B i=c.2 := by
  obtain ⟨left,right⟩ := Finset.mem_inter.mp (Finset.mem_product.mp inC).1
  have present : c.1∈trunk s P f b k c.2 := by cases c.2;exact left;exact right
  obtain ⟨a,h,eq⟩ := Finset.mem_image.mp present
  obtain ⟨hit,bit⟩ := Finset.mem_filter.mp h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hit
  exact ⟨i,eq,bit⟩

theorem membership (i : Slot E) : A i∈trunk s P f b k (B i) := by
  have inside : tag s P f b k i∈tags s P f b k :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨inside,rfl⟩,rfl⟩

theorem forked (i j : Slot E) (same : A i=A j) (diff : B i≠B j) :
    tag s P f b k i∈C := by
  have a := membership s P f b k i
  have d := membership s P f b k j
  rw [←same] at d
  refine Finset.mem_product.mpr ⟨Finset.mem_inter.mpr ?_,Finset.mem_univ _⟩
  change A i∈trunk s P f b k false ∧ A i∈trunk s P f b k true
  cases h : B i <;> cases e : B j <;> rw [h] at a <;> rw [e] at d <;>
    simp only [h,e] at diff <;> first | contradiction | exact ⟨a,d⟩ | exact ⟨d,a⟩

theorem minor :
    ∃ row col : ↥C → Slot E, (lost s P f b k).submatrix row col=1 := by
  choose x hit using fun c : ↥C => witnessed s P f b k c.val c.property
  let opposite (c : ↥C) : ↥C :=
    ⟨(c.val.1,!(c.val.2)),Finset.mem_product.mpr
      ⟨(Finset.mem_product.mp c.property).1,Finset.mem_univ _⟩⟩
  refine ⟨x,fun j => x (opposite j),?_⟩
  ext i j
  rw [Matrix.submatrix_apply,loss_at,(hit i).1,(hit i).2,
    (hit (opposite j)).1,(hit (opposite j)).2,Matrix.one_apply]
  have eq : (A (x i)=A (x (opposite j)) ∧ B (x i)≠B (x (opposite j))) ↔ i=j := by
    rw [(hit i).1,(hit i).2,(hit (opposite j)).1,(hit (opposite j)).2]
    change (i.val.1=j.val.1 ∧ i.val.2≠ !(j.val.2)) ↔ i=j
    rw [show (i.val.2≠ !(j.val.2)) ↔ i.val.2=j.val.2 from
      (by decide : ∀ u v : Bool, u≠(!v) ↔ u=v) _ _]
    exact ⟨fun h => Subtype.ext (Prod.ext h.1 h.2),fun h => h ▸ ⟨rfl,rfl⟩⟩
  rw [(hit i).1,(hit i).2,(hit (opposite j)).1,(hit (opposite j)).2] at eq
  simp only [eq]

theorem rank_lower : (C).card≤(lost s P f b k).rank := by
  obtain ⟨r,l,eq⟩ := minor s P f b k
  have lower := Matrix.rank_submatrix_le (lost s P f b k) r l
  rw [eq,Matrix.rank_one,Fintype.card_coe] at lower
  exact lower

theorem exact_piece :
    ∃ r : Piece E, r.matrix=lost s P f b k ∧ r.width=(C).card ∧ r.height=0 := by
  let read (z : Key × Bool) (j : Slot E) : ℝ := if z.1=A j ∧ z.2≠B j then 1 else 0
  have actual (i) (_ : tag s P f b k i∈C) (j) :
      lost s P f b k i j=read (tag s P f b k i) j := loss_at s P f b k i j
  have off (i) (none : tag s P f b k i∉C) (j) : lost s P f b k i j=0 := by
    rw [loss_at];exact ite_eq_right (fun h => none (forked s P f b k i j h.1 h.2))
  have factor := Port.row_factor C _ read actual off
  have exact : Dyadic 0 (lost s P f b k) := by
    intro i j
    refine ⟨if A i=A j ∧ B i≠B j then 1 else 0,?_⟩
    rw [loss_at]
    split <;> simp
  exact ⟨⟨(C).card,0,Port.rowSelector C (tag s P f b k),Port.rowValues C read,by rw [factor];exact exact⟩,
    factor,rfl,rfl⟩

theorem exact_rank : (lost s P f b k).rank=(forks s P f b k).card*2 := by
  obtain ⟨r,eq,width,_⟩ := exact_piece s P f b k
  rw [←count]
  have upper := r.rank_cap
  rw [eq,width] at upper
  exact le_antisymm upper (rank_lower s P f b k)
end WeaveBack

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.minor
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.exact_piece
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.exact_rank
