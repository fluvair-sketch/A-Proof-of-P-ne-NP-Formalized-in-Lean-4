import OwnCubeRefundMeasure

/-! Issue a genuine Replay.Bill for the negative of the whole
first-disagreement table, both before and after combining its
receipts. Both signed factorizations use zero height and zero
errors. The latter is optimal among error-free factorizations. -/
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
variable {p : Bits} {n E : ℕ} {z : Bits} {T : Finset Bits} {F : Bits → Bits}
    (s : Supply) (P : Pairs p n) (f : Slot E → Input n) (b : Fin (4*E) → Fin n)

def negative (r : Piece E) : Piece E :=
  { width := r.width
    height := r.height
    left := -r.left
    right := r.right
    clears := by
      rw [Matrix.neg_mul]
      intro i j
      obtain ⟨z,eq⟩ := r.clears i j
      exact ⟨-z,by rw [Matrix.neg_apply,mul_neg,Int.cast_neg,eq]⟩ }

theorem separate_price (sel : Selected s P F T z f b) :
    ∃ w : Bill (E:=E) (-off E), w.G=0 ∧ w.L=0 ∧
      (∀ q, w.price q=q*(2*(2^E-1))) ∧
      w.count=4*E := by
  choose g good using exact_piece s P f b
  have totalNeg : -off E=∑ i : Fin (4*E), (negative (g i.val)).matrix := by
    have tag (i : Fin (4*E)) : (negative (g i.val)).matrix= -lost s P f b i.val := by
      rw [←(good i.val).1,Piece.matrix,negative]
      exact Matrix.neg_mul _ _
    simp only [tag,Finset.sum_neg_distrib]
    rw [Fin.sum_univ_eq_sum_range (lost s P f b)]
    exact congrArg Neg.neg (total s P f b sel).2.symm
  let charge : Bill (E:=E) (-off E) := ⟨4*E,fun i => negative (g i.val),0,0,
    by rw [add_zero,add_zero];exact totalNeg⟩
  refine ⟨charge,rfl,rfl,fun q => ?_,rfl⟩
  rw [←total_cost s P f b sel,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (q+(g i.val).height)*(g i.val).width=_
  rw [(good i.val).2.2,(good i.val).2.1,count,exact_rank,Nat.add_zero]

theorem complete_price {X : Square E} (integer : Dyadic 0 X) :
    ∃ w : Bill (E:=E) X, w.G=0 ∧ w.L=0 ∧ ∀ q, w.price q=q*2^E := by
  let d : Bill (E:=E) X := ⟨1,fun _ => full_width X integer,0,0,by
    rw [Fin.sum_univ_one,Piece.matrix,full_width];simp⟩
  exact ⟨d,rfl,rfl,fun q => by simp [d,Bill.price,full_width]⟩

theorem all_price (E : ℕ) :
    ∃ w : Bill (E:=E) (allOn E), w.G=0 ∧ w.L=0 ∧ ∀ q, w.price q=q := by
  let r : Piece E :=
    { width := 1
      height := 0
      left := Matrix.of fun _ _ => 1
      right := Matrix.of fun _ _ => 1
      clears := fun _ _ => ⟨1,by simp [Matrix.mul_apply]⟩ }
  have h : r.matrix=allOn E := by ext i j;simp [r,Piece.matrix,Matrix.mul_apply,allOn]
  let w : Bill (E:=E) (allOn E) := ⟨1,fun _ => r,0,0,
    by rw [Fin.sum_univ_one,h,add_zero,add_zero]⟩
  exact ⟨w,rfl,rfl,fun q => by simp [w,Bill.price,r]⟩

theorem net_integer (E : ℕ) : Dyadic 0 (-off E) := by
  intro i j
  exact ⟨(if i=j then 1 else 0)-1,by by_cases eq : i=j <;>
    simp [off,allOn,eq]⟩

theorem price_floor {X : Square E} (w : Bill (E:=E) X)
    (exact : w.G=0) (clean : w.L=0) (q : ℕ) :
    q*X.rank≤w.price q := by
  have eq := w.identity
  rw [exact,clean,add_zero,add_zero] at eq
  have high := (congrArg Matrix.rank eq).trans_le
    (PNP.Determinant.rank_sum_le (fun i => (w.parts i).matrix) Finset.univ)
  apply le_trans (Nat.mul_le_mul_left q high)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul (Nat.le_add_right _ _) (w.parts i).rank_cap

theorem neg_rank (large : 2≤E) : (-off E).rank=2^E := by
  have eq : (-off E)*(-off E)=pulse (off E) 1 := by rw [neg_mul_neg,pulse,pulse]
  have bound := Matrix.rank_mul_le_left (-off E) (-off E)
  rw [eq,all_ranks large] at bound
  exact le_antisymm (Matrix.rank_le_width _) bound
end WeaveBack

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.separate_price
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.price_floor
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.neg_rank
