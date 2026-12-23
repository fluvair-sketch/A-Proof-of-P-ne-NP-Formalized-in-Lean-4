import OwnCubeRefundFork

/-! Sum the ranks of all first-disagreement receipts. Every
split contributes two dimensions and increases the number
of groups by one. The total is exactly 2(M-1). Their sum
as a single matrix has rank M. -/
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

theorem at_start : (groups s P f b 0).card=1 := by
  unfold groups
  refine Finset.card_eq_one.mpr ⟨∅,?_⟩
  ext x
  constructor
  · intro m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    simp [key]
  intro m
  rw [Finset.mem_singleton] at m
  exact Finset.mem_image.mpr ⟨root E,Finset.mem_univ _,by simp [m,key]⟩

theorem at_end (sel : Selected s P F T z f b) :
    (groups s P f b (4*E)).card=2^E := by
  have inj : Function.Injective (key s P f b (4*E)) := by
    intro i j eq
    apply sel.reads
    funext a
    have same := (agree s P f b _ _ _).mp eq _ a.isLt
    simp only [sample,dite_eq_left a.isLt,bit,Fin.eta] at same
    exact same
  rw [groups,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

theorem histogram (k : ℕ) :
    2+(∑ j∈Finset.range k, (lost s P f b j).rank)=2*(groups s P f b k).card := by
  induction k with
  | zero => simp [at_start]
  | succ k ih =>
    rw [Finset.sum_range_succ,←Nat.add_assoc,ih,exact_rank,grow]
    ring

theorem total_cost (sel : Selected s P F T z f b) :
    (∑ j : Fin (4*E), (lost s P f b j.val).rank)=2*(2^E-1) := by
  have h := histogram s P f b (4*E)
  rw [at_end s P f b sel] at h
  rw [Fin.sum_univ_eq_sum_range (fun i => (lost s P f b i).rank)]
  omega

theorem folded (sel : Selected s P F T z f b) (large : 2≤E) :
    (spent s P f b (4*E)).rank=2^E := by
  rw [(total s P f b sel).2]
  exact all_ranks large 0

theorem refund (sel : Selected s P F T z f b) (large : 2≤E) :
    (spent s P f b (4*E)).rank+(2^E-2)=∑ j : Fin (4*E), (lost s P f b j.val).rank := by
  rw [folded s P f b sel large,total_cost s P f b sel]
  have m : 2^2≤2^E := Nat.pow_le_pow_right (by decide) large
  omega

theorem bill_bound {X : Square E} (w : Bill (E:=E) X) (int : w.G=0) (clean : w.L=0) :
    X.rank≤w.price 1 := by
  have eq := w.identity
  rw [int,clean,add_zero,add_zero] at eq
  refine (congrArg Matrix.rank eq).trans_le
    ((PNP.Determinant.rank_sum_le (fun i => (w.parts i).matrix) Finset.univ).trans ?_)
  exact Finset.sum_le_sum fun i _ =>
    (w.parts i).rank_cap.trans (Nat.le_mul_of_pos_left _
      (show 0<1+(w.parts i).height by omega))

theorem bit_rank (a : Fin (4*E)) : (test s P f b a).rank≤2 := by
  obtain ⟨w,g,l,cost⟩ := individual s P f b a
  exact (bill_bound w g l).trans (by simpa using cost 1)

theorem no_linear (large : 6≤E)
    (a d : Square E) (left right : Fin (4*E) → Square E) :
    a*allOn E*d + (∑ i, left i*test s P f b i*right i)≠1 := by
  have first : (a*allOn E*d).rank≤1 := by
    have full : (allOn E).rank=1 := rank_one (b:=1) (fun _ _ => by simp [allOn]) (by decide)
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans_eq full)
  have each (i) : (left i*test s P f b i*right i).rank≤2 :=
    (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans (bit_rank s P f b i))
  have sum := (PNP.Determinant.rank_sum_le (fun i => left i*test s P f b i*right i) Finset.univ).trans
    (Finset.sum_le_sum (fun i _ => each i))
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at sum
  intro eq
  have bound := (PNP.Determinant.rank_add_le (a*allOn E*d)
    (∑ i, left i*test s P f b i*right i)).trans (Nat.add_le_add first sum)
  rw [eq,Matrix.rank_one,Fintype.card_fin] at bound
  have more := Block.cheap large
  omega
end WeaveBack

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.histogram
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.total_cost
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.no_linear
