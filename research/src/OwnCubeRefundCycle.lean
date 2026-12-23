import OwnCubeOriginHardBills

/-! The funded objects are the correction and the representative
rows for a genuine partial SAT request. The old bill regenerates
the new one. The transition can be returned and iterated; the
old and new funds are accounted on precisely the same indices. -/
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

variable {p : Bits} {n u k l : ℕ} (s : Supply) (P : Pairs p n)
    (z : Bits) (f : Slot (3*u) → Input n)

local notation "L" => Switch.leader s P z f
local notation "B" => Switch.table s P z f

def first (t : ℕ) : Square (3*u) := 1-B t

theorem correct (k : ℕ) (i) :
    i∈Switch.paid s P z f k ↔ L k i=i := by
  rw [Switch.paid_eq,Switch.equal,IndexSAT.fixed]

theorem label (k : ℕ) (i) : L k i∈Switch.paid s P z f k :=
  Finset.mem_image_of_mem _ (Finset.mem_univ i)

theorem settles (le : k≤l) (i) : L l (L k i)=L k i :=
  (correct s P z f l _).mp (Switch.up s P z f le (label s P z f k i))

theorem pull (k : ℕ) (D : Square (3*u)) (i j) : (B k*D) i j=D (L k i) j := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (L k i)]
  · simp [Switch.table]
  · intro a _ ne
    simp [Switch.table,Ne.symm ne]
  simp

theorem absorbs (le : k≤l) : B k*B l=B k := by
  ext i j
  rw [pull]
  simp only [Switch.table,Matrix.of_apply,settles s P z f le]

theorem orthogonal (k : ℕ) :
    first s P z f k * B k=0 ∧ B k * first s P z f k=0 ∧
    first s P z f k * first s P z f k=first s P z f k := by
  have id := absorbs s P z f (le_refl k)
  simp [first,sub_mul,mul_sub,id]

theorem distinct (k : ℕ) {D : Square (3*u)}
    (x : first s P z f k*D=D) (y : B k*D=D) : D=0 := by
  exact calc
    D = first s P z f k*D := x.symm
    _ = first s P z f k*(B k*D) := congrArg (fun U => first s P z f k*U) y.symm
    _ = 0 := by rw [←mul_assoc,(orthogonal s P z f k).1,zero_mul]

theorem regenerate (le : k≤l) :
    B l = B k + first s P z f k * B l ∧
    first s P z f l = first s P z f k * first s P z f l ∧
    B l-B k = first s P z f k-first s P z f l := by
  have keep := absorbs s P z f le
  refine ⟨?_,?_,?_⟩
  · rw [first,sub_mul,one_mul,keep];abel
  · unfold first
    rw [sub_mul,one_mul,mul_sub,mul_one,keep];abel
  unfold first
  abel

def fresh (k l : ℕ) := Switch.paid s P z f l \ Switch.paid s P z f k

theorem exchange (le : k≤l) (q : ℕ) :
    q*(Switch.fixup s P z f k).card =
      q*(Switch.fixup s P z f l).card + q*(fresh s P z f k l).card ∧
    q*(Switch.paid s P z f l).card =
      q*(Switch.paid s P z f k).card + q*(fresh s P z f k l).card := by
  have step := Finset.card_sdiff_add_card_eq_card (Switch.up s P z f le)
  have total (i) : (Switch.fixup s P z f i).card+(Switch.paid s P z f i).card=2^(3*u) := by
    rw [Switch.fixup,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
      Finset.card_univ,Fintype.card_fin]
  have a := total k
  have b := total l
  unfold fresh
  rw [←Nat.mul_add,←Nat.mul_add]
  exact ⟨congrArg (q*·) (by omega),congrArg (q*·) (by omega)⟩

theorem last_bit (sat : z∈Complexity.SAT.language) (inj : Function.Injective f) :
    (fresh s P z f (n+n) (n+n+1)).card=2^(3*u)-1 ∧
    B (n+n+1)-B (n+n)=first s P z f (n+n) := by
  have shift := Finset.card_sdiff_add_card_eq_card
    (Switch.up s P z f (Nat.le_succ (n+n)))
  rw [Switch.cost_before s P z f inj,ite_eq_left sat,Switch.cost_after s P z f inj] at shift
  refine ⟨?_,?_⟩
  · have returned := congrArg (fun v : ℕ => v-1) shift
    simp only [Nat.add_sub_cancel] at returned
    exact returned
  rw [Switch.final s P z f inj,PNP.KernelTensor.matrix_eq s.legal,first]

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.absorbs
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.orthogonal
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.regenerate
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.exchange
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.last_bit
