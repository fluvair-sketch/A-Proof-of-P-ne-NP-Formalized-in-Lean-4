import SecondSwap

/-! The same indexing is used on the rows and columns of a realized
eight-slot panel. Its actual live-prefix truth table is the identity. -/
namespace SecondExchange
open Weave.OddCube Weave.Cauchy
open Weave.SharedFaces (all8)
open scoped Classical
noncomputable section

def e : Corner ≃ Slot 7 := Fintype.equivOfCardEq (by simp [Corner, Slot])

def truthRow (q : LivePairs.Query) (A : Panel 7) (i : Corner) : Filling :=
  fun j => decide (LivePairs.yes (cell q A (e i) (e j)))

private theorem at_point (i j : Corner) : point i j = true ↔ j = i := by
  rcases i with ⟨a,b,c⟩
  rcases j with ⟨u,v,w⟩
  cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> cases w <;> decide

theorem truth_point (q : LivePairs.Query) (A : Panel 7) (real : Realizes q A)
    (i : Corner) : truthRow q A i = point i := by
  funext j
  apply Bool.eq_iff_iff.mpr
  rw [truthRow, decide_eq_true_eq, at_point]
  exact ((real (e i)).2 (e j)).trans e.injective.eq_iff

theorem kernel_truth (q : LivePairs.Query) (A : Panel 7) (real : Realizes q A)
    (f : Filling) (i : Corner) :
    CauchyDrop.kernel f (truthRow q A i) = half f i := by
  rw [truth_point q A real, CauchyDrop.kernel, conv_point]
  rfl

theorem kernel_hit (q : LivePairs.Query) (A : Panel 7) (real : Realizes q A)
    (x y z : Bool) :
    CauchyDrop.kernel K15Code.f (truthRow q A (K15Code.name x y z)) = K15Code.hit x y z :=
  kernel_truth q A real _ _

theorem kernel_exact (q : LivePairs.Query) (A : Panel 7) (real : Realizes q A)
    (x y z : Bool) :
    K15Code.read13b (CauchyDrop.kernel K15Code.f (truthRow q A (K15Code.name x y z))) = true
      ↔ K15Code.bit x + K15Code.bit y + K15Code.bit z = 1 := by
  rw [kernel_hit q A real, K15Code.exact]

theorem odd_k15 : Odd K15Code.f := rfl

def total (f : Filling) (g : Corner → Filling) : BitVec 12 :=
  all8.foldr (fun i t => CauchyDrop.kernel f (g i) ^^^ t) 0

theorem total_truth (q : LivePairs.Query) (A : Panel 7) (real : Realizes q A)
    (f : Filling) (odd : Odd f) : total f (truthRow q A) = 1 := by
  have read (l : List Corner) :
      l.foldr (fun i t => CauchyDrop.kernel f (truthRow q A i) ^^^ t) 0 = scan f l := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.foldr_cons, kernel_truth q A real, ih, scan]
  rw [total, read]
  exact (scan_eq_one_iff_perm odd rfl).mpr (List.Perm.refl _)

theorem total_const (f b : Filling) : total f (fun _ => b) = 0 := by
  simp only [total, all8, List.foldr_cons, List.foldr_nil, ← BitVec.xor_assoc,
    BitVec.xor_self, BitVec.zero_xor]

end
end SecondExchange

#print axioms SecondExchange.truth_point
#print axioms SecondExchange.kernel_hit
#print axioms SecondExchange.kernel_exact
#print axioms SecondExchange.odd_k15
#print axioms SecondExchange.total_truth
#print axioms SecondExchange.total_const
