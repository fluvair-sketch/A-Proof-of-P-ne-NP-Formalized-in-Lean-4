import FWSourceStop

/-! A nonconstant cut bit can be shared by the two orthogonal projections
    on the even fibre. Crossing its two distinct answers necessarily
    leaves that fibre. This uses the original transposed-entry bit. -/
namespace FinalWeave.StopParity
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open PNP.Replay (Slot Run)
open PNP.Weaving (Supply)
open Paid (Vec signal)
open Mask (mass label pin F)
open scoped Classical
noncomputable section
variable {E u : ℕ}

def part (S : Finset (Slot E)) (v : Vec E) : F := ∑ i ∈ S, v i

theorem whole (S : Finset (Slot E)) (v : Vec E) :
    part S v + part Sᶜ v=mass v :=
  Finset.sum_add_sum_compl S v

theorem cmp (S : Finset (Slot E)) (i j : Slot E) :
    part S (pin i + pin j)=Mask.bit (SquareMask.bit S i j) := by
  rw [SquareMask.bit_eq]
  simp only [part,Pi.add_apply,pin,Finset.sum_add_distrib,Finset.sum_ite_eq']
  by_cases a : i∈S <;> by_cases b : j∈S <;> simp [a,b,Mask.bit] <;> decide

theorem pair_even (i j : Slot E) : label (pin i+pin j)=false := by
  have h := Mask.pairs_ok (Mask.enumeration E)
    ((Mask.enumeration E).symm i) ((Mask.enumeration E).symm j)
  simpa only [Mask.pair,Equiv.apply_symm_apply] using h

theorem complementary (S : Finset (Slot E)) {v : Vec E} (h : label v=false) :
    part Sᶜ v=part S v := by
  have zero : mass v=0 := by simpa [label] using h
  exact (by decide : ∀ i j : F, i+j=0 → j=i) _ _ ((whole S v).trans zero)

theorem outside (S : Finset (Slot E)) {x y z : Vec E}
    (hy : label y=false) (diff : part S x ≠ part S y)
    (left : part S z=part S x) (right : part Sᶜ z=part Sᶜ y) : label z=true := by
  apply Bool.eq_true_of_not_eq_false
  intro hz
  exact diff (left.symm.trans ((complementary S hz).symm.trans
    (right.trans (complementary S hy))))

private theorem entry (S : Finset (Slot E)) (i j : Slot E) :
    Rank.reduce (Paid.cleared (Port.diagPiece S)) i j =
      if i=j ∧ i∈S then 1 else 0 := by
  have e := Paid.clears (Port.diagPiece S) i j
  rw [show (Port.diagPiece S).height=0 from rfl,pow_zero,one_mul,
      Port.diagPiece_matrix,Port.diag,Matrix.of_apply] at e
  have eq : Paid.cleared (Port.diagPiece S) i j = if i=j ∧ i∈S then 1 else 0 := by
    split <;> rename_i h
    · rw [ite_eq_left h] at e
      exact_mod_cast e.symm
    rw [ite_eq_right h] at e
    exact_mod_cast e.symm
  simp [Rank.reduce,eq,apply_ite]

theorem project (S : Finset (Slot E)) (v : Vec E) (i : Slot E) (hi : i∈S) :
    (Rank.reduce (Paid.cleared (Port.diagPiece S))).mulVec v i=v i := by
  rw [Matrix.mulVec,dotProduct]
  simp [entry,hi]

def sumRead {D : Type} (A : Vec E → D) (S : Finset (Slot E)) :=
  ∀ x y, A x=A y → part S x=part S y

theorem two_sides (s : Supply) (r : Run (3*u)) (S : Finset (Slot (3*u))) :
    let w := Allocate.allocate s r Sᶜ
    sumRead (signal w.first) S ∧ sumRead (signal w.second) Sᶜ := by
  intro w
  constructor
  · intro x y eq
    apply Finset.sum_congr rfl
    intro i hi
    have same := congrFun (congrFun eq (⟨0,by exact Nat.zero_lt_one⟩)) i
    change (Rank.reduce (Paid.cleared (Port.diagPiece Sᶜᶜ))).mulVec x i =
      (Rank.reduce (Paid.cleared (Port.diagPiece Sᶜᶜ))).mulVec y i at same
    rwa [compl_compl,project S x i hi,project S y i hi] at same
  intro x y eq
  apply Finset.sum_congr rfl
  intro i hi
  have same := congrFun (congrFun eq (⟨0,by exact Nat.zero_lt_one⟩)) i
  change (Rank.reduce (Paid.cleared (Port.diagPiece Sᶜ))).mulVec x i =
    (Rank.reduce (Paid.cleared (Port.diagPiece Sᶜ))).mulVec y i at same
  rwa [project Sᶜ x i hi,project Sᶜ y i hi] at same

theorem shared (s : Supply) (r : Run (3*u)) (S : Finset (Slot (3*u))) :
    let w := Allocate.allocate s r Sᶜ
    Angle.Resolves label (signal w.first) (part S) ∧
      Angle.Resolves label (signal w.second) (part S) := by
  obtain ⟨left,right⟩ := two_sides s r S
  exact ⟨fun x y _ _ eq => left x y eq,fun x y hx hy eq =>
    (complementary S hx).symm.trans ((right x y eq).trans (complementary S hy))⟩

theorem incompatible_inputs (s : Supply) (r : Run (3*u)) (S : Finset (Slot (3*u)))
    (i j : Slot (3*u)) (a : i∈S) (b : j∉S) :
    let w := Allocate.allocate s r Sᶜ
    let x := pin i + pin j
    let y := pin i + pin i
    label x=false ∧ label y=false ∧ part S x ≠ part S y ∧
      ∀ z, signal w.first z=signal w.first x →
        signal w.second z=signal w.second y → label z=true := by
  intro w x y
  have diff : part S x ≠ part S y := by
    unfold x y
    rw [cmp,cmp]
    simp [SquareMask.bit_eq,a,b,Mask.bit]
  obtain ⟨left,right⟩ := two_sides s r S
  exact ⟨pair_even ..,pair_even ..,diff,fun z h k =>
    outside S (pair_even i i) diff (left z x h) (right z y k)⟩

end
end FinalWeave.StopParity
#print axioms FinalWeave.StopParity.cmp
#print axioms FinalWeave.StopParity.outside
#print axioms FinalWeave.StopParity.shared
#print axioms FinalWeave.StopParity.incompatible_inputs
