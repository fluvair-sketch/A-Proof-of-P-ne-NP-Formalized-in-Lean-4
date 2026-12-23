import FWMergeLimit
import ActualBook
import VLDefectBill

/-! Exact complementary integer projections, on any specified history.
    Keep one real-rank piece per bill, and identify each individual
    signal with its original binary reduction. -/
namespace FinalWeave.QuantBook
open PNP.Replay
open VerifierLift
noncomputable section
variable {E : ℕ}

private def asReal (A : Matrix (Slot E) (Slot E) ℤ) : Square E :=
  A.map (Int.castRingHom ℝ)

private theorem integral (A : Matrix (Slot E) (Slot E) ℤ) :
    PNP.Determinant.Dyadic 0 (asReal A) := by
  intro i j
  exact ⟨A i j,by rw [pow_zero,one_mul];rfl⟩

private theorem complement (A : Matrix (Slot E) (Slot E) ℤ) :
    asReal (1-A)=1-asReal A := by
  ext i j
  by_cases e : i=j <;> simp [asReal,e]

private def post (X : Square E) (A : Matrix (Slot E) (Slot E) ℤ) : Bill X where
  count := (Books.pay (integral A)).count
  parts := (Books.pay (integral A)).parts
  G := X-asReal A
  L := 0
  identity := by
    have t := (Books.pay (integral A)).identity
    rw [show (Books.pay (integral A)).G=0 from rfl,
      show (Books.pay (integral A)).L=0 from rfl,add_zero,add_zero] at t
    rw [←t,add_zero];abel

private theorem read (X : Square E) (A : Matrix (Slot E) (Slot E) ℤ)
    (x y : Paid.Vec E) :
    Paid.signal (post X A) x=Paid.signal (post X A) y ↔
      (Rank.reduce A).mulVec x=(Rank.reduce A).mulVec y := by
  have clear (k : Fin (post X A).count) : Paid.cleared ((post X A).parts k)=A := by
    have eq : ((post X A).parts k).matrix=asReal A :=
      (Books.factors (asReal A)).choose_spec.choose_spec
    ext i j
    have atEntry := Paid.clears ((post X A).parts k) i j
    rw [show ((post X A).parts k).height=0 from rfl,pow_zero,one_mul,eq] at atEntry
    exact Int.cast_injective (α:=ℝ) atEntry.symm
  have atSlot (v : Paid.Vec E) (k : Fin (post X A).count) :
      Paid.signal (post X A) v k=(Rank.reduce A).mulVec v := by
    change (Rank.reduce (Paid.cleared ((post X A).parts k))).mulVec v=_
    rw [clear]
  constructor
  · intro h
    have t := congrFun h ⟨0,by change 0<1;decide⟩
    rwa [atSlot,atSlot] at t
  intro h
  funext k
  rw [atSlot,atSlot,h]

theorem realize (r : Run E) (A : Matrix (Slot E) (Slot E) ℤ) (proj : A*A=A) :
    ∃ w : Book E, w.run=r ∧ (∀ q, Accurate w q ∧ w.total q=q*2^E) ∧
      (∀ x y : Paid.Vec E, Paid.signal w.first x=Paid.signal w.first y ↔
        (Rank.reduce A).mulVec x=(Rank.reduce A).mulVec y) ∧
      (∀ x y : Paid.Vec E, Paid.signal w.second x=Paid.signal w.second y ↔
        (Rank.reduce (1-A)).mulVec x=(Rank.reduce (1-A)).mulVec y) := by
  let w : Book E := ⟨r,post _ A,post _ (1-A)⟩
  have exactProj : asReal A*asReal A=asReal A := by
    unfold asReal
    rw [←Matrix.map_mul,proj]
  have rank := (DefectBill.projection _).mpr exactProj
  rw [Fintype.card_fin] at rank
  have g : w.first.G+w.second.G=0 := by
    change (r.Z-r.Zhat-asReal A)+(r.Zhat-r.F-asReal (1-A))=0
    rw [complement,Run.Z,Run.F];abel
  refine ⟨w,rfl,fun q => ⟨?_,?_⟩,read _ _,read _ _⟩
  · unfold Accurate
    rw [g]
    refine ⟨fun _ _ => ⟨0,by simp⟩,fun i j => ?_⟩
    change |((0:Square E)+0) i j|≤_
    simp
  change (Books.pay (integral A)).price q+(Books.pay (integral (1-A))).price q=_
  rw [Books.price,Books.price,complement,←Nat.mul_add,Nat.add_comm (asReal A).rank,rank]

end
end FinalWeave.QuantBook
#print axioms FinalWeave.QuantBook.realize
