import VLFibreCollision
import VLSharpReplay

/-!
Every lost coordinate in this projection is a real 20-to-19 price
change of the same raw word. It has an explicit positive assignment.
The conditional source and the unconditional book keep both payments.
-/
namespace VerifierLift.Fibre
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open PNP Replay
open Source (Word)
open BarrierRoundTrip.LapPrice
variable {m E n q : ℕ}

def deficit (m : ℕ) := Nat.factorial (m+1) * (3^m-1)
def marked (m E : ℕ) : Finset (Slot E) :=
  Finset.univ.filter fun i => BarrierRoundTrip.Positive.Lap.word i ∈ sourceSet m \ targetSet m

theorem true_loss {i : Slot E} (hi : i ∈ marked m E) (hq : 7 ≤ q) :
    let z := BarrierRoundTrip.Positive.Lap.word i
    ThreeSAT.Witness z (alternating z) ∧
    IsLeast {k | Pay (Source.allSlices z) q k} (q*20) ∧
    IsLeast {k | Pay (tensor (Range.locally z)) q k} (q*19) := by
  obtain ⟨a,b⟩ := (Finset.mem_filter.mp hi).2
  have miss : BarrierRoundTrip.Positive.Lap.word i ∉ Range.D := fun h => b ((targets _).mpr ⟨a,h⟩)
  exact ⟨solves a,prices a miss hq⟩

theorem number (big : 41 ≤ m) (odd : m%2=1) (lenE : len m = E) :
    (marked m E).card = deficit m := by
  have all : BarrierRoundTrip.Positive.Lap.word '' (↑(marked m E) : Set (Slot E)) = sourceSet m \ targetSet m := by
    ext x
    constructor
    · rintro ⟨i,hit,rfl⟩
      exact (Finset.mem_filter.mp hit).2
    · intro lost
      obtain ⟨i,eq⟩ := BarrierRoundTrip.Positive.Lap.onto (lost.1.1.trans lenE)
      exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq.symm ▸ lost⟩,eq⟩
  have sub : targetSet m ⊆ sourceSet m := fun x e => ((targets x).mp e).1
  have finite : (sourceSet m).Finite := by
    rw [representation]
    exact Set.finite_range _
  have h := congrArg Set.ncard all
  rw [Set.ncard_image_of_injective _ BarrierRoundTrip.Positive.Lap.word_inj,Set.ncard_coe_finset,
    Set.ncard_sdiff' sub finite,(multiplicities big odd).1,(multiplicities big odd).2] at h
  rw [h,deficit,Nat.mul_sub,mul_one]

theorem settle (big : 41 ≤ m) (odd : m%2=1) (lenE : len m = E)
    (hq : E+1 ≤ q) :
    let A := marked m E
    let u := partitionBook A
    A.card = deficit m ∧ Accurate u q ∧ u.run.F = 0 ∧ u.run.Zhat = diagonalOn A ∧
    u.first.price q = q*(2^E-deficit m) ∧ u.second.price q = q*deficit m ∧
    u.total q = q*2^E ∧ ∀ v : Book E, Accurate v q → u.total q ≤ v.total q := by
  have sz := number big odd lenE
  let A := marked m E
  obtain ⟨a,b,c⟩ := bills A q
  refine ⟨sz,partition_ok _ _,(entries _).1,(entries _).2,?_,?_,c,fun v good => ?_⟩
  · exact a.trans (by unfold A;rw [sz])
  · exact b.trans (congrArg (q*·) sz)
  · exact c.trans_le (Window.total v hq good)

theorem original (src : Weaving.Supply) (big : 41 ≤ m) (odd : m%2=1)
    (scale : len m = 3*n) (hq : 4*(3*n) ≤ q) :
    ∃ u : ArithmeticTransfer.Joint src n, u.run.F = 0 ∧
      u.run.Zhat = diagonalOn (marked m (3*n)) ∧ u.precise q ∧
      u.first.price q = q*(2^(3*n)-deficit m) ∧ u.second.price q = q*deficit m ∧
      u.charge q = q*2^(3*n) ∧ ∀ v : ArithmeticTransfer.Joint src n,
        v.precise q → v.first.price q ≤ u.first.price q → u.second.price q ≤ v.second.price q := by
  have npos : 0 < n := by unfold len at scale;omega
  obtain ⟨sz,acc,f,z,a,b,total,_⟩ := settle big odd scale (by omega : 3*n+1 ≤ q)
  have cap : deficit m ≤ 2^(3*n) := by
    rw [← sz]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  refine ⟨joint src (partitionBook (marked m (3*n))),f,z,acc,a,b,total,fun v hv first => ?_⟩
  exact b.trans_le (Books.return_floor npos hq v hv cap (first.trans_eq a))

end
end VerifierLift.Fibre
