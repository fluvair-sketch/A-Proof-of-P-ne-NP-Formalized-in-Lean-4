import FWMergeLimit

/-! An integral projection prescribed by two disjoint nonempty cuts.
    Choose z with integral sum one on S, and retain a pivot in T.
    The image is spanned by z and the unit at that pivot. -/
namespace FinalWeave.QuantProject
open PNP.Replay (Slot)
open Matrix
open scoped Classical
noncomputable section
variable {E : ℕ} {α : Type} [CommRing α]

def column (T : Finset (Slot E)) (j : Slot E) (z : Slot E → α) (i : Slot E) :=
  z i - if i=j then ∑ k∈T, z k else 0

def proj (S T : Finset (Slot E)) (j : Slot E) (z : Slot E → α) :
    Matrix (Slot E) (Slot E) α :=
  Matrix.of fun i k => (if k∈S then column T j z i else 0) +
    (if i=j then (if k∈T then 1 else 0) else 0)

variable {S T : Finset (Slot E)} {j : Slot E} {z : Slot E → α}

theorem col_sum (V : Finset (Slot E)) :
    (∑ i∈V, column T j z i) =
      (∑ i∈V, z i) - if j∈V then ∑ i∈T, z i else 0 := by
  simp [column,Finset.sum_sub_distrib]

theorem act (S T : Finset (Slot E)) (j : Slot E) (z x : Slot E → α) (i : Slot E) :
    (proj S T j z).mulVec x i =
      column T j z i * (∑ k∈S, x k) + if i=j then ∑ k∈T, x k else 0 := by
  by_cases eq : i=j
  · simp [mulVec,dotProduct,proj,eq,add_mul,ite_mul,Finset.sum_add_distrib,
      Finset.mul_sum]
  simp [mulVec,dotProduct,proj,eq,ite_mul,Finset.mul_sum]

theorem collect (V : Finset (Slot E)) (x : Slot E → α) :
    (∑ i∈V, (proj S T j z).mulVec x i) =
      (∑ i∈V, column T j z i) * (∑ k∈S, x k) +
        if j∈V then ∑ k∈T, x k else 0 := by
  simp [act,Finset.sum_add_distrib,Finset.sum_mul]

theorem retains (sj : j∉S) (tj : j∈T) (sum : (∑ i∈S, z i)=1) (x : Slot E → α) :
    (∑ i∈S, (proj S T j z).mulVec x i)=(∑ i∈S, x i) ∧
    (∑ i∈T, (proj S T j z).mulVec x i)=(∑ i∈T, x i) := by
  rw [collect,collect,col_sum,col_sum]
  simp [sj,tj,sum]

theorem idempotent (sj : j∉S) (tj : j∈T) (sum : (∑ i∈S, z i)=1) :
    proj S T j z * proj S T j z=proj S T j z := by
  let P := proj S T j z
  have eq (x : Slot E → α) : P.mulVec (P.mulVec x)=P.mulVec x := by
    funext i
    obtain ⟨a,b⟩ := retains sj tj sum x
    change (proj S T j z).mulVec ((proj S T j z).mulVec x) i = (proj S T j z).mulVec x i
    rw [act,a,b,act]
  change P*P=P
  apply Matrix.mulVec_injective
  funext x
  rw [←Matrix.mulVec_mulVec]
  exact eq x

theorem reduce (S T : Finset (Slot E)) (j : Slot E) (z : Slot E → ℤ) :
    FinalWeave.Rank.reduce (proj S T j z)=proj S T j (fun i => (z i : ZMod 2)) := by
  ext i k
  by_cases a : k∈S <;> by_cases b : k∈T <;> by_cases c : i=j <;>
    simp [FinalWeave.Rank.reduce,proj,column,a,b,c]

theorem reduce_compl (S T : Finset (Slot E)) (j : Slot E) (z : Slot E → ℤ) :
    FinalWeave.Rank.reduce (1-proj S T j z)=1-proj S T j (fun i => (z i : ZMod 2)) := by
  rw [←reduce]
  ext i k
  simp [FinalWeave.Rank.reduce,Matrix.one_apply,apply_ite]

end
end FinalWeave.QuantProject
#print axioms FinalWeave.QuantProject.act
#print axioms FinalWeave.QuantProject.retains
#print axioms FinalWeave.QuantProject.idempotent
#print axioms FinalWeave.QuantProject.reduce
#print axioms FinalWeave.QuantProject.reduce_compl
