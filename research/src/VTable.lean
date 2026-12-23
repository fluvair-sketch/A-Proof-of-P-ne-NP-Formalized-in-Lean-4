import VTwin
import VKernel
import IKernel

/-! All entries of an exponential diagonal on one board per scale.
The K15 matrices are read on a single raw root. The six-port encoding
has the same physical shape throughout the table. A single finite public
level separates the labels at every scale. -/
namespace KnotRoundTrip.Next.Batch.Table
open Complexity BarrierRoundTrip
open LivePairs LiveFork EqualReturn FixedTests
open PNP.Replay
open Ports (Bits)
open scoped Classical
noncomputable section

def diagonal : Language := {z | pairFst z=pairSnd z}
theorem easy : diagonal∈P := FPPred.mem_P (Board.eq_fp pairFst_mem_FP pairSnd_mem_FP)

abbrev PrintsEq (g : Bits → Bits) := Prints (route diagonalᶜ diagonal) g
def works (g : Bits → Bits) := PrintsEq g ∧ determines diagonal (query g)
theorem once : ∃ g, works g :=
  (total diagonal).mp (P_subset_NP_inter_coNP easy)

def label (n : ℕ) : Slot (3*n) ≃ (Fin (3*n) → Bool) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin])
variable {n k : ℕ} {g : Bits → Bits}
def row (i : Slot (3*n)) := List.ofFn (label n i)
def nameAt (i j : Slot (3*n)) := pair (row i) (row j)
def point (g : Bits → Bits) (i j : Slot (3*n)) := query g (nameAt i j)

theorem dimension (i j : Slot (3*n)) : (nameAt i j).length=9*n+2 := by
  rw [nameAt,pair_length,row,row,List.length_ofFn,List.length_ofFn];omega

theorem represented (i j : Slot (3*n)) : nameAt i j∈diagonal ↔ i=j := by
  rw [diagonal,Set.mem_ofPred_eq,nameAt,pairFst_pair,pairSnd_pair,
    row,row,List.ofFn_inj,(label n).injective.eq_iff]

theorem forced (h : works g) (i j : Slot (3*n)) :
    Forced (point g i j) (decide (i=j)) := by
  have z := h.2.2 (nameAt i j)
  rw [decide_eq_decide.mpr (represented i j)] at z
  exact z

theorem all_same (h : works g) (i j l m : Slot (3*n)) (a b : SixPorts.Role) :
    let p := role g (nameAt i j) a
    let q := role g (nameAt l m) b
    Physical p q ∧ exposed 2 p=exposed 2 q :=
  Batch.all h.1 ((dimension _ _).trans (dimension _ _).symm) _ _

theorem incompatible (h : works g) {i j : Slot (3*n)} (ne : i≠j) (r : Slot (3*n)) :
    Switch.collision (Switch.pairSet (point g i j) (point g r r)) := by
  have a := forced h i j
  have b := forced h r r
  rw [decide_eq_false ne] at a
  rw [decide_eq_true rfl] at b
  exact Switch.opposed a b

theorem root (h : works g) (i j : Slot (3*n)) :
    k15 g (nameAt i j) false=(if i=j then 1 else 0) ∧
    k15 g (nameAt i j) true=(if i=j then 0 else 1) := by
  have y := exactly_one h.1 (forced h i j)
  by_cases e : i=j
  · rw [decide_eq_true e] at y
    rw [ite_eq_left e,ite_eq_left e]
    exact y.symm
  rw [decide_eq_false e] at y
  rw [ite_eq_right e,ite_eq_right e]
  exact y

def readMatrix (g : Bits → Bits) (n : ℕ) : Square (3*n) :=
  Matrix.of fun i j => ((k15 g (nameAt i j) false).toNat:ℝ)

theorem identity (h : works g) (n : ℕ) : readMatrix g n=1 := by
  ext i j
  rw [readMatrix,Matrix.of_apply,(root h i j).1,Matrix.one_apply]
  by_cases e : i=j <;> simp [e]

theorem equal_kernel (h : works g) (n : ℕ) {a : Weave.Anchored.Rows}
    (ok : Weave.Anchored.Accepts a) :
    readMatrix g n=PNP.KernelTensor.matrix a n :=
  (identity h n).trans (PNP.KernelTensor.matrix_eq ok n).symm

theorem equal_paid (h : works g) (l : 3*n≤k^3) :
    readMatrix g n=Floor.MatrixTest.paid l :=
  (identity h n).trans (Floor.MatrixTest.unit l).symm

/-- One decoder, before choosing the dimension or any matrix entry. -/
theorem separated (h : works g) :
    ∃ m, ∃ f : List ℕ → Bool, ∀ n, ∀ i j : Slot (3*n),
      f (view m (point g i j))=true ↔ i=j := by
  obtain ⟨m,f,d⟩ := (recover_output h.1 diagonal).mp easy
  exact ⟨m,f,fun _ i j => (d _).trans (represented i j)⟩

theorem no_binary (h : works g) {m : ℕ} (f : List ℕ → Bool)
    (d : ∀ n, ∀ i j : Slot (3*n), f (view m (point g i j))=true ↔ i=j) : 3≤m := by
  by_contra! v
  let i : Slot (3*1) := 0
  let j : Slot (3*1) := 1
  have eq : view 2 (point g i i)=view 2 (point g i j) :=
    congrArg Prod.fst (all_same h i i i j none none).2
  have value := (d 1 i i).mpr rfl
  rw [LivePairs.lower (show m≤2 by omega) eq] at value
  exact (by decide : i≠j) ((d 1 i j).mp value)
end
end KnotRoundTrip.Next.Batch.Table
