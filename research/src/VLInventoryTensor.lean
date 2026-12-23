import VLInventoryGrowth

/-! Disjoint indicated columns for each source row. A row can have
arbitrarily many witnesses, but contributes exactly one direction.
No existential bit is used to generate an individual matrix entry.
-/
namespace VerifierLift.Inventory
noncomputable section
open scoped Classical
open VerifierLift.Orbit (Sq Thin Slender)
variable {I W : Type} [Fintype I] [Fintype W] [DecidableEq I] [DecidableEq W]

abbrev Place (I W : Type) := I ⊕ (I × W)

def liveRows (V : I → W → Prop) := Finset.univ.filter (fun i => ∃ w,V i w)
def incidence (V : I → W → Prop) : Sq (Place I W) := Matrix.of fun i j =>
  match i,j with
  | .inl x,.inr (y,w) => if x=y ∧ V x w then 1 else 0
  | _,_ => 0

omit [Fintype I] [Fintype W] [DecidableEq W] in
theorem tiny (V : I → W → Prop) (i j : Place I W) : Thin (incidence V i j) := by
  rcases i with i|i <;> rcases j with j|⟨j,w⟩
  · exact Or.inl rfl
  · change Thin (if i=j ∧ V i w then 1 else 0)
    split <;> simp [Thin]
  · exact Or.inl rfl
  · exact Or.inl rfl

omit [DecidableEq W] in
theorem supported (V : I → W → Prop) :
    (incidence V).rank ≤ Fintype.card ↥(liveRows V) := by
  rw [Fintype.card_coe]
  let row := fun i : I => (Sum.inl i : Place I W)
  refine (Matrix.rank_le_card_of_support_subset _ ((liveRows V).image row) ?_).trans
    Finset.card_image_le
  rw [Function.support_subset_iff']
  rintro (i|a) off
  · have no (w : W) : ¬V i w := fun h => off
      (Finset.mem_image_of_mem row (Finset.mem_filter.mpr ⟨Finset.mem_univ _,w,h⟩))
    funext j
    change incidence V (.inl i) j=0
    rcases j with j|⟨j,w⟩ <;> simp [incidence,no]
  · funext j
    change incidence V (.inr a) j=0
    cases j <;> rfl

theorem dual (V : I → W → Prop) : Lattice.Dual (incidence V) (↥(liveRows V)) 1 := by
  choose w hw using (fun i : ↥(liveRows V) => (Finset.mem_filter.mp i.property).2)
  let r := fun i : ↥(liveRows V) => (Sum.inl i.val : Place I W)
  let c := fun i : ↥(liveRows V) => (Sum.inr (i.val,w i) : Place I W)
  let R : Matrix (Place I W) (↥(liveRows V)) ℝ :=
    Matrix.of fun j k => if j=c k then 1 else 0
  refine ⟨r,R,?_,?_⟩
  · ext i j
    rw [Matrix.mul_apply,Finset.sum_eq_single_of_mem (c j) (Finset.mem_univ _)]
    · by_cases e : i=j
      · subst i;simp [incidence,r,c,R,hw]
      · have ne : i.val ≠ j.val := fun eq => e (Subtype.ext eq)
        simp [incidence,r,c,R,ne,e]
    · intro k _ ne;simp [R,ne]
  · intro i j
    change Lattice.Coeff 1 (if i=c j then 1 else 0)
    split
    · exact Lattice.one le_rfl
    · exact Lattice.zero 1

abbrev Ports (I W : Type) := Port (Fin 17) (Place I W)
def tensor (V : I → W → Prop) := Pencil.encode (Fin 17) (incidence V)
def dim (I W : Type) [Fintype I] [Fintype W] := Fintype.card (Ports I W)

theorem exact_counts (V : I → W → Prop) :
    (incidence V).rank=(liveRows V).card ∧
    IsLeast {r | Width (tensor V) r} (dim I W+(liveRows V).card) ∧
    ∀ q, Lattice.Safe (dim I W) 1 q →
      IsLeast {p | Pay (tensor V) q p} (q*(dim I W+(liveRows V).card)) := by
  have h := Lattice.optimal (D:=Fin 17) (dual V) (supported V) (tiny V) le_rfl
  rw [Fintype.card_coe] at h
  exact h

end
end VerifierLift.Inventory
