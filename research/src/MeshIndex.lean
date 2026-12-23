import FlagSimplex

/-! Barycentric subdivision by the comparability graph of all
nonempty faces. The input is any nonempty finite abstract complex.
Unused ambient vertices are allowed. -/
namespace KnotRoundTrip.Next.Subdivision
open Finset
open Chambers.Geo (Space)
open scoped Classical
noncomputable section

structure Mesh (V : Type) where
  faces : Finset (Finset V)
  inhabited : faces.Nonempty
  cells : ∀ s∈faces, s.Nonempty
  down : ∀ s∈faces, ∀ t⊆s, t.Nonempty → t∈faces
variable {V : Type} [Fintype V] {K : Mesh V} {p q : Space} {x : V → ℝ}
  {i j : ℕ} {a : V}

def dim (K : Mesh V) := K.faces.card
def list (K : Mesh V) : Fin (dim K) ≃ ↥K.faces :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe];rfl)).symm
def label (K : Mesh V) (i : ℕ) :=
  if h : i<dim K then (list K ⟨i,h⟩).val else ∅
def comparable (K : Mesh V) (i j : ℕ) :=
  label K i⊆label K j ∨ label K j⊆label K i
def graph (K : Mesh V) : Flags.Graph where
  size := dim K
  pos := card_pos.mpr K.inhabited
  exclude i j := decide (¬comparable K i j)
  loop i := decide_eq_false (not_not.mpr (.inl (Subset.refl _)))

theorem actual (t : i<dim K) : label K i∈K.faces := by
  rw [label,dite_eq_left t];exact (list K _).property
theorem full (t : i<dim K) : (label K i).Nonempty := K.cells _ (actual t)
theorem positive (t : i<dim K) : (0:ℝ)<(label K i).card := by exact_mod_cast card_pos.mpr (full t)
theorem unique (s : i<dim K) (t : j<dim K) (e : label K i=label K j) : i=j := by
  rw [label,dite_eq_left s,label,dite_eq_left t] at e
  exact congrArg Fin.val ((list K).injective (Subtype.ext e))
theorem covers {s : Finset V} (t : s∈K.faces) : ∃ i < dim K, label K i=s := by
  obtain ⟨i,e⟩ := (list K).surjective ⟨s,t⟩
  exact ⟨i.val,i.isLt,by rw [label,dite_eq_left i.isLt];exact congrArg Subtype.val e⟩

def support (x : V → ℝ) := univ.filter fun a => 0<x a
def carrier (K : Mesh V) :=
  {x : V → ℝ | (∀ a, 0≤x a) ∧ (∑ a, x a)=1 ∧ support x∈K.faces}
def flat (K : Mesh V) (p : Space) :=
  (∀ i, 0≤p i) ∧ (∀ i, dim K ≤ i → p i=0) ∧ Flags.compatible (graph K) p
def active (K : Mesh V) (p : Space) := (range (dim K)).filter fun i => 0<p i

theorem present : a∈support x ↔ 0<x a := by simp [support]
theorem used : i∈active K p ↔ i<dim K ∧ 0<p i := by simp [active]
theorem chain (h : flat K p) (u : i∈active K p) (v : j∈active K p) : comparable K i j := by
  have l := used.mp u
  have r := used.mp v
  by_contra b
  exact (h.2.2 i l.1 j r.1 (decide_eq_true b)).elim l.2.ne' r.2.ne'

theorem largest (h : flat K p) {T : Finset ℕ} (u : T⊆active K p) (v : T.Nonempty) :
    ∃ i∈T, ∀ j∈T, label K j⊆label K i := by
  obtain ⟨m,w,t⟩ := exists_max_image T (fun j => (label K j).card) v
  refine ⟨m,w,fun j a => ?_⟩
  rcases chain h (u a) (u w) with e|e
  · exact e
  exact (eq_of_subset_of_card_le e (t _ a)).symm.subset

end
end KnotRoundTrip.Next.Subdivision
