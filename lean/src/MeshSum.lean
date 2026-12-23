import MeshIndex

/-! A nonnegative vector on nested faces gives a weighted sum of
their barycenters. Its support is exactly the largest active face.
The map preserves the total mass before normalizing. -/
namespace KnotRoundTrip.Next.Subdivision
open Finset
open Chambers.Geo (Space)
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Mesh V} {p q : Space} {x : V → ℝ}
  {i j : ℕ} {a : V}

def value (K : Mesh V) (p : Space) (i : ℕ) := p i / (label K i).card
def part (K : Mesh V) (p : Space) (i : ℕ) (a : V) :=
  if a∈label K i then value K p i else 0
def bary (K : Mesh V) (p : Space) (a : V) :=
  ∑ i∈range (dim K), part K p i a

theorem mass (K : Mesh V) (p : Space) :
    (∑ a, bary K p a)=Flags.mass (graph K) p := by
  unfold bary Flags.mass
  rw [sum_comm]
  apply sum_congr rfl
  intro i t
  have h := positive (K:=K) (i:=i) (mem_range.mp t)
  simp only [part,←Finset.sum_filter]
  have e : univ.filter (fun a => a∈label K i)=label K i := by ext;simp
  rw [e,sum_const,nsmul_eq_mul,value,mul_div_cancel₀ _ h.ne']

theorem nonnegative (h : flat K p) (i : ℕ) (a : V) : 0≤part K p i a := by
  unfold part value
  split
  · exact div_nonneg (h.1 _) (Nat.cast_nonneg _)
  exact le_rfl
theorem lower (h : flat K p) (a : V) : 0≤bary K p a := sum_nonneg fun i _ => nonnegative h i a
theorem inactive (h : flat K p) (l : i<dim K) (n : i∉active K p) : p i=0 :=
  le_antisymm (le_of_not_gt fun t => n (used.mpr ⟨l,t⟩)) (h.1 i)

theorem contributes (h : flat K p) (u : i∈active K p) (v : a∈label K i) :
    0<value K p i ∧ value K p i≤bary K p a := by
  have w := used.mp u
  exact ⟨div_pos w.2 (positive w.1),
    (show value K p i=part K p i a by rw [part,ite_eq_left v]).trans_le
      (single_le_sum (f:=fun j => part K p j a) (fun j _ => nonnegative h j a) (mem_range.mpr w.1))⟩

theorem present_all (h : flat K p) :
    a∈support (bary K p) ↔ ∃ i∈active K p, a∈label K i := by
  rw [present]
  refine ⟨fun t => ?_,fun ⟨_,u,v⟩ => (contributes h u v).1.trans_le (contributes h u v).2⟩
  by_contra! n
  have zero : bary K p a=0 := by
    apply sum_eq_zero
    intro i k
    by_cases l : i∈active K p
    · exact ite_eq_right (n i l)
    simp [part,value,inactive h (mem_range.mp k) l]
  exact t.ne' zero

def endAt (K : Mesh V) (p : Space) (i : ℕ) :=
  i∈active K p ∧ label K i=support (bary K p)
theorem last (h : flat K p) (t : (active K p).Nonempty) : ∃ i, endAt K p i := by
  obtain ⟨i,u,e⟩ := largest h (Subset.refl _) t
  refine ⟨i,u,?_⟩
  ext a
  rw [present_all h]
  exact ⟨fun v => ⟨i,u,v⟩,fun ⟨j,m,w⟩ => e _ m w⟩

theorem off (h : flat K p) (t : ¬(active K p).Nonempty) : p=0 := by
  funext i
  by_cases l : i<dim K
  · exact inactive h l (fun a => t ⟨_,a⟩)
  exact h.2.1 i (le_of_not_gt l)

end
end KnotRoundTrip.Next.Subdivision
