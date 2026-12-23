import MeshSum

/-! The coefficient of the largest active face is determined:
its value per vertex is the smallest positive coordinate of the
output vector. Remove that face and repeat. -/
namespace KnotRoundTrip.Next.Subdivision
open Finset
open Chambers.Geo (Space)
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Mesh V} {p q : Space} {x : V → ℝ}
  {i j : ℕ} {a : V}


theorem uncovered (h : flat K p) (t : endAt K p i) :
    ∃ a∈label K i, ∀ j∈(active K p).erase i, a∉label K j := by
  by_cases a : ((active K p).erase i).Nonempty
  · obtain ⟨j,m,b⟩ := largest h (erase_subset _ _) a
    obtain ⟨r,s⟩ := mem_erase.mp m
    have u : label K j⊆label K i := by
      intro x v
      rw [t.2,present_all h];exact ⟨_,s,v⟩
    have v : ¬(label K i⊆label K j) :=
      fun e => r (unique (used.mp s).1 (used.mp t.1).1 (Subset.antisymm u e))
    obtain ⟨k,p,q⟩ := Finset.not_subset.mp v
    exact ⟨k,p,fun l c g => q (b l c g)⟩
  obtain ⟨k,m⟩ := full (used.mp t.1).1
  exact ⟨k,m,fun j b => (a ⟨_,b⟩).elim⟩

theorem minimum (h : flat K p) (t : endAt K p i) :
    ∃ a∈label K i, bary K p a=value K p i := by
  obtain ⟨u,s,l⟩ := uncovered h t
  refine ⟨u,s,?_⟩
  unfold bary
  rw [sum_eq_single_of_mem i (mem_range.mpr (used.mp t.1).1),part,ite_eq_left s]
  intro j a b
  by_cases v : j∈active K p
  · exact ite_eq_right (l j (mem_erase.mpr ⟨b,v⟩))
  simp [part,value,inactive h (mem_range.mp a) v]

theorem leading (h : flat K p) (k : flat K q) (e : bary K p=bary K q)
    (t : endAt K p i) : endAt K q i ∧ p i=q i := by
  have m : (active K q).Nonempty := by
    obtain ⟨a,l⟩ := full (used.mp t.1).1
    rw [t.2,e,present_all k] at l
    obtain ⟨j,v,_⟩ := l;exact ⟨_,v⟩
  obtain ⟨j,s⟩ := last k m
  have b := unique (used.mp t.1).1 (used.mp s.1).1 (by rw [t.2,s.2,e])
  subst j
  obtain ⟨a,l,u⟩ := minimum h t
  obtain ⟨c,r,v⟩ := minimum k s
  have g : value K p i=value K q i :=
    le_antisymm ((contributes h t.1 r).2.trans_eq ((congrFun e c).trans v))
       ((contributes k s.1 l).2.trans_eq ((congrFun e.symm a).trans u))
  have z := positive (used.mp t.1).1
  exact ⟨s,(div_left_inj' z.ne').mp g⟩

def remove (p : Space) (i : ℕ) := Function.update p i 0

theorem subset (p : Space) (i : ℕ) :
    active K (remove p i)⊆(active K p).erase i := by
  intro j h
  obtain ⟨a,b⟩ := used.mp h
  by_cases e : j=i
  · subst j;simp [remove] at b
  rw [remove,Function.update_of_ne e] at b
  exact mem_erase.mpr ⟨e,used.mpr ⟨a,b⟩⟩

theorem erase_ok (h : flat K p) (i : ℕ) : flat K (remove p i) := by
  have v (j) (e : p j=0) : remove p i j=0 := by
    by_cases l : j=i <;> simp [remove,l,e]
  refine ⟨fun j => ?_,fun _ l => v _ (h.2.1 _ l),
    fun j r k s t => (h.2.2 _ r _ s t).imp (v _) (v _)⟩
  by_cases l : j=i
  · subst j;simp [remove]
  rw [remove,Function.update_of_ne l];exact h.1 _

theorem difference (p : Space) (r : i<dim K) (a : V) :
    bary K p a=part K p i a+bary K (remove p i) a := by
  have g := mem_range.mpr r
  unfold bary
  rw [←add_sum_erase _ _ g,←add_sum_erase _ (fun j => part K (remove p i) j a) g]
  have u : part K (remove p i) i a=0 := by simp [part,value,remove]
  rw [u,zero_add]
  apply congrArg (part K p i a+·)
  apply sum_congr rfl
  intro j l
  simp only [part,value,remove,Function.update_of_ne (mem_erase.mp l).1]

end
end KnotRoundTrip.Next.Subdivision
