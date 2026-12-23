import MeshPeel

/-! Peeling the largest face recovers every coefficient, even on
ties where many coordinates attain exactly the same positive value. -/
namespace KnotRoundTrip.Next.Subdivision
open Finset
open Chambers.Geo (Space)
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Mesh V} {p q : Space} {x : V → ℝ}
  {i j : ℕ} {a : V}

theorem zero_map (K : Mesh V) : bary K 0=0 := by funext a;simp [bary,part,value]
theorem clear (h : flat K p) (e : bary K p=0) : p=0 := by
  apply off h
  rintro ⟨j,n⟩
  obtain ⟨a,t⟩ := full (used.mp n).1
  have b := (present_all h).mpr ⟨j,n,t⟩
  rw [e,present] at b
  exact (lt_irrefl 0 b)

theorem remove_eq (h : flat K p) (k : flat K q) (e : bary K p=bary K q)
    (t : endAt K p i) :
    bary K (remove p i)=bary K (remove q i) := by
  have u := (leading h k e t).2
  have s := (used.mp t.1).1
  funext a
  have g := congrFun e a
  rw [difference p s,difference q s] at g
  have l : part K p i a=part K q i a := by rw [part,part,value,value,u]
  rw [l] at g;exact add_left_cancel g

theorem determined (h : flat K p) (k : flat K q) (e : bary K p=bary K q) : p=q := by
  suffices g : ∀ m : ℕ, ∀ p q : Space, flat K p → flat K q → bary K p=bary K q →
      (active K p).card < m → p=q from
    g _ p q h k e (Nat.lt_succ_self _)
  intro m
  induction m with
  | zero => exact fun _ _ _ _ _ u => (Nat.not_lt_zero _ u).elim
  | succ m ih =>
    intro x y a b f l
    by_cases s : (active K x).Nonempty
    · obtain ⟨j,t⟩ := last a s
      have z : (active K (remove x j)).card < m := by
        have r := card_le_card (subset (K:=K) x j)
        rw [card_erase_of_mem t.1] at r
        have v := card_pos.mpr s
        omega
      have g := ih _ _ (erase_ok a j) (erase_ok b j) (remove_eq a b f t) z
      funext i
      by_cases v : i=j
      · subst i;exact (leading a b f t).2
      simpa only [remove,Function.update_of_ne v] using congrFun g i
    have g := off a s
    rw [g,zero_map] at f
    exact g.trans (clear b f.symm).symm

theorem empty (K : Mesh V) : flat K 0 :=
  ⟨fun _ => le_rfl,fun _ _ => rfl,fun _ _ _ _ _ => .inl rfl⟩

theorem mass_one (h : flat K p) (e : (∑ a,bary K p a)=1) :
    p∈Flags.simplex (graph K) := by
  rw [mass] at e
  refine ⟨⟨⟨fun i => ⟨h.1 i,?_⟩,h.2.1⟩,h.2.2⟩,e⟩
  by_cases u : i<dim K
  · exact (single_le_sum (s:=range (dim K)) (f:=p)
      (fun j _ => h.1 j) (mem_range.mpr u)).trans_eq e
  rw [h.2.1 i (le_of_not_gt u)];exact zero_le_one

theorem from_simplex (s : p∈Flags.simplex (graph K)) : flat K p :=
  ⟨fun i => (s.1.1.1 i).1,s.1.1.2,s.1.2⟩

theorem into (h : p∈Flags.simplex (graph K)) : bary K p∈carrier K := by
  have t := from_simplex h
  have s : (active K p).Nonempty := by
    by_contra b
    have a := h.2
    rw [off t b] at a
    simp [Flags.mass] at a
  obtain ⟨i,m⟩ := last t s
  exact ⟨lower t,(mass _ _).trans h.2,m.2 ▸ actual (used.mp m.1).1⟩

end
end KnotRoundTrip.Next.Subdivision
