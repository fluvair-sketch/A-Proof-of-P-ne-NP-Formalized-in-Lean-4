import MeshGrow

/-! Surjectivity without choosing an order for equal entries.
Subtract the least strictly positive coordinate on the support.
This removes at least one vertex at every recursive step. -/
namespace KnotRoundTrip.Next.Subdivision
open Finset
open Chambers.Geo (Space)
open scoped Classical
noncomputable section
variable {V : Type} [Fintype V] {K : Mesh V} {p q : Space} {x : V → ℝ}
  {i j : ℕ} {a : V}

theorem build {s : Finset V} (a : s∈K.faces) (m : ℕ) :
    ∀ y : V → ℝ, (∀ v, 0≤y v) → support y⊆s → (support y).card < m →
      ∃ p, flat K p ∧ bary K p=y := by
  induction m with
  | zero => exact fun _ _ _ v => (Nat.not_lt_zero _ v).elim
  | succ m ih =>
    intro y h sub r
    by_cases u : (support y).Nonempty
    · obtain ⟨i,t,b⟩ := covers (K.down _ a _ sub u)
      obtain ⟨v,j,l⟩ := exists_min_image _ y u
      have g := present.mp j
      have k := reduction y j
      have w := reduces y g.le
      obtain ⟨p,f,e⟩ := ih (subtract y (y v)) (fun _ => le_max_left _ _)
        (w.trans sub) (by omega)
      have q : support (bary K p)⊆label K i := by rwa [e,b]
      have empty_i : p i=0 := by
        apply inactive f t
        intro z
        have j0 : v∈support (bary K p) :=
          (present_all f).mpr ⟨i,z,by rwa [b]⟩
        rw [e] at j0
        simp [present,subtract] at j0
      refine ⟨add K p i (y v),grew f t q g.le,?_⟩
      funext w0
      rw [installed empty_i t,e,b,subtract]
      by_cases d : w0∈support y
      · rw [ite_eq_left d,max_eq_right (sub_nonneg.mpr (l _ d))];ring
      have not_pos := mt present.mpr d
      rw [ite_eq_right d,max_eq_left (by linarith)]
      linarith [h w0]
    refine ⟨0,empty K,?_⟩
    rw [zero_map]
    funext v
    exact le_antisymm (h v) (le_of_not_gt (fun k => u ⟨v,present.mpr k⟩))

theorem generate (x : ↥(carrier K)) :
    ∃ p∈Flags.simplex (graph K), bary K p=x.val := by
  obtain ⟨p,t,r⟩ := build (K:=K) x.2.2.2 _ x.val x.2.1 (Subset.refl _) (Nat.lt_succ_self _)
  exact ⟨p,mass_one t (by rw [r];exact x.2.2.1),r⟩

end
end KnotRoundTrip.Next.Subdivision
