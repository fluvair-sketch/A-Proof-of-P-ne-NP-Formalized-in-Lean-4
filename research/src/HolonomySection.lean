import HolonomyTransport

/-! A common fixed row for all based triangles yields one complete source witness. Full triviality reconstructs four global rows, and global rows construct a trivial transport. These constructions preserve the original positions. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet.Holonomy
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {F : Family} {U V : Window} {s : Four}
def baseWindow : Window := (0,0,0)
theorem always (z : W) : fits z baseWindow := by simp [fits,marks,baseWindow]
def diagonal (i : ℕ) : Window := (i,i,i)
def restore (C : Connection z F) (U : Window) (s : Four) : TotalAssignment :=
  fun i => F (diagonal i) (C.along U (diagonal i) s) i

theorem consistent {C : Connection z F} (f : fixed C U s) (v : fits z V) (e : i∈marks V) :
    F V (C.along U V s) i=restore C U s i := by
  have a : fits z (diagonal i) := by
    intro k h
    have b : k=i := by simpa [diagonal,marks] using h
    rw [b];exact v _ e
  have h := C.valid _ _ v a (C.along U V s) i (Finset.mem_inter.mpr ⟨e,by simp [diagonal,marks]⟩)
  rw [(fixed_iff C).mp f V (diagonal i) v a] at h
  exact h.symm
theorem witness {C : Connection z F} (f : fixed C U s) : supported z F (restore C U s) :=
  fun V h => ⟨_,fun _ k => consistent f h k⟩
theorem materialize (l : Local z F) {C : Connection z F} (f : fixed C U s) :
    AnyTicket.ok z (restore C U s) := all_clauses l (witness f)
theorem trivializes {C : Connection z F} (f : flat C U) : glues z F (restore C U) :=
  fun V h => ⟨C.along U V,fun s _ m => consistent (f s) h m⟩

theorem arranged {R : Sheets} (g : glues z F R) :
    ∃ C : Connection z F, ∀ U, flat C U := by
  have e (u : Window) : ∃ m : Perm, fits z u → ∀ s, ∀ i∈marks u, F u (m s) i=R s i := by
    by_cases p : fits z u
    · obtain ⟨m,r⟩ := g u p
      exact ⟨m,fun _ => r⟩
    exact ⟨Equiv.refl _,fun b => (p b).elim⟩
  choose m h using e
  let C : Connection z F := {
    along := fun u v => (m u).symm.trans (m v)
    valid := by
      intro u v a b i j t
      obtain ⟨x,y⟩ := Finset.mem_inter.mp t
      rw [Equiv.trans_apply,h _ b _ _ y,←h _ a _ _ x,Equiv.apply_symm_apply]
    self := fun u => by ext;simp
    inverse := fun u v => by ext;simp }
  refine ⟨C,fun U i V W _ _ => ?_⟩
  simp [loop,C]

theorem exact_flat (U : Window) :
    (∃ C : Connection z F, flat C U) ↔ ∃ R, glues z F R := by
  refine ⟨fun ⟨C,t⟩ => ⟨_,trivializes t⟩,fun ⟨_,g⟩ => ?_⟩
  obtain ⟨C,h⟩ := arranged g
  exact ⟨_,h U⟩

theorem moved (C : Connection z F) (h : ¬fixed C U s) :
    ∃ V W, fits z V ∧ fits z W ∧ V≠U ∧ W≠U ∧ V≠W ∧ loop C U V W s≠s := by
  unfold fixed at h
  push Not at h
  obtain ⟨v,w,a,b,t⟩ := h
  refine ⟨v,w,a,b,?_,?_,?_,t⟩
  · rintro rfl; apply t
    simp only [loop,Equiv.trans_apply,C.self,Equiv.refl_apply,←C.inverse v w,
      Equiv.symm_apply_apply]
  · rintro rfl; apply t
    simp only [loop,Equiv.trans_apply,C.self,Equiv.refl_apply,←C.inverse w v,
      Equiv.symm_apply_apply]
  rintro rfl;apply t
  simp only [loop,Equiv.trans_apply,C.self,Equiv.refl_apply,←C.inverse U v,
    Equiv.symm_apply_apply]

end
end KnotRoundTrip.Next.AnyTicket.Quartet.Holonomy
