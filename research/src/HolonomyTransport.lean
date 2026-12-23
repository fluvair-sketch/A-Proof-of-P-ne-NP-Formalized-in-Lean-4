import HolonomyEdges

/-! Finite permutation transport on every collection of physical windows. Reversing an edge inverts its permutation. A change of local row names conjugates the triangular return at its base. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet.Holonomy
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {F : Family} {U V W' : Window} {m : Perm}
structure Connection (z : W) (F : Family) where
  along : Window → Window → Perm
  valid : ∀ u v, fits z u → fits z v → carries F u v (along u v)
  self : ∀ u, along u u=Equiv.refl _
  inverse : ∀ u v, (along u v).symm=along v u

def anyEdge (z : W) (F : Family) (u v : Window) : Perm :=
  if h : fits z u ∧ fits z v ∧ Local z F ∧ tidy F then
    Classical.choose (edge h.2.2.1 h.2.2.2 h.1 h.2.1)
  else Equiv.refl _
theorem any_ok (c : Local z F) (d : tidy F) (a : fits z U) (b : fits z V) :
    carries F U V (anyEdge z F U V) := by
  have e : fits z U ∧ fits z V ∧ Local z F ∧ tidy F := ⟨a,b,c,d⟩
  rw [anyEdge,dite_eq_left e]
  exact Classical.choose_spec (edge c d a b)
def path (z : W) (F : Family) (u v : Window) :=
  if Encodable.encode u < Encodable.encode v then anyEdge z F u v else
  if Encodable.encode v < Encodable.encode u then (anyEdge z F v u).symm else Equiv.refl _
def assemble (c : Local z F) (d : tidy F) : Connection z F where
  along := path z F
  valid u v a b := by
    unfold path
    split
    · exact any_ok c d a b
    split
    · exact opposite (any_ok c d b a)
    rename_i r t
    have k : u=v := Encodable.encode_injective (by omega)
    subst v
    exact refl F u
  self u := by simp [path]
  inverse u v := by
    unfold path
    split_ifs <;> first | rfl | omega

variable (C : Connection z F)
def loop (U V W' : Window) : Perm := ((C.along U V).trans (C.along V W')).trans (C.along W' U)
def fixed (U : Window) (i : Four) :=
  ∀ V W', fits z V → fits z W' → loop C U V W' i=i
def flat (U : Window) := ∀ i, fixed C U i

theorem fixed_iff {i : Four} :
    fixed C U i ↔ ∀ V W', fits z V → fits z W' →
      C.along V W' (C.along U V i)=C.along U W' i := by
  unfold fixed loop
  simp only [Equiv.trans_apply]
  apply forall_congr';intro v
  apply forall_congr';intro w
  apply imp_congr Iff.rfl;apply imp_congr Iff.rfl
  rw [←C.inverse U w,Equiv.symm_apply_eq]

def rename (F : Family) (p : Window → Perm) : Family := fun v i => F v (p v i)
def relabel (p : Window → Perm) : Connection z (rename F p) where
  along u v := ((p u).trans (C.along u v)).trans (p v).symm
  valid u v a b i j k := by
    simp only [rename,Equiv.trans_apply,Equiv.apply_symm_apply]
    exact C.valid u v a b _ _ k
  self u := by ext; simp [C.self]
  inverse u v := by ext; simp [C.inverse]
theorem conjugate (p : Window → Perm) (i : Four) :
    loop (relabel C p) U V W' i=(p U).symm (loop C U V W' (p U i)) := by
  simp [loop,relabel]
theorem invariant (p : Window → Perm) (i : Four) :
    fixed (relabel C p) U i ↔ fixed C U (p U i) := by
  unfold fixed
  simp only [conjugate,Equiv.symm_apply_eq]

end
end KnotRoundTrip.Next.AnyTicket.Quartet.Holonomy
