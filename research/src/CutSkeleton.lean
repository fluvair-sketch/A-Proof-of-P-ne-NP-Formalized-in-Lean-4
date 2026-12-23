import MStandard

/-!
Remove every symbol forced by a previous crossing transcript. The
remaining symbols are precisely steps where some competing diagonal
history becomes impossible. No marker, times, deletion mask, or
other scheduling data are emitted. An initially prefix-free family
remains prefix-free after this deletion.
-/
namespace Elevator.Horizontal
open KnotRoundTrip.Next.Inside
open scoped Classical
noncomputable section
variable {A : Type} {s : ℕ}

abbrev Trace (s : ℕ) := List (Fin s)
def forkAt (f : A → Trace s) (p : Trace s) :=
  ∃ x y : A, ∃ a b : Fin s, a≠b ∧ p++[a] <+: f x ∧ p++[b] <+: f y

def prune (f : A → Trace s) (p : Trace s) : Trace s → Trace s
  | [] => []
  | a::t => if forkAt f p then a::prune f (p++[a]) t else prune f (p++[a]) t

def reduced (f : A → Trace s) (x : A) := prune f [] (f x)
def useful (f : A → Trace s) (p : Trace s) := (prune f [] p).length

theorem short (f : A → Trace s) (p r : Trace s) : (prune f p r).length ≤ r.length := by
  induction r generalizing p with
  | nil => exact le_rfl
  | cons b r ih =>
    have := ih (p++[b])
    rw [prune,List.length_cons]
    split
    · rw [List.length_cons];omega
    · omega

theorem app (f : A → Trace s) (p u v : Trace s) :
    prune f p (u++v)=prune f p u ++ prune f (p++u) v := by
  induction u generalizing p with
  | nil => simp [prune]
  | cons a u ih =>
    rw [List.cons_append,prune,prune,ih,List.append_assoc p]
    split <;> rfl

theorem payment (f : A → Trace s) (p : Trace s) (b : Fin s) :
    useful f (p++[b])=useful f p + (if forkAt f p then 1 else 0) := by
  rw [useful,app,List.length_append,List.nil_append,prune,prune]
  split <;> rfl

theorem reflects (f : A → Trace s) (sep : Coding.independent f)
    (x y : A) (p u v : Trace s) (a : p++u=f x) (b : p++v=f y)
    (h : prune f p u <+: prune f p v) : x=y := by
  induction u generalizing p v with
  | nil =>
    rw [List.append_nil] at a
    exact sep _ _ ⟨v,by rw [← a,b]⟩
  | cons i u ih =>
    cases v with
    | nil =>
      rw [List.append_nil] at b
      exact (sep _ _ ⟨i::u,by rw [← b,a]⟩).symm
    | cons j v =>
      have left : p++[i]++u=f x := by rw [List.append_assoc];exact a
      have right : p++[j]++v=f y := by rw [List.append_assoc];exact b
      rw [prune,prune] at h
      by_cases e : i=j
      · subst j
        apply ih (p++[i]) v left right
        by_cases cut : forkAt f p
        · rw [ite_eq_left cut,ite_eq_left cut,List.cons_prefix_cons] at h
          exact h.2
        · rw [ite_eq_right cut,ite_eq_right cut] at h;exact h
      · have cut : forkAt f p := ⟨x,y,i,j,e,⟨_,left⟩,⟨_,right⟩⟩
        rw [ite_eq_left cut,ite_eq_left cut,List.cons_prefix_cons] at h
        exact (e h.1).elim

theorem irreducible (f : A → Trace s) (sep : Coding.independent f) :
    Coding.independent (reduced f) :=
  fun x y h => reflects f sep x y [] (f x) (f y) rfl rfl h

theorem removes (f : A → Trace s) (sep : Coding.independent f)
    (p : Trace s) (a : Fin s) (x : A) (active : p++[a] <+: f x) :
    forkAt f p ↔ ∃ y, p <+: f y ∧ ¬p++[a] <+: f y := by
  constructor
  · rintro ⟨u,v,b,c,d,h,t⟩
    have elim (y : A) (k : Fin s) (ne : a≠k) (q : p++[k] <+: f y) :
        p <+: f y ∧ ¬p++[a] <+: f y := by
      refine ⟨(List.prefix_append _ _).trans q,fun w => ?_⟩
      rcases List.prefix_or_prefix_of_prefix w q with z|z
      · rw [List.prefix_append_right_inj,List.cons_prefix_cons] at z
        exact ne z.1
      · rw [List.prefix_append_right_inj,List.cons_prefix_cons] at z
        exact ne z.1.symm
    by_cases e : a=b
    · exact ⟨v,elim v c (e.symm ▸ d) t⟩
    · exact ⟨u,elim u b e h⟩
  · rintro ⟨y,⟨u,prefixY⟩,no⟩
    cases u with
    | nil =>
      rw [List.append_nil] at prefixY
      have short : f y <+: f x := prefixY ▸ ((List.prefix_append _ _).trans active)
      exact (no ((sep _ _ short).symm ▸ active)).elim
    | cons b u =>
      have next : p++[b] <+: f y := ⟨u,by rw [List.append_assoc];exact prefixY⟩
      exact ⟨x,y,a,b,fun e => no (e.symm ▸ next),active,next⟩

theorem must_branch [Nontrivial A] (f : A → Trace s)
    (h : Coding.independent f) (x : A) : 1≤useful f (f x) := by
  obtain ⟨y,ne⟩ := exists_ne x
  have sep := irreducible _ h
  have nn : reduced f x≠[] := fun e =>
    ne (sep _ y (by rw [e];exact List.nil_prefix)).symm
  exact List.length_pos_iff.mpr nn

end
end Elevator.Horizontal
#print axioms Elevator.Horizontal.irreducible
#print axioms Elevator.Horizontal.removes
#print axioms Elevator.Horizontal.must_branch
