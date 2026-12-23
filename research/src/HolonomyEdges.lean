import QuartetTrade

/-! Use one actual table per observed set. Equality of one- and two-position histograms extends to permutations preserving every shared value. The normalization only removes repeated presentations of the same set. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet.Holonomy
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {F : Family} {u' v' : Window}
def representative (S : Finset ℕ) : Window :=
  if h : ∃ v : Window, marks v=S then Classical.choose h else hub
theorem same_set (u : Window) : marks (representative (marks u))=marks u := by
  have e : ∃ v : Window, marks v=marks u := ⟨u,rfl⟩
  rw [representative,dite_eq_left e]
  exact Classical.choose_spec e
def normalize (F : Family) : Family := fun v => F (representative (marks v))
def tidy (F : Family) := ∀ u v, marks u=marks v → F u=F v
theorem standard (F : Family) : tidy (normalize F) :=
  fun _ _ e => congrArg (fun S => F (representative S)) e
theorem suitable (h : fits z u') : fits z (representative (marks u')) := by
  rw [fits,same_set];exact h
theorem normalized (h : Local z F) : Local z (normalize F) := by
  refine ⟨fun u f i => (accepted_iff f).mpr ?_,?_⟩
  · have e := (accepted_iff (suitable f)).mp (h.entries _ (suitable f) i)
    rw [same_set] at e
    exact e
  intro u v a b i f j t
  exact h.common _ _ (suitable a) (suitable b) _ (by rw [same_set,same_set];exact f)
    _ (by rw [same_set,same_set];exact t)

abbrev Perm := Equiv.Perm Four
def carries (F : Family) (u v : Window) (m : Perm) :=
  ∀ s, ∀ i∈marks u ∩ marks v, F v (m s) i=F u s i
theorem refl (F : Family) (u : Window) : carries F u u (Equiv.refl _) :=
  fun _ _ _ => rfl
theorem opposite {m : Perm} (r : carries F u' v' m) : carries F v' u' m.symm := by
  intro s i g
  rw [Finset.inter_comm] at g
  exact (r _ i g).symm.trans (by rw [Equiv.apply_symm_apply])
theorem overlap (d : marks u'≠marks v') :
    (marks u' ∩ marks v').card≤2 := by
  by_contra! h
  have a : (marks u').card≤3 := Finset.card_le_three
  have b : (marks v').card≤3 := Finset.card_le_three
  have u : marks u'∩marks v'=marks u' :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have v : marks u'∩marks v'=marks v' :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact d (u.symm.trans v)

theorem edge (h : Local z F) (c : tidy F) (a : fits z u') (b : fits z v') :
    ∃ m, carries F u' v' m := by
  by_cases same : marks u'=marks v'
  · exact ⟨Equiv.refl _,fun _ _ _ => by rw [c u' v' same];rfl⟩
  let S := marks u' ∩ marks v'
  have k : S.card≤2 := overlap same
  have solve (i j) (p : i∈S) (q : j∈S) (t : ∀ x∈S, x=i ∨ x=j) : ∃ m, carries F u' v' m := by
    obtain ⟨m,r⟩ := pairing (h.common _ _ a b _ p _ q)
    refine ⟨m,fun y l e => ?_⟩
    rcases t l e with rfl|rfl
    · exact (r y).1
    exact (r y).2
  rcases (show S.card=0 ∨ S.card=1 ∨ S.card=2 by omega) with l|l|l
  · have v := Finset.card_eq_zero.mp l
    exact ⟨Equiv.refl _,fun _ i g => False.elim
      (Finset.notMem_empty i (v ▸ (show i∈S from g)))⟩
  · obtain ⟨i,u⟩ := Finset.card_eq_one.mp l
    exact solve i i (by rw [u];simp) (by rw [u];simp) (by rw [u];simp)
  obtain ⟨i,j,_,u⟩ := Finset.card_eq_two.mp l
  exact solve i j (by rw [u];simp) (by rw [u];simp) (by rw [u];simp)

end
end KnotRoundTrip.Next.AnyTicket.Quartet.Holonomy
