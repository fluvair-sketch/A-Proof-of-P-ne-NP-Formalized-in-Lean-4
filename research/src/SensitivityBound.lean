import SensitivityMap

/-! Worst-case expansion for every adjacent pair. Case split
on the beta bit: changing layers can only alter the second
auxiliaries; changing X0 on the free layer can move all 8n+1
forced bits at once. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Overall.Cap (stamp)
open Fibre (Slot peak ok)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R : Bits → Bits}

open Finset
variable {S T : Finset ℕ}

theorem fixed_index (b : Bool) (h : i≠N n → i≠B n → u i=v i) :
    fill n b u i=fill n b v i := by
  unfold fill;split_ifs <;> first | rfl | exact h (by assumption) (by assumption)

theorem outside (l : i∉keySet n) (d b : Bool) (a : TotalAssignment) :
    fill n b a i=fill n d a i := by
  simp only [keySet,mem_union,not_or] at l
  simp only [fill,ite_eq_right l.1,ite_eq_right l.2]
theorem cost (h : ∀ i, i∉S → u i=v i) : hamming n u v≤S.card := by
  apply card_le_card
  intro i t
  exact Classical.byContradiction (fun v => (mem_filter.mp t).2 (h i v))

theorem other (e : 0<n) (t : Chambers.near u v) (a : u (B n)=true)
    (b : v (B n)=false) (g : valid n true u) :
    hamming n (project n u) (project n v)≤8*n+1 := by
  obtain ⟨j,l⟩ := t
  have y : B n=j := by
    by_contra d
    exact Bool.false_ne_true (b.symm.trans ((l _ d).symm.trans a))
  subst j
  have h := returnable g a
  let w := set (page n) false u
  have x : value n w=value n v := by
    have z : X n 0≠N n := by rw [xloc];omega
    exact (away z).trans (l _ (by rw [xloc,B];omega))
  have k : (lastSet n).card≤8*n+1 := by rw [last_card];omega
  rw [project,project,ite_eq_left a,ite_eq_right (show ¬v (B n)=true by simp [b])]
  refine (cost (S:=lastSet n) (fun i q => ?_)).trans k
  refine (direct e h i q).symm.trans ?_
  change fill n (value n w) w i=_
  rw [x]
  exact fixed_index _ (fun r y => (away r).trans (l i y))

theorem both_low (e : 0<n) (t : Chambers.near u v) :
    hamming n (fill n (value n u) u) (fill n (value n v) v)≤8*n+1 := by
  obtain ⟨j,l⟩ := t
  by_cases f : value n u=value n v
  · refine (near (n:=n) ⟨j,fun i m => ?_⟩).trans (by omega)
    rw [f]
    exact fixed_index _ (fun _ _ => l i m)
  have k : X n 0=j := Classical.byContradiction fun q => f (l _ q)
  subst j
  have z : X n 0∈keySet n :=
    mem_union_left _ (mem_image.mpr ⟨0,mem_range.mpr (by omega),rfl⟩)
  refine (cost (S:=keySet n) (fun i q => ?_)).trans (quantity e).le
  exact (outside q _ _ _).trans (fixed_index _ (fun _ _ => l _ (fun y => q (y.symm ▸ z))))

theorem bound (e : 0<n) (t : Chambers.near u v) (g : valid n true u) (h : valid n true v) :
    hamming n (project n u) (project n v)≤8*n+1 := by
  cases x : u (B n) <;> cases y : v (B n)
  · simp only [project,x,y,Bool.false_eq_true,ite_false]
    exact both_low e t
  · have k := other e (u:=v) (v:=u) (by
      obtain ⟨j,l⟩ := t
      exact ⟨j,fun _ p => (l _ p).symm⟩) y x h
    have l : changes n (project n v) (project n u)=changes n (project n u) (project n v) := by
      ext i; simp only [changes,mem_filter]; exact and_congr_right fun _ => ne_comm
    rwa [hamming,l] at k
  · exact other e t x y g
  simp only [project,x,y,ite_true]
  obtain ⟨j,l⟩ := t
  refine (near (n:=n) ⟨j,fun i p => ?_⟩).trans (by omega)
  by_cases k : i=N n
  · subst i;rw [N,at_mode,at_mode]
  exact (away k).trans ((l _ p).trans (away k).symm)

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
