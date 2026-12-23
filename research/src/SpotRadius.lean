import SpotTwenty

/-! In the focused code a move changing the value of the switch
costs at least two changed coordinates. Two suffice: lower the switch
and its copy together. All intermediate *records* along the resulting
discrete walk are valid and their projection never changes. -/
namespace KnotRoundTrip.Next.Spot
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Chambers (vertex zero width near)
open scoped Classical
noncomputable section
variable {s : Bool} {z : W} {a b : TotalAssignment}

def stage (s : Bool) (z : W) (b a : TotalAssignment) := vertex (form s z) a ∧ project z a=b
def doubleStep (s : Bool) (a b : TotalAssignment) :=
  ∀ i : ℕ, i≠2 → i≠idx s → a i=b i
def depress (s : Bool) (a : TotalAssignment) := mute (toggle s a)

theorem change_bound (s : Bool) (a : TotalAssignment) : doubleStep s a (depress s a) := by
  intro i h u
  rw [depress,mute,Function.update_of_ne h,toggle,ite_eq_right u]

theorem drop (p : stage s z b a) :
    stage s z b (depress s a) ∧ depress s a 2=false ∧
    (a 2=true → ¬near a (depress s a)) := by
  have h := mute_ok ((swap_vertices s z a).mpr p.1)
  have t : depress s a 2=false := by rw [depress,mute];simp
  have q := swap_vertices s z (depress s a)
  rw [fixed s t] at q
  have v := q.mp h
  have e : project z (depress s a)=b := by rw [depress,same_mute,projected,p.2]
  exact ⟨⟨v,e⟩,t,fun m n => Bool.false_ne_true
    (t.symm.trans ((constant p.1 v n).symm.trans m))⟩

/-- A concrete list indexed by time 0,...,width from the section
to the lowered point. Repeated positions denote idle steps. -/
theorem path (p : stage s z b a) (t : a 2=false) :
    ∃ f : ℕ → TotalAssignment,
    f 0=write z b ∧ f (width (form s z))=a ∧
    (∀ j, stage s z b (f j)) ∧ ∀ j, near (f j) (f (j+1)) := by
  refine ⟨fun j => erase z j a,?_,?_,fun j => ⟨still p.1 t j,(same_projection z a j).trans p.2⟩,?_⟩
  · dsimp only
    rw [←p.2]
    funext i
    by_cases h : i<cut z
    · rw [low h,write,ite_eq_left h];simp [Chambers.trim]
    rw [write,ite_eq_right h]
    by_cases l : i-cut z<n z
    · rw [visible _ _ _ l,Nat.sub_add_cancel (le_of_not_gt h),erase]
      exact ite_eq_left (.inr ⟨le_of_not_gt h,by omega⟩)
    have e : ¬keep z 0 i := by unfold keep window;omega
    rw [erase,ite_eq_right e,project,Chambers.trim,ite_eq_right l]
  · funext i
    by_cases h : i<width (form s z)
    · exact ite_eq_left (.inl h)
    simp [erase,p.1.1 i (le_of_not_gt h)]
  dsimp only
  intro j
  refine ⟨j,fun i t => ?_⟩
  have e : keep z j i ↔ keep z (j+1) i := or_congr (show i<j ↔ i<j+1 by omega) Iff.rfl
  by_cases h : keep z j i
  · rw [erase,erase,ite_eq_left h,ite_eq_left (e.mp h)]
  rw [erase,erase,ite_eq_right h,ite_eq_right (mt e.mpr h)]

/-- The unlabelled physical slot and the same projected witness.
No single-bit sequence connects these two points. -/
theorem sharp (s : Bool) (e : on z) :
    ∃ a b : TotalAssignment, stage s z zero a ∧ stage s z zero b ∧
      doubleStep s a b ∧ a 2≠b 2 ∧ a (idx s)≠b (idx s) ∧
      ¬Chambers.Path (form s z) a b := by
  obtain ⟨a,p,t⟩ := (entire s z).mpr e
  have h : stage s z zero a := ⟨p,(lit p t).1⟩
  obtain ⟨w,q,_⟩ := drop h
  let b := depress s a
  have n : a 2≠b 2 := fun g => Bool.false_ne_true (q.symm.trans (g.symm.trans t))
  have pair : a (idx s)≠b (idx s) := by
    intro eq
    exact (drop h).2.2 t ⟨2,fun i r => by
      by_cases y : i=idx s
      · subst i;exact eq
      exact change_bound _ _ i r y⟩
  refine ⟨a,b,h,w,change_bound _ _,n,pair,fun way => n ?_⟩
  clear n pair
  suffices gen : ∀ u v, Chambers.Path (form s z) u v → u 2=v 2 from gen a b way
  intro u v k
  induction k with
  | step i j l => exact constant i j l
  | rev _ r => exact r.symm
  | cat _ _ r f => exact r.trans f

end
end KnotRoundTrip.Next.Spot
