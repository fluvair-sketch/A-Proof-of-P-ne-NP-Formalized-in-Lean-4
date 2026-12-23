import FlagDrain

/-! With the OR switch down, the remaining allowed supports form
a cone. Contract to the distinguished singleton without moving it:
first empty all other positions, then raise coordinate zero. -/
namespace KnotRoundTrip.Next.Flags
open Chambers.Geo (Space)
open unitInterval
open scoped Classical
noncomputable section
variable {G : Graph} {u v x y : Space} {i j k : ℕ}

def bend (t : I) (x : Space) : Space := fun i =>
  if i=0 then blend (clamp (2*(t:ℝ)-1)) (x 0) 1 else blend (clamp (2*(t:ℝ))) (x i) 0

theorem bend_c {T : Type*} [TopologicalSpace T] {s : T → I} {u : T → Space}
    (t : Continuous s) (h : Continuous u) : Continuous (fun y => bend (s y) (u y)) := by
  apply continuous_pi
  intro i
  have a : Continuous (fun y => (2:ℝ)*s y) := continuous_const.mul (continuous_subtype_val.comp t)
  by_cases e : i=0
  · simp only [bend,ite_eq_left e]
    exact blend_c (clip.comp (a.sub continuous_const)) ((continuous_apply 0).comp h) continuous_const
  simp only [bend,ite_eq_right e]
  exact blend_c (clip.comp a) ((continuous_apply i).comp h) continuous_const

theorem still (t : I) : bend t base=base := by
  funext i
  by_cases h : i=0
  · subst i;exact blend_fixed _ 1
  simp only [bend,base,ite_eq_right h,blend_fixed]

theorem bend_start (x : Space) : bend 0 x=x := by
  funext i
  by_cases h : i=0
  · subst i;norm_num [bend,clamp,blend]
  norm_num [bend,h,clamp,blend]

theorem bend_end (x : Space) : bend 1 x=base := by
  funext i
  by_cases h : i=0 <;> norm_num [bend,h,base,clamp,blend]

theorem neutral (p : face G x) : (x,0)∈model G :=
  ⟨p,(base_low G).2.1,fun _ _ => .inl rfl⟩

theorem cone (p : face G x) (t : I) : face G (bend t x) := by
  have off (i) (j : i≠0) (u : x i=0) : bend t x i=0 := by
    rw [bend,ite_eq_right j,u,blend_fixed]
  refine ⟨⟨fun i => ?_,fun i h => off _ (by have := G.pos;omega) (p.1.2 _ h)⟩,?_⟩
  · rw [bend];split
    · exact blend_good (bounded _) (p.1.1 _) ⟨zero_le_one,le_rfl⟩
    exact blend_good (bounded _) (p.1.1 _) ⟨le_rfl,zero_le_one⟩
  intro i l j m e
  rcases le_total (2*(t:ℝ)) 1 with a|a
  · have z (k : ℕ) (h : x k=0) : bend t x k=0 := by
      by_cases c : k=0
      · subst k
        simp [bend,h,start (show 2*(t:ℝ)-1≤0 by linarith),blend]
      exact off _ c h
    exact (p.2 i l j m e).imp (z _) (z _)
  have z (k) (h : k≠0) : bend t x k=0 := by simp [bend,h,stop a,blend]
  by_cases u : i=0
  · exact .inr (z _ (by intro c;rw [u,c,G.loop] at e;contradiction))
  exact .inl (z _ u)

end
end KnotRoundTrip.Next.Flags
