import FlagBlend

/-! Move the auxiliary coordinates down to the componentwise
minimum, one after the other. A later coordinate cannot move until
its predecessor has finished. This matters on the cubical faces:
the real constraint is a disjunction of exact equalities. -/
namespace KnotRoundTrip.Next.Flags
open Chambers.Geo (Space)
open unitInterval
open scoped Classical
noncomputable section
variable {G : Graph} {u v x y : Space} {i j k : ℕ}

def progress (G : Graph) (t : I) (i : ℕ) := clamp ((G.size:ℝ)*t-i)
def drain (G : Graph) (t : I) (u v : Space) : Space :=
  fun i => blend (progress G t i) (u i) (min (u i) (v i))

theorem drain_c {T : Type*} [TopologicalSpace T] {s : T → I} {a b : T → Space}
    (G : Graph) (h : Continuous s) (c : Continuous a) (d : Continuous b) :
    Continuous (fun t => drain G (s t) (a t) (b t)) :=
  continuous_pi fun i => blend_c (clip.comp
    ((continuous_const.mul (continuous_subtype_val.comp h)).sub continuous_const))
    ((continuous_apply i).comp c) (((continuous_apply i).comp c).min ((continuous_apply i).comp d))

variable {t : I}

theorem early (u v : Space) (h : progress G t i=0) : drain G t u v i=u i := by
  simp [drain,h,blend]
theorem late (u v : Space) (h : progress G t i=1) :
    drain G t u v i=min (u i) (v i) := by simp [drain,h,blend]

theorem zeroed (a : u i=0) (b : 0≤v i) (G : Graph) (t : I) :
    drain G t u v i=0 := by
  rw [drain,a,min_eq_left b,blend_fixed]

theorem first (G : Graph) (u v : Space) : drain G 0 u v=u := by
  funext i
  apply early
  exact start (by simp)
theorem last (p : fits G u) (q : fits G v) :
    drain G 1 u v=fun i => min (u i) (v i) := by
  funext i
  by_cases h : i<G.size
  · apply late
    apply stop
    simp only [show ((1:I):ℝ)=1 from rfl,mul_one]
    have a : (i:ℝ)+1≤G.size := by exact_mod_cast h
    linarith
  rw [zeroed (p.2 _ (le_of_not_gt h)) (q.1 i).1,p.2 _ (le_of_not_gt h),
    q.2 _ (le_of_not_gt h),min_self]
theorem fixed_at (h : u i=v i) (G : Graph) (t : I) :
    drain G t u v i=u i := by rw [drain,←h,min_self,blend_fixed]

theorem advance (p : slack G x u) (q : slack G x v) (t : I) :
    slack G x (drain G t u v) := by
  refine ⟨⟨fun i => blend_good (bounded _) (p.1.1 i)
    ⟨le_min (p.1.1 i).1 (q.1.1 i).1, (min_le_left _ _).trans (p.1.1 i).2⟩,
    fun _ h => zeroed (p.1.2 _ h) (q.1.1 _).1 G t⟩,?_⟩
  intro i h
  have a := p.2 i h
  have b := q.2 i h
  rcases a with m|m|m
  · exact .inl (zeroed m (q.1.1 _).1 G t)
  · exact .inr (.inl m)
  rcases b with f|f|f
  · rcases le_total 1 ((G.size:ℝ)*t-i) with r|r
    · left;rw [late u v (stop r),f,min_eq_right (p.1.1 i).1]
    have s : progress G t (i+1)=0 := start (by push_cast;linarith)
    exact .inr (.inr ((early u v s).trans m))
  · exact .inr (.inl f)
  exact .inr (.inr ((fixed_at (m.trans f.symm) G t).trans m))

theorem high_move (p : (x,u)∈high G) (q : (x,v)∈high G) (t : I) :
    (x,drain G t u v)∈high G := by
  have a : u 0=1 := p.2
  have b : v 0=1 := q.2
  exact ⟨⟨p.1.1,advance p.1.2 q.1.2 t⟩,(fixed_at (a.trans b.symm) G t).trans a⟩

theorem down (h : slack G x u) (t : I) : slack G x (drain G t u 0) :=
  advance h ⟨(base_low G).2.1,fun _ _ => .inl rfl⟩ t

theorem done (h : fits G u) : drain G 1 u 0=0 := by
  rw [last h (base_low G).2.1]
  exact funext fun i => min_eq_right (h.1 i).1

end
end KnotRoundTrip.Next.Flags
