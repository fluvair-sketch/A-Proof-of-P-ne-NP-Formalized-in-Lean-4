import FlagCore

/-! Linear interpolation on a prescribed face, and an enlargement
of the coordinates that preserves every zero and one. -/
namespace KnotRoundTrip.Next.Flags
open Chambers.Geo (Space)
open unitInterval
open scoped Classical
noncomputable section
variable {G : Graph} {u v x y : Space} {i j k : ℕ}

variable {a b t : ℝ}

def blend (t a b : ℝ) := (1-t)*a+t*b
theorem blend_fixed (t a : ℝ) : blend t a a=a := by unfold blend;ring
theorem blend_good (h : unit t) (p : unit a) (q : unit b) : unit (blend t a b) := by
  have r := sub_nonneg.mpr h.2
  exact ⟨add_nonneg (mul_nonneg r p.1) (mul_nonneg h.1 q.1),
    (add_le_add (mul_le_mul_of_nonneg_left p.2 r) (mul_le_mul_of_nonneg_left q.2 h.1)).trans_eq
      (blend_fixed t 1)⟩
theorem blend_c {T : Type*} [TopologicalSpace T] {t a b : T → ℝ}
    (h : Continuous t) (p : Continuous a) (q : Continuous b) :
    Continuous (fun x => blend (t x) (a x) (b x)) :=
  ((continuous_const.sub h).mul p).add (h.mul q)

def expand (x : Space) : Space := fun i => clamp (2*x i)
def stretch (x : Space) (t : I) : Space := fun i => blend t (x i) (expand x i)
theorem enlarge (v : x i=1) : expand x i=1 := by
  rw [expand,v];apply stop;norm_num
theorem moving_zero (v : x i=0) (t : I) : stretch x t i=0 := by
  rw [stretch,expand,v,start (by norm_num : (2:ℝ)*0≤0),blend_fixed]
theorem moving_one (v : x i=1) (t : I) : stretch x t i=1 := by
  rw [stretch,enlarge v,v,blend_fixed]
theorem begin_at (x : Space) : stretch x 0=x := by funext i;simp [stretch,blend]
theorem finish_at (x : Space) : stretch x 1=expand x := by funext i;simp [stretch,blend]
theorem expand_c : Continuous expand :=
  continuous_pi fun i => clip.comp (continuous_const.mul (continuous_apply i))
theorem stretch_c {T : Type*} [TopologicalSpace T] {t : T → I} {p : T → Space}
    (h : Continuous t) (c : Continuous p) : Continuous (fun x => stretch (p x) (t x)) :=
  continuous_pi fun i => blend_c (continuous_subtype_val.comp h) ((continuous_apply i).comp c)
    ((continuous_apply i).comp (expand_c.comp c))

theorem forward (u : face G x) (t : I) : face G (stretch x t) := by
  refine ⟨⟨fun i => blend_good t.2 (u.1.1 i) (bounded _),
    fun i h => moving_zero (u.1.2 _ h) t⟩,fun i p j q b => ?_⟩
  exact (u.2 i p j q b).imp (fun h => moving_zero h t) (fun h => moving_zero h t)

theorem safe (h : x∈crown G) (t : I) : stretch x t∈crown G := by
  obtain ⟨a,i,b,r⟩ := h
  exact ⟨forward a t,i,b,moving_one r t⟩

theorem stages {p : Space×Space} (h : p∈high G) (t : I) :
    (stretch p.1 t,p.2)∈high G := by
  refine ⟨⟨forward h.1.1 t,h.1.2.1,fun i v => ?_⟩,h.2⟩
  exact (h.1.2.2 i v).imp_right fun a => a.imp_left fun j => moving_one j t

end
end KnotRoundTrip.Next.Flags
