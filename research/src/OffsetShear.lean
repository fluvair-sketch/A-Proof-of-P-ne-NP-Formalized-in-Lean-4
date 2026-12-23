import OffsetSingle

/-! The actual high-switch code has a particularly simple ambient
extension. It is a one-parameter group of shears, with the visible
coordinates switchAt. Inside the legal complex its restriction
has exactly two levels. -/
namespace KnotRoundTrip.Next.Offset
open Complexity Complexity.SAT
open Chambers.Geo (Space unit corner cube line along)
open Flags (clamp)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {S T : Set Space} {r s p q x y z : Space} {i j : ℕ} {φ : CNF}
open BarrierRoundTrip
open Spot (flat fiber form plain proj toggle idx)
open Chambers.Geo (draw)
open BarrierRoundTrip.Stars (W)
variable {u : W} {d : Bool} {a : TotalAssignment} {t : ℝ}

def shear (d : Bool) (t : ℝ) (p : Space) : Space :=
  fun i => if i=idx d then p i+t*p 2 else p i
theorem other (d : Bool) : 2≠idx d := (Spot.location d).ne'
theorem switchAt (d : Bool) (t : ℝ) (p : Space) : shear d t p 2=p 2 :=
  ite_eq_right (other d)
theorem copy (d : Bool) (t : ℝ) (p : Space) :
    shear d t p (idx d)=p (idx d)+t*p 2 := ite_eq_left rfl
theorem c_shear (d : Bool) : Continuous (fun v : ℝ×Space => shear d v.1 v.2) := by
  apply continuous_pi;intro i
  unfold shear
  split
  · exact ((continuous_apply i).comp continuous_snd).add
      (continuous_fst.mul ((continuous_apply 2).comp continuous_snd))
  exact (continuous_apply i).comp continuous_snd
theorem fixed_c (d : Bool) (t : ℝ) : Continuous (shear d t) :=
  (c_shear _).comp (continuous_const.prodMk continuous_id)
theorem neutral (d : Bool) : shear d 0=id := by funext p i;simp [shear]
theorem compose_shear (d : Bool) (t v : ℝ) (p : Space) :
    shear d t (shear d v p)=shear d (t+v) p := by
  funext i
  by_cases h : i=idx d
  · subst i;rw [copy,copy,switchAt,copy];ring
  simp only [shear,ite_eq_right h]
def ambient (d : Bool) (t : ℝ) : Space ≃ₜ Space where
  toFun := shear d t
  invFun := shear d (-t)
  left_inv p := by rw [compose_shear,neg_add_cancel,neutral];rfl
  right_inv p := by rw [compose_shear,add_neg_cancel,neutral];rfl
  continuous_toFun := fixed_c _ _
  continuous_invFun := fixed_c _ _
theorem observe (d : Bool) (t : ℝ) (u : W) (p : Space) :
    proj u (shear d t p)=proj u p := by
  funext i
  have l := Spot.location d
  have h := Spot.spacer u
  rw [proj,proj,shear,ite_eq_right (by omega : i+Spot.cut u≠idx d)]

theorem blank (h : Chambers.vertex (plain u) a) (d : Bool) : a (idx d)=false := by
  have v := h.2
  rw [plain,Pinned.eval_append,Bool.and_eq_true,Spot.front] at v
  cases d;exact v.1.2;exact v.1.1
theorem zero_at (h : p∈cube (plain u)) (d : Bool) : p (idx d)=0 := by
  have t := blank (h.2 _ (Flags.corner_of p (fun _ => True))) d
  simpa [Flags.co] using t

theorem twin_bit (h : Chambers.vertex (form d u) a) : a (idx d)=a 2 := by
  have f := blank ((Spot.swap_vertices _ _ _).mpr h) d
  rw [toggle,ite_eq_left rfl] at f
  revert f
  generalize a (idx d)=b
  generalize a 2=c
  decide +revert

theorem agrees (h : p∈cube (form d u)) : p (idx d)=p 2 := by
  rcases Spot.discrete h with l|l
  · have e := twin_bit (h.2 _ (Flags.corner_of p (fun _ => True)))
    have m := ((Flags.corner_of p (fun _ => True)) 2).1 l
    rw [m] at e
    simpa [Flags.co,l] using e
  have e := twin_bit (h.2 _ (Flags.corner_of p (fun _ => False)))
  have m := ((Flags.corner_of p (fun _ => False)) 2).2 l
  rw [m] at e
  simpa [Flags.co,l] using e

theorem bit_action (d : Bool) (h : Chambers.vertex (plain u) a) :
    shear d 1 (draw a)=draw (toggle d a) := by
  funext i
  by_cases e : i=idx d
  · subst i
    simp [copy,draw,toggle,blank h d]
  simp [shear,toggle,draw,e]
theorem gentle (v : 0≤t ∧ t≤1) (h : p∈cube (plain u)) (d : Bool) : unit (shear d t p) := by
  intro i
  by_cases e : i=idx d
  · subst i
    rw [copy,zero_at h,zero_add]
    exact ⟨mul_nonneg v.1 (h.1 _).1,(mul_le_of_le_one_right v.1 (h.1 _).2).trans v.2⟩
  rw [shear,ite_eq_right e];exact h.1 _
end
end KnotRoundTrip.Next.Offset
