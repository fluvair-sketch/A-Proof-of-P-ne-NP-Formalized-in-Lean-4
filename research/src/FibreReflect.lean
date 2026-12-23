import FibreOrient

/-! Coordinate complement is a genuine homeomorphism on the
untruncated spaces. It fixes the unsigned variable indices. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Fibre
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (family start)
open Overall.Cap (stamp paint continuous_paint lift_corner)
open TapeCuts (skip)
open Chambers (vertex trim)
open Chambers.Geo (Space cube corner line between draw pick round along agree)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {b : Bool} {d : Slot} {a u v : TotalAssignment} {z w : Bits} {i j n : ℕ}
  {p q r : Space} {U V : Set ℕ} {φ : CNF}

variable {A B : TotalAssignment → Prop} {X : Type} [TopologicalSpace X] {F : X → Space}
open Seam (travel)

namespace Top
variable {x y w : Lit} {d e : Bool} {k : ℕ}

def mirror (a : TotalAssignment) (p : Space) : Space :=
  fun i => if a i then p i else 1-p i
theorem mirror_c (a : TotalAssignment) : Continuous (mirror a) := by
  apply continuous_pi
  intro i
  unfold mirror
  split
  · exact continuous_apply _
  exact continuous_const.sub (continuous_apply _)
theorem mirror_twice (a : TotalAssignment) (p : Space) : mirror a (mirror a p)=p := by
  funext i;simp only [mirror];split
  · rfl
  ring
theorem flip_twice (a u : TotalAssignment) : flip a (flip a u)=u := by
  funext i;simp [flip];split <;> simp_all
theorem bound_flip (a : TotalAssignment) (h : Chambers.Geo.unit p) :
    Chambers.Geo.unit (mirror a p) := by
  intro i
  unfold mirror;split
  · exact h i
  obtain ⟨x,y⟩ := h i
  exact ⟨by linarith,by linarith⟩
theorem corners (a : TotalAssignment) (t : corner p u) : corner (mirror a p) (flip a u) := by
  intro i
  unfold mirror flip
  split
  · exact t i
  exact ⟨fun g => by rw [(t i).2 (by linarith)];rfl,
    fun g => by rw [(t i).1 (by linarith)];rfl⟩

theorem back_flip (h : p∈answers (prepare a φ)) : mirror a p∈answers φ := by
  refine ⟨bound_flip _ h.1,fun u k => ?_⟩
  have t := corners a k
  rw [mirror_twice] at t
  have v := h.2 _ t
  change CNF.evalTotal (flip a u) (prepare a φ)=true at v
  rw [changed_formula,flip_twice] at v
  exact v
theorem continued (a : TotalAssignment) (h : p∈answers φ) : mirror a p∈answers (prepare a φ) := by
  refine ⟨bound_flip _ h.1,fun u k => ?_⟩
  change CNF.evalTotal u (prepare a φ)=true
  rw [changed_formula]
  have u₀ := corners a k
  rw [mirror_twice] at u₀
  exact h.2 _ u₀

def corresponding (a : TotalAssignment) (φ : CNF) :
    ↥(answers (prepare a φ)) ≃ₜ ↥(answers φ) where
  toFun x := ⟨_,back_flip x.2⟩
  invFun y := ⟨_,continued a y.2⟩
  left_inv x := Subtype.ext (mirror_twice _ _)
  right_inv x := Subtype.ext (mirror_twice _ _)
  continuous_toFun := ((mirror_c a).comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((mirror_c a).comp continuous_subtype_val).subtype_mk _
def tickets (a : TotalAssignment) (φ : CNF) : ↥(cube (prepare a φ)) ≃ₕ ↥(cube φ) :=
  ((compact _).symm.trans (corresponding a φ).toHomotopyEquiv).trans (compact φ)

end Top

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
