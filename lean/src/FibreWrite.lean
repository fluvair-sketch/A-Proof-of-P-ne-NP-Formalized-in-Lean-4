import FibreGrade

/-! A continuous section after saturation. Positions before
the input and after the last split obey the same physical offsets
as the serialized two-mode board. -/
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

def idBits : TotalAssignment := fun i => decide (2≤ i)
def initRow (z : Bits) := join z (Overall.best z) false idBits
def pivot (z : Bits) := 4+Overall.N z
def fill (z : Bits) (p : Space) : Space := fun i =>
  if i<addr z 6 then draw (initRow z) i
  else if i<addr z (base z) then fit (p (i-addr z 6))
  else gate (task z) p (i-addr z (base z))

theorem fill_c (z : Bits) : Continuous (fill z) := by
  apply continuous_pi
  intro i
  by_cases h : i<addr z 6
  · simp only [fill,ite_eq_left h];exact continuous_const
  by_cases g : i<addr z (base z)
  · simp only [fill,ite_eq_right h,ite_eq_left g];exact fit_c.comp (continuous_apply _)
  simp only [fill,ite_eq_right h,ite_eq_right g];exact gate_c _ _
theorem valid (z : Bits) (p : Space) : Chambers.Geo.unit (fill z p) := by
  intro i
  unfold fill;split
  · unfold draw;split <;> simp
  split
  · exact Flags.bounded _
  exact bound _ _ _

theorem anchored_fill (g : Overall.clean z) (p : Space) : anchored z (fill z p) := by
  intro a h
  have f (i) (e : i<addr z 6) : a i=initRow z i := agree h _ (ite_eq_left e)
  have l (i) (e : i≤8) : data z a i=idBits i :=
    (f _ (show i+1+Overall.N z<addr z 6 by unfold addr;omega)).trans (Overall.Expand.joins _ _ _ (i+1))
  have b : Overall.legal z a := by
    apply Overall.transfer (Overall.highest g)
    intro i k
    rw [f i (by unfold addr;omega)]
    exact ite_eq_left k
  exact ⟨b,⟨(f _ (by unfold addr;omega)).trans (flag _ _ _ _),l 7 (by decide),l 8 (by decide),
    l 3 (by decide),l 0 (by decide),l 1 (by decide),l 4 (by decide)⟩,
    l 2 (by decide),l 5 (by decide),l 6 (by decide)⟩

theorem placed (g : x.var+6<base z) (p : Space) :
    fill z p (raw z x)=fit (p x.var) := by
  have a : ¬raw z x<addr z 6 := by unfold raw addr;omega
  have b : raw z x<addr z (base z) := by unfold raw addr;omega
  rw [fill,ite_eq_right a,ite_eq_left b,show raw z x-addr z 6=x.var by unfold raw addr;omega]
theorem side (z : Bits) (p : Space) (i : ℕ) :
    fill z p (addr z (base z)+i)=gate (task z) p i := by
  have u := six z
  rw [fill,ite_eq_right (by unfold addr;omega),ite_eq_right (by omega),Nat.add_sub_cancel_left]
theorem table (h : (task z)[i]?=some [x,y,w]) (p : Space) :
    fill z p (aux z i)=1-grade p x ∧ fill z p (aux z i+1)=grade p w := by
  rw [show aux z i=addr z (base z)+2*i by unfold aux addr;omega]
  rw [side,Nat.add_assoc,side]
  exact pair h p

end Top

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
