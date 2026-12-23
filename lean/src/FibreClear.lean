import FibreFront
import FibreRails

/-! No genuine input or output bit is changed by the auxiliary
sweeps. When the two enables are not both high they leave a
fixed tail, independently of all choices of internal witnesses. -/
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

def base (z : Bits) := start (Overall.Expand.challenge z)
theorem six (z : Bits) : 6≤base z := le_max_left _ _
def lamp (z : Bits) (b : Bool) : Set ℕ :=
  {j | ∃ i∈rail (base z) b, j=i+4+Overall.N z}
def ink (d : Slot) : TotalAssignment := fun _ => !(beta d)
def quiet (z : Bits) (d : Slot) (u : TotalAssignment) := ok z d u ∧ normalized z d u
def middle (z : Bits) (d : Slot) (u : TotalAssignment) :=
  quiet z d u ∧ assigned (base z) (beta d) (panel z u)
def settled (z : Bits) (d : Slot) (u : TotalAssignment) :=
  quiet z d u ∧ ∀ i≥base z, panel z u i=(!(beta d))

theorem skip_old (p : V⊆lamp z b) (h : j≤9+Overall.N z) :
    stamp V a u j=u j := by
  apply ite_eq_right
  intro d
  obtain ⟨i,t,e⟩ := p d
  have v := early t;have l := six z;omega

theorem previous_data (p : V⊆lamp z b) (h : j≤8) :
    data z (stamp V a u) j=data z u j :=
  skip_old p (show j+1+Overall.N z≤9+Overall.N z by omega)
theorem preserve_header (h : quiet z d u) (p : V⊆lamp z b)
    (c : test z (stamp V a u)) : quiet z d (stamp V a u) := by
  obtain ⟨k,f⟩ := h
  obtain ⟨y,l,s,_⟩ := state.mp k
  have v (i) (q : i≤8) := previous_data (a:=a) (u:=u) (j:=i) p q
  refine ⟨state.mpr ⟨Overall.transfer y (fun i w => skip_old p (by omega)),
    ⟨(skip_old p (show Overall.N z≤9+Overall.N z by omega)).trans l.1,?_⟩,?_,c⟩,?_⟩
  · rw [Gate.marks,v 7 (by decide),v 8 (by decide),v 3 (by decide),v 0 (by decide),
      v 1 (by decide),v 4 (by decide)]
    exact l.2
  · rw [sets,v 6 (by decide),v 2 (by decide),v 5 (by decide)]
    exact s
  rw [normalized,marked,v 2 (by decide),v 5 (by decide),v 6 (by decide)]
  exact f

variable {r : Bool}
theorem activate (p : V⊆lamp z (order (beta d) r)) :
    changeAt (base z) (beta d) r (panel z u) (panel z (stamp V (ink d) u)) := by
  intro i
  by_cases k : i+4+Overall.N z∈V
  · obtain ⟨j,e,v⟩ := p k
    have a : i=j := by omega
    exact Or.inr ⟨a.symm ▸ e,ite_eq_left k⟩
  exact .inl (ite_eq_right k)
theorem next (e : d≠peak) (h : quiet z d u) (p : V⊆lamp z (order (beta d) r))
    (y : r=true → assigned (base z) (beta d) (panel z u)) :
    quiet z d (stamp V (ink d) u) := by
  obtain ⟨q,k,a,t⟩ := state.mp h.1
  have v : off (beta d) (panel z u) := by
    rcases single a.1 e with b|b
    · unfold off
      split
      · exact h.2.2.2.trans b
      next g => exact h.2.2.1.trans (Bool.eq_false_iff.mpr g)
    rw [off,b]
    exact h.2.2.1.trans b
  exact preserve_header h p (progress (Overall.Expand.typed z) (six z)
    (Overall.Cap.large _) t v (activate p) y)

theorem first_round (e : d≠peak) (h : quiet z d u) :
    middle z d (stamp (lamp z (beta d)) (ink d) u) := by
  refine ⟨next (r:=false) e h (Set.Subset.refl _) (by simp),?_⟩
  intro i g
  exact ite_eq_left (show i+4+Overall.N z∈lamp z (beta d) from ⟨i,g,rfl⟩)
theorem second_round (e : d≠peak) (h : middle z d u) :
    settled z d (stamp (lamp z (!(beta d))) (ink d) u) := by
  have l : lamp z (!(beta d))⊆lamp z (order (beta d) true) := Set.Subset.refl _
  refine ⟨next e h.1 l (fun _ => h.2),fun i g => ?_⟩
  rcases cover g (beta d) with a|a
  · rcases activate (r:=true) (d:=d) (u:=u) l i with b|b
    · exact b.trans (h.2 i a)
    exact b.2
  exact ite_eq_left (show i+4+Overall.N z∈lamp z (!(beta d)) from ⟨i,a,rfl⟩)

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
