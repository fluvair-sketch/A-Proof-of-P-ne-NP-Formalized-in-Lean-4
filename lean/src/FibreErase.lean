import FibreType

/-! Delete the tautological clauses before the leaf construction.
Deletion preserves every Boolean solution; it is necessary because
splitting a complementary pair can change a cubical edge. -/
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

def compatible (c : Clause) :=
  ∀ l∈c, ∀ h∈c, Lit.var l=Lit.var h → l.sign=h.sign
def clean (φ : CNF) : CNF := φ.filter fun c => decide (compatible c)
def answers (φ : CNF) := space (fun u => CNF.evalTotal u φ=true)
theorem typed (h : φ.Is3CNF) : (clean φ).Is3CNF :=
  fun c v => h c (List.mem_filter.mp v).1

theorem taut {c : Clause} (k : ¬compatible c) (a : TotalAssignment) :
    Clause.evalTotal a c=true := by
  unfold compatible at k;push Not at k
  obtain ⟨l,e,h,g,v,b⟩ := k
  apply List.any_eq_true.mpr
  by_cases t : a l.var=l.sign
  · exact ⟨l,e,beq_iff_eq.mpr t⟩
  have d : a h.var=h.sign := by
    rw [←v]
    exact (by decide : ∀ c x y : Bool, x≠y → c≠x → c=y) _ _ _ b t
  exact ⟨h,g,beq_iff_eq.mpr d⟩

theorem erase (φ : CNF) (u : TotalAssignment) :
    CNF.evalTotal u (clean φ)=true ↔ CNF.evalTotal u φ=true := by
  simp only [CNF.evalTotal,List.all_eq_true,clean,List.mem_filter,decide_eq_true_iff]
  exact ⟨fun f c t => if h : compatible c then f c ⟨t,h⟩ else taut h _,
    fun f c t => f c t.1⟩

theorem three_hits (x y w : Lit) (p : Space) (h : compatible [x,y,w]) :
    (∀ a, corner p a → Clause.evalTotal a [x,y,w]=true) ↔ on p x ∨ on p y ∨ on p w := by
  simp only [Clause.evalTotal,Lit.evalTotal,List.any_cons,List.any_nil,Bool.or_eq_true,beq_iff_eq,
    Bool.false_eq_true,or_false]
  exact three (h x (by simp) y (by simp)) (h x (by simp) w (by simp)) (h y (by simp) w (by simp))
theorem ordinary (h : φ.Is3CNF) : direct (clean φ)=answers φ := by
  ext p
  constructor
  · rintro ⟨k,f⟩
    refine ⟨k,fun a g => (erase φ a).mp ?_⟩
    rw [CNF.evalTotal,List.all_eq_true]
    intro c v
    obtain ⟨i,t⟩ := List.mem_iff_getElem?.mp v
    obtain ⟨x,y,w,rfl⟩ := List.length_eq_three.mp (typed h c v)
    have z := of_decide_eq_true (List.mem_filter.mp v).2
    exact (three_hits _ _ _ _ z).mpr (f i x y w t) _ g
  rintro ⟨k,f⟩
  refine ⟨k,fun i x y w y₀ => ?_⟩
  have b := List.mem_of_getElem? y₀
  have c := of_decide_eq_true (List.mem_filter.mp b).2
  exact (three_hits _ _ _ _ c).mp (fun a t => List.all_eq_true.mp
    ((erase _ _).mpr (f a t)) _ b)

end Top

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
