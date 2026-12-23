import FibreFace

/-! The exact image of the peak under projection will be the
clause-wise cubical realization. This handles even an input with
a complementary pair in one clause. -/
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

def anchored (z : Bits) (p : Space) :=
  ∀ a, corner p a → held z a
def conditions (z : Bits) (p : Space) :=
  ∀ i x y w, (task z)[i]?=some [x,y,w] → partialBlock z p i x y w

theorem character : p∈full z peak ↔ Chambers.Geo.unit p ∧ anchored z p ∧ conditions z p := by
  constructor
  · rintro ⟨u,t⟩
    refine ⟨u,fun a e => (phase.mp (t a e)).1,fun i x y w h => ?_⟩
    exact (conversion h).mp (fun a k => (phase.mp (t a k)).2 i x y w h)
  rintro ⟨u,g,f⟩
  exact ⟨u,fun a t => phase.mpr ⟨g a t,fun i x y w h => (conversion h).mpr (f i x y w h) a t⟩⟩

def on (p : Space) (x : Lit) := hits p x.var x.sign
def direct (φ : CNF) : Set Space :=
  {q | Chambers.Geo.unit q ∧
    ∀ (i : ℕ) (x y w : Lit), φ[i]?=some [x,y,w] → on q x ∨ on q y ∨ on q w}

def read (z : Bits) (p : Space) : Space := fun i => p (addr z (i+6))
theorem read_c (z : Bits) : Continuous (read z) := continuous_pi fun _ => continuous_apply _
theorem projects (h : p∈full z peak) : read z p∈direct (task z) := by
  refine ⟨fun _ => h.1 _,fun i x y w u => ?_⟩
  obtain ⟨a,b,c⟩ := (character.mp h).2.2 _ _ _ _ u
  change fact z p x ∨ fact z p y ∨ fact z p w
  by_cases e : fact z p x
  · exact .inl e
  have k := a.resolve_left e
  rw [k] at b
  rcases b with e|e|e
  · exact (one_ne_zero e).elim
  · exact .inr (.inl e)
  exact .inr (.inr (c.resolve_left (ne_of_eq_of_ne e one_ne_zero)))

theorem anchored_between (u : anchored z p) (v : anchored z q) (m : between p q r) :
    anchored z r := by
  intro a e
  have at_i (i : ℕ) : ∃ w, held z w ∧ a i=w i := by
    rcases Subdivision.inherit_bit m e i with ⟨w,t,l⟩|⟨w,t,l⟩
    · exact ⟨w,u _ t,l⟩
    exact ⟨w,v _ t,l⟩
  have pick (i : ℕ) (b : Bool) (g : ∀ x, held z x → x i=b) : a i=b := by
    obtain ⟨w,t,l⟩ := at_i i
    exact l.trans (g _ t)
  have legal : Overall.legal z a := by
    intro i t
    obtain ⟨w,g,l⟩ := at_i i
    rw [l];exact g.1 i t
  refine ⟨legal,⟨pick _ _ fun _ h => h.2.1.1,?_,?_,?_,?_,?_,?_⟩,
    pick _ _ (fun _ h => h.2.2.1),pick _ _ (fun _ h => h.2.2.2.1),pick _ _ (fun _ h => h.2.2.2.2)⟩
  · exact pick _ _ (fun _ h => h.2.1.2.1)
  · exact pick _ _ (fun _ h => h.2.1.2.2.1)
  · exact pick _ _ (fun _ h => h.2.1.2.2.2.1)
  · exact pick _ _ (fun _ h => h.2.1.2.2.2.2.1)
  · exact pick _ _ (fun _ h => h.2.1.2.2.2.2.2.1)
  exact pick _ _ (fun _ h => h.2.1.2.2.2.2.2.2)

end Top

end
end KnotRoundTrip.Next.Shore.Apex.Single.Fibre
