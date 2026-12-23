import CapPrices
import CapAux

/-! Apply the same coordinate replacements to all points. If a
replacement respects all Boolean vertices, it respects every point
of the induced complex. Between consecutive replacements only one
coordinate changes, so the direct segment is also legal. -/
namespace KnotRoundTrip.Next.Overall.Cap
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (inside join core challenge pins links)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j n : ℕ} {d r : Bool} {p q : Space}
open Chambers.Geo (line between along pick round)
open Fold (display)
open Seam (travel)
variable {U V : Set ℕ} {A : Set Space} {φ : CNF}

def stamp (U : Set ℕ) (b a : TotalAssignment) : TotalAssignment :=
  fun i => if i∈U then b i else a i
def paint (U : Set ℕ) (b : TotalAssignment) (p : Space) : Space :=
  fun i => if i∈U then draw b i else p i

theorem continuous_paint (U : Set ℕ) (b : TotalAssignment) : Continuous (paint U b) := by
  apply continuous_pi
  intro i
  by_cases t : i∈U
  · simp only [paint,ite_eq_left t];exact continuous_const
  simp only [paint,ite_eq_right t];exact continuous_apply _

theorem lift_corner (c : corner (paint U b p) a) :
    ∃ w, corner p w ∧ stamp U b w=a := by
  let w : TotalAssignment := fun i => if i∈U then pick p i else a i
  have h : corner p w := by
    intro i
    by_cases t : i∈U
    · simp only [w,ite_eq_left t];exact round p i
    have f := c i
    simp only [w,paint,ite_eq_right t] at f ⊢;exact f
  refine ⟨w,h,?_⟩
  funext i
  by_cases t : i∈U
  · exact (ite_eq_left t).trans (Chambers.Geo.agree c i (ite_eq_left t)).symm
  simp only [stamp,w,ite_eq_right t]

theorem paints (h : p∈cube φ) (v : ∀ a, vertex φ a → vertex φ (stamp U b a)) :
    paint U b p∈cube φ := by
  constructor
  · intro i
    rw [paint];split
    · simp [draw];split <;> simp
    exact h.1 i
  intro a c
  obtain ⟨w,t,rfl⟩ := lift_corner c
  exact v w (h.2 w t)

theorem retained (h : ∀ i∈U, N z ≤ i ∧ i≠3+N z) : display z (paint U b p)=display z p := by
  funext i
  rw [display,display]
  by_cases u : i<N z
  · have k : i∉U := fun t => u.not_ge (h _ t).1
    simp only [paint,ite_eq_left u,ite_eq_right k]
  have k : 3+N z∉U := fun t => (h _ t).2 rfl
  simp only [paint,ite_eq_right u,ite_eq_right k]

theorem between_display {s : Space} (h : between p q s) (t : display z p=display z q) :
    display z s=display z p := by
  funext i
  have e := congrFun t i
  by_cases a : i<N z
  · simp only [display,ite_eq_left a] at e ⊢
    exact h i e
  by_cases f : i=N z
  · subst i;simp only [display,lt_self_iff_false,ite_false,ite_true] at e ⊢
    exact h _ e
  simp only [display,ite_eq_right a,ite_eq_right f]

def region (d : Bool) (z : W) (A : Set Space) := {p | p∈cube (form d z) ∧ display z p∈A}

variable {X : Type} [TopologicalSpace X] {F G : X → Space}
theorem segment (f : Continuous F) (g : Continuous G)
    (h : ∀ x, F x∈region d z A) (k : ∀ x, G x∈region d z A)
    (m : ∀ x, display z (F x)=display z (G x))
    (e : ∀ x i, i≠j → F x i=G x i) : travel (region d z A) F G := by
  refine ⟨fun u => line (F u.2) (G u.2) u.1,
    Flags.line_c (f.comp continuous_snd) (g.comp continuous_snd) continuous_fst,
    ?_,fun _ => _root_.Path.source _,fun _ => _root_.Path.target _⟩
  rintro ⟨t,x⟩
  obtain ⟨l,u⟩ := along (h x).1.1 (k x).1.1 t
  exact ⟨Spot.convex_edge (h x).1 (k x).1 (e x) u l,
    (between_display u (m x)).symm ▸ (h x).2⟩
end
end KnotRoundTrip.Next.Overall.Cap
