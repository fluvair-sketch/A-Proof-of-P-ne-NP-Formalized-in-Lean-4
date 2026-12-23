import HolonomySection
import QuartetBridge
import FlatResult

/-! A genuine universal triangle obstruction over the full observation system. The order of quantifiers is essential: no single window triple is required to defeat all registrations. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet.Holonomy
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {F : Family} {U : Window}
def displaced (C : Connection z F) (U : Window) (s : Four) :=
  ∃ V W, fits z V ∧ fits z W ∧ V≠U ∧ W≠U ∧ V≠W ∧ loop C U V W s≠s
def obstruction (z : W) :=
  ∀ (F : Family), Local z F → ∀ C : Connection z F,
    ∀ U, fits z U → ∀ s, displaced C U s

theorem accessible (z : W) :
    ∃ F, Local z F ∧ tidy F ∧ Nonempty (Connection z F) := by
  have a := normalized (local_records false z)
  exact ⟨_,a,standard _,⟨assemble a (standard _)⟩⟩
theorem ruled (n : ¬Tandem.test z) (h : Local z F) (C : Connection z F) (U) (s) :
    displaced C U s := moved C (fun v => n (forces (materialize h v)))

theorem criterion (z : W) :
    (obstruction z ↔ ¬Tandem.test z) ∧
    ((∃ (F : Family) (_ : Local z F) (C : Connection z F), ∀ U, flat C U) ↔ Tandem.test z) := by
  have iff' : (∃ (F : Family) (_ : Local z F) (C : Connection z F), ∀ U, flat C U) ↔
      Tandem.test z := by
    constructor
    · rintro ⟨F,h,C,w⟩
      exact forces (materialize h (w baseWindow 0))
    intro p
    obtain ⟨a,s,_⟩ := cheap_assignment p
    obtain ⟨C,t⟩ := arranged (const_glue a z)
    exact ⟨_,const_local s,C,t⟩
  refine ⟨⟨fun h t => ?_,fun n F h C U _ s => ruled n h C U s⟩,iff'⟩
  obtain ⟨F,b,C,v⟩ := iff'.mpr t
  obtain ⟨u,w,f,g,_,_,_,d⟩ := h F b C baseWindow (always z) 0
  exact d (v _ _ u w f g)
theorem on_low (g : j<Tandem.span z) (h : optimal z F j)
    (C : Connection z F) (U) (s) : displaced C U s :=
  moved C (fun v => no_section g h ⟨_,witness v⟩)

theorem same_input (x : W) :
    let b := Fourth.middle x
    let v := payload true b
    (obstruction v ↔ Fourth.oddSlot b) ∧
    (obstruction v ↔ Fourth.slots b true=19) ∧
    (∀ n : ℤ, n≠0 → (obstruction v ↔ Fourth.extensionAt b true n)) ∧
    (∀ n : ℤ, n≠0 → (¬obstruction v ↔ Fourth.Collision.forces b n)) ∧
    Local v (KnotRoundTrip.Next.AnyTicket.Flat.table v) ∧ KnotRoundTrip.Next.AnyTicket.Flat.clears (KnotRoundTrip.Next.AnyTicket.Flat.table v) := by
  dsimp only
  have r := (criterion (payload true (Fourth.middle x))).1.trans
    (not_congr ((entered true _).trans (Fourth.Tail.right x)))
  refine ⟨r.trans (Fourth.pin_slot x).symm,?_,?_,?_,KnotRoundTrip.Next.AnyTicket.Flat.all_at_once _⟩
  · rw [r,(Fourth.counts _).2];by_cases u : x∈SAT.language <;> simp [u]
  · intro n f
    rw [r,(Fourth.nonzero x f).2,Fourth.pin_slot]
  intro n f
  rw [r,not_not,Fourth.Collision.number x f]

end
end KnotRoundTrip.Next.AnyTicket.Quartet.Holonomy
