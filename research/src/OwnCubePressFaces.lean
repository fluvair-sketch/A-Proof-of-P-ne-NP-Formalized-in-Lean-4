import OwnCubePressFlow

/-! A sharp dichotomy for an actual two-row task. The original
solver, called on the current failure, answers every next request
in budget. A single common answer to both requests is exactly a
repair of the full core. This equivalence does not assume that the
core is unrepairable. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

open Feedback.Native (defend demand agrees)
open FinalWeave.Cube (Core fits)
namespace Orbit
variable {m : Machines} {p x y c d : Bits} {T : Finset Bits}

def Works (p : Bits) (T : Finset Bits) (x y : Bits) (b : Bool) (w : Bits) :=
  agrees p w (label x y b :: rest T x y)

theorem simultaneous :
    (∃ w, ∀ b, Works p T x y b w) → fits p T := by
  rintro ⟨w,both⟩
  refine ⟨w,(both true).1,fun v h => ?_⟩
  by_cases a : v=x
  · exact (both true).2 _ (List.mem_cons.mpr (.inl a))
  by_cases b : v=y
  · exact (both false).2 _ (List.mem_cons.mpr (.inl b))
  apply (both true).2
  exact List.mem_cons_of_mem _ (by simpa [rest,a,b] using h)

theorem full_iff (hx : x∈T) (hy : y∈T) :
    (∃ w, ∀ b, Works p T x y b w) ↔ fits p T := by
  refine ⟨simultaneous,?_⟩
  rintro ⟨w,fee,good⟩
  refine ⟨w,fun b => ⟨fee,fun v h => good _ (Finset.mem_toList.mpr ?_)⟩⟩
  rcases List.mem_cons.mp h with rfl|h
  · cases b
    · exact hy
    exact hx
  simp only [rest,Finset.mem_toList,Finset.mem_erase] at h
  exact h.2.2

theorem every_request (h : Pair m p x y c d) (T : Finset Bits) (b : Bool) :
    Works p T x y b (issued m p x y (label x y b)) := by
  have next := (h.travel b).1
  refine ⟨next.1,fun v inSet => (next.pass h.valid v).mpr ?_⟩
  rcases List.mem_cons.mp inSet with rfl|h'
  · intro same
    have neq := separate h.distinct same
    cases b <;> contradiction
  simp only [rest,Finset.mem_toList,Finset.mem_erase] at h'
  cases b
  · exact h'.2.1
  exact h'.1

theorem two_needed (h : Pair m p x y c d) (core : Core p T) :
    (∀ b, Works p T x y b (issued m p x y (label x y b))) ∧
    (∀ w : Bool → Bits, (∀ b, Works p T x y b (w b)) → Function.Injective w) ∧
    (∀ (α : Type) (tag : Bool → α), (∃ f : α → Bits, ∀ b, Works p T x y b (f (tag b))) ↔
      Function.Injective tag) := by
  have apart {u v} (a : Works p T x y true u) (b : Works p T x y false v) : u≠v := by
    rintro rfl
    apply core.whole
    apply simultaneous (x:=x) (y:=y)
    exact ⟨u,fun bit => by cases bit <;> assumption⟩
  have separate (w : Bool → Bits) (ok : ∀ b, Works p T x y b (w b)) : Function.Injective w := by
    intro i j eq
    cases i <;> cases j
    · rfl
    · exact (apart (ok true) (ok false) eq.symm).elim
    · exact (apart (ok true) (ok false) eq).elim
    rfl
  refine ⟨every_request h T,separate,fun α tag => ?_⟩
  constructor
  · rintro ⟨f,good⟩ i j eq
    exact separate (f ∘ tag) good (congrArg f eq)
  intro one
  let g := fun b => issued m p x y (label x y b)
  exact ⟨Function.extend tag g (fun _ => []),fun b =>
    by rw [one.extend_apply];exact every_request h T b⟩

end Orbit

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.simultaneous
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.full_iff
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.every_request
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Orbit.two_needed
