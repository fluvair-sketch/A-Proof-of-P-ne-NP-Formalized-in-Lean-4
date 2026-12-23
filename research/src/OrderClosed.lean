import OrderStack

/-! On the original chart at the corresponding two witness vertices
no legal half-turn can exchange the endpoints. Any same-endpoint
pair of paths has a contractible projected loop in the *ambient*
ordered two-point configuration space. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical
noncomputable section

def inA (w : W) (p : Strand) :=
  Continuous p ∧ ∀ t, p t∈after false (Free.board w) 0
def back (p : Strand) := motion false ∘ p

theorem carried_back {w : W} {p : Strand} (h : inA w p) :
    inside true (Free.board w) (back p) := by
  refine ⟨(continuous _).comp h.1,?_⟩
  intro t
  have r := (carried false (Free.board w) 0).2
  have u : back p t∈before false (Free.board w) 0 := r ▸
    (show motion false (p t)∈motion false '' after false (Free.board w) 0 from
      ⟨_,h.2 t,rfl⟩)
  exact u.1

theorem reflected_trace (w : W) (p q : Strand) :
    trace (spare (Free.board w)) (back p) (back q)=trace (spare (Free.board w)) p q := by
  funext t
  simp only [trace,back,Function.comp_apply,retraction]

theorem cannot (w : W) (p q : Strand) (h : inA w p) (v : inA w q)
    (f : p 0=base false) (g : q 0=peakPoint) :
    p 1≠peakPoint ∧
    (p 1=base false → q 1=peakPoint → contracts (spare (Free.board w)) p q) := by
  have small : back p 0 2=0 := by
    rw [back,Function.comp_apply,f,fixed_coordinate _ _ le_rfl]
    rfl
  have big : back q 0 2=1 := by
    rw [back,Function.comp_apply,g,fixed_coordinate _ _ le_rfl]
    rfl
  have a := carried_back h
  have b := carried_back v
  refine ⟨?_,?_⟩
  · intro t
    have e := constant_layer a 1
    rw [small,back,Function.comp_apply,t,fixed_coordinate _ _ le_rfl] at e
    exact one_ne_zero e
  intro ret rev
  have s : back p 1=back p 0 := congrArg (motion false) (ret.trans f.symm)
  have t : back q 1=back q 0 := congrArg (motion false) (rev.trans g.symm)
  have r := ambient a b small big s t (spare (Free.board w))
  unfold contracts at r ⊢
  rwa [reflected_trace] at r

def drawTicket (d : Bool) (z : W) : Space := Chambers.Geo.draw (Assignment.get (give d z []))

theorem dichotomy (w : W) :
    let z := Free.board w
    (∀ d, drawTicket d z∈after d z 0 ∧ peakPoint∈after d z 0) ∧
    (∀ p q, inA w p → inA w q → p 0=base false → q 0=peakPoint →
      p 1≠peakPoint ∧
      (p 1=base false → q 1=peakPoint → contracts (spare z) p q)) ∧
    (∀ l : B2.Diagram, ∀ t, validAt w (follow w false l t)) ∧
    (∀ l : B2.Diagram, finish false l=false ↔ B2.same (B2.exp l)) ∧
    ∀ b, Twist w b := by
  have m := controls w
  exact ⟨fun d => by rw [drawTicket,marker];exact endpoints w d,
    cannot w,m.1,m.2.1,m.2.2.1⟩

end
end KnotRoundTrip.Next.Spot.Ordered
