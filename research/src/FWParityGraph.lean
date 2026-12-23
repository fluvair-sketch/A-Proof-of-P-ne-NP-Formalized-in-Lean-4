import FWAfterEnd
import ExactReturn

/-! A literal two-code repair cycle is not automatically an edge of
    the Chapter 5 program graph. A graph edge is a whole function
    identity, not a claim about just the displayed input. -/
namespace FinalWeave.ParityGraph
open KnotRoundTrip.Next.Coast.Native (Bits)
open KnotRoundTrip.Next.Feedback.Native (demand)
open OrthCore ProgramGraph
open GateSelf (F)
open After (Turn nextRow answer)
open scoped Classical
noncomputable section

variable {p c d r e j : Bits} {m k : ℕ} {C D : Prog m}

def phase (p r v : Bits) : Bool := decide (demand p v r)
def advance (p c e r j v : Bits) : Bits := answer p c e (nextRow p r j v)

theorem alternates (t : Turn p c d r e j) {v : Bits} (old : v=c ∨ v=e) :
    phase p r (advance p c e r j v) = !(phase p r v) ∧
    advance p c e r j (advance p c e r j v) = v := by
  obtain ⟨cc,ce,ee,ec,_⟩ := After.cycle t
  have f : advance p c e r j c=e := by rw [advance,cc,ce]
  have g : advance p c e r j e=c := by rw [advance,ee,ec]
  have x : phase p r c=false := decide_eq_false t.submitted.2.2.2
  have y : phase p r e=true := decide_eq_true t.minimalLoss.2.1
  rcases old with h|h <;> subst v <;> simp only [f,g,x,y,Bool.not_false,Bool.not_true,and_self]

/-- On a genuine arrow the second output separates two addresses
    indistinguishable to the first output. -/
theorem split_pair (arr : Arrow (label C) (label D)) :
    ∃ u v, (label C).out u=(label C).out v ∧ (label D).out u≠(label D).out v := by
  by_contra! same
  let f := fun b : F =>
    if h : ∃ u, (label C).out u=b then (label D).out h.choose else 0
  apply ReturnArrow.not_a_decoder arr
  refine ⟨f,fun u => ?_⟩
  have yes : ∃ v, (label C).out v=(label C).out u := ⟨u,rfl⟩
  rw [show f ((label C).out u)=(label D).out yes.choose from dite_eq_left yes]
  exact same _ _ yes.choose_spec

/-- The bit representation is fixed for the entire domain of addresses.
    It need not be assumed injective. -/
theorem no_arrow (t : Turn p c d r e j) (state : Addr m → Bits)
    (uses : ∀ u, state u=c ∨ state u=e) (mark : Bool → F)
    (before : ∀ u, (label C).out u=mark (phase p r (state u)))
    (after : ∀ u, (label D).out u=mark (phase p r (advance p c e r j (state u)))) :
    ¬ Arrow (label C) (label D) := by
  let flip := fun b : F => if b=mark false then mark true else mark false
  have sends (b : Bool) : flip (mark b)=mark (!b) := by
    cases b
    · exact ite_eq_left rfl
    by_cases eq : mark true=mark false
    · exact (ite_eq_left eq).trans eq
    exact ite_eq_right eq
  intro arr
  apply ReturnArrow.not_a_decoder arr
  refine ⟨flip,fun u => ?_⟩
  rw [before,after,(alternates t (uses u)).1,sends]

theorem odd (same : (label C).out=(label D).out) :
    ¬ Walk label (2*k+1) C D :=
  fun path => ReturnArrow.no_same_output (mutual_of_odd_walk path).1 same.symm

/-- This obstruction coexists with an explicit pair of ordered circuits
    that make a two-step return and disagree at a real address. -/
theorem even_control :
    CausalPair.Ordered EightPair.A ∧ CausalPair.Ordered EightPair.B ∧
    Mutual (label EightPair.A) (label EightPair.B) ∧
    Walk label 2 EightPair.A EightPair.A ∧
    (∃ u, (label EightPair.A).out u=1 ∧ (label EightPair.B).out u=0) ∧
    ∃ u v, (label EightPair.A).out u=(label EightPair.A).out v ∧
      (label EightPair.B).out u≠(label EightPair.B).out v := by
  obtain ⟨u,x,_,y,_⟩ := ExactReturn.displayed
  exact ⟨CausalPair.actual.1,CausalPair.actual.2,EightPair.pair,
    (ExactReturn.exact_return.2.2 false).2.2.2.1,
    ⟨u,x,y⟩,split_pair EightPair.pair.1⟩

end
end FinalWeave.ParityGraph

#print axioms FinalWeave.ParityGraph.alternates
#print axioms FinalWeave.ParityGraph.split_pair
#print axioms FinalWeave.ParityGraph.no_arrow
#print axioms FinalWeave.ParityGraph.odd
#print axioms FinalWeave.ParityGraph.even_control
