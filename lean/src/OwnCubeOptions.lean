import OwnCubeSlide

/-! The attainable pairs of requirements for a common local rule.
The first tests the mixture on the same core; the second requires
a cubic realization of the word on a later diagonal. The latter
cannot be obtained for free from the fact that the rule is fast. -/
namespace CoastlineQ.Own.Cube.Context
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Coast.Native
open Quant
open Pinned (GoodAt)
open Saturation.Drop (Contract)
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {ι : Type} {f : Rule ι} {P : Packet} {l t k : ℕ} {A : TM k}
    {r : Bits} {D : RawCircuit} {T : Finset Bits} {q : Polynomial ℕ}
    {C : ι → RawCircuit} {clock : ι → ℕ} {line : ι → Bits}

def Solves (P : Packet) (T : Finset Bits) (f : Rule ι) (C : ι → RawCircuit) :=
  ∀ z∈T, GoodAt P (mix P f C) z

def Pair (p : Bits) (q : Polynomial ℕ) (P : Packet) (T : Finset Bits)
    (C : ι → RawCircuit) (D : RawCircuit) (f : Rule ι) (a b : Bool) :=
  Reliable P p.length f ∧
    (a=true ↔ Solves P T f C) ∧ (b=true ↔ SameWord p q P f D)

structure Instance (A : TM k) (l : ℕ) (T : Finset Bits) (C : ι → RawCircuit)
    (clock : ι → ℕ) (line : ι → Bits) (D : RawCircuit) (r : Bits) (t : ℕ) : Prop where
  actual : Shore.real A l
  size : 4096≤(Shore.page A l).length
  core : Core (Shore.page A l) T
  paid : Paid (Select.packet A l) (Shore.page A l).length C
  events : ∀ i, Bare.RealAt A l (clock i) (line i)
  individual : ∀ i, Fault (Shore.page A l) (C i).encode (line i)
  later : Bare.RealAt A l t r
  last : Fault (Shore.page A l) D.encode r
  formed : D.WellFormed (width (Select.packet A l).w)
  order : ∀ i, clock i<t

namespace Instance
variable (h : Instance A l T C clock line D r t) (contract : Contract q)
include h contract

theorem incompatible (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (agree : Solves (Select.packet A l) T f C) :
    ¬SameWord (Shore.page A l) q (Select.packet A l) f D := by
  have start := full law h.core h.paid h.individual agree
  have endAt := replace h.size law h.events h.individual start h.later h.last h.formed h.order
  exact fun copy => (word_iff h.actual contract h.last).mp copy endAt

theorem loss (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (word : SameWord (Shore.page A l) q (Select.packet A l) f D) :
    ∃ i, ¬GoodAt (Select.packet A l) (mix (Select.packet A l) f C) (line i) := by
  by_contra! passes
  apply h.incompatible contract law _ word
  intro z _
  by_cases fixed : ∃ i, z=line i
  · obtain ⟨i,rfl⟩ := fixed
    exact passes i
  apply law _ h.paid
  exact fun i => (Chrono.miss (h.events i) (h.individual i)).others _ (fun e => fixed ⟨i,e⟩)

theorem on_switch {R : Bits → Bool} (ref : Reference (Select.packet A l) R)
    (u : ℕ) (i : ι) (a b : Bool) :
    let P := Select.packet A l
    Pair (Shore.page A l) q P T C D (switch P R u i) a b ↔
      (a=true ↔ u≤clock i+1) ∧ (b=true ↔ t+1<u) := by
  let P := Select.packet A l
  let g := switch P R u i
  have eq : mix P g C=diagonal P g (C i) := rfl
  obtain ⟨law,_,_,word⟩ := slide h.actual contract ref u i h.later h.last h.formed
  have earlier := (slide h.actual contract ref u i (h.events i)
    (h.individual i) (h.paid i).1).2.1
  have solves : Solves P T g C ↔ Passes P g (C i) := by
    constructor
    · intro ok
      have all := full law h.core h.paid h.individual ok
      rw [Passes,←eq];exact all
    intro pass s _
    rw [eq]
    exact pass s
  change Reliable P _ g ∧ (_ ↔ Solves P T g C) ∧ (_ ↔ SameWord _ _ P g D) ↔ _
  rw [and_iff_right law,solves,earlier,word]

def pickTime (t : ℕ) (a b : Bool) := if a then 0 else if b then t+2 else t+1

theorem attainable {R : Bits → Bool} (ref : Reference (Select.packet A l) R)
    (i : ι) (a b : Bool) (feasible : ¬(a=true ∧ b=true)) :
    Pair (Shore.page A l) q (Select.packet A l) T C D
      (switch (Select.packet A l) R (pickTime t a b) i) a b := by
  apply (h.on_switch contract ref _ _ _ _).mpr
  have more := h.order i
  cases a <;> cases b <;> simp [pickTime] at feasible ⊢ <;> omega

theorem exact (i : ι) (a b : Bool) :
    (∃ f : Rule ι, Pair (Shore.page A l) q (Select.packet A l) T C D f a b) ↔
      ¬(a=true ∧ b=true) := by
  constructor
  · rintro ⟨f,law,solved,copied⟩ ⟨e,w⟩
    exact h.incompatible contract law (solved.mp e) (copied.mp w)
  intro feasible
  let P := Select.packet A l
  have ref : Reference P (snapshot P.D P.w P.cfg) :=
    fun z => reference (Shore.negative h.actual) P.state z
  exact ⟨_,h.attainable contract ref i a b feasible⟩

end Instance
end
end CoastlineQ.Own.Cube.Context
#print axioms CoastlineQ.Own.Cube.Context.Instance.incompatible
#print axioms CoastlineQ.Own.Cube.Context.Instance.loss
#print axioms CoastlineQ.Own.Cube.Context.Instance.exact
