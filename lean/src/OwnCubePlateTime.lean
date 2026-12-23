import OwnCubeAim

/-! Three observed panels of one rule, using the same archive
and the same addresses. The pivot time is the latest transition
of the actual recorded family, not the last round of the chooser. -/
namespace CoastlineQ.Own.Cube.Plate
open Complexity
open KnotRoundTrip.Next Feedback.Native
open Port PNP.Replay Bundle Context
open Saturation.Drop (Contract)
open FinalWeave.Kernel (Panel)
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {j E l u r h : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {b : Board E} (s : Record q A l b) (e : Corner ↪ Slot E) {ρ : Polynomial ℕ}
    {R : W → Bool}

local notation "o" => Weave.OddCube.origin

theorem slice (real : Shore.real A l) (contract : Contract ρ)
    (ref : Reference (Select.packet A l) R) (h : ℕ) (i : s.Early) (a k : Corner) :
    result s e (switch (Select.packet A l) R h i) a k=true ↔
      a≠k ∨ h≤s.clock (e a)+1 := by
  obtain ⟨law,pass,_⟩ := slide real contract ref h i (s.step (e a)) (s.correct _) (s.wf _)
  rw [reading s e law,pass]

theorem masks (real : Shore.real A l) (contract : Contract ρ)
    (ref : Reference (Select.packet A l) R) (atLast : e o=s.last)
    (base : Center b) (i : s.Early) :
    let read := fun t => result s e (switch (Select.packet A l) R t i)
    let d := s.clock s.last
    read (d+2)=Fold.stored b e ∧ read (d+1)=Fold.frozen b e o ∧
    read 0=(fun _ _ => true) := by
  have time (a : Corner) : s.clock (e a)≤s.clock s.last := by
    by_cases last : e a=s.last
    · rw [last]
    exact (s.latest _ last).le
  have key (a : Corner) : s.clock s.last+1≤s.clock (e a)+1 ↔ a = o := by
    constructor
    · intro after
      have same : e a=s.last := s.injective (le_antisymm (time a) (Nat.le_of_succ_le_succ after))
      exact e.injective (same.trans atLast.symm)
    intro eq
    rw [eq,atLast]
  refine ⟨?_,?_,?_⟩
  · funext a k
    apply Bool.eq_iff_iff.mpr
    rw [slice s e real contract ref,Fold.old]
    exact or_iff_left (by have := time a;omega)
  · funext a k
    apply Bool.eq_iff_iff.mpr
    rw [slice s e real contract ref,Fold.replaced b e o base,key]
    exact or_comm
  funext a k
  exact (slice s e real contract ref _ i a k).mpr (.inr (Nat.zero_le _))

variable {b : Board (3*u)} {x : Qualified m.A} {y : W} {p : Dialogue Bool r h}

def Coincidence (s : Record q m.A x.val b) (e : Corner ↪ Slot (3*u)) (p : Dialogue Bool r h)
    (ρ : Polynomial ℕ) (G : W → W) (i : s.Early) :=
  let P := Select.packet m.A x.val
  let ref := observes G (Shore.page m.A x.val)
  let read := fun t => result s e (switch P ref t i)
  let d := s.clock s.last
  read (d+2) = original s e ∧ read (d+2)=Fold.output b e o (defend m.R.fn b.page) ∧
    read (d+1)=Fold.output b e o p.call ∧ read (d+1)=Public.matrix o ρ b.page b.base ∧
    read (d+1)=FinalWeave.Kernel.overlay (read (d+2)) (FinalWeave.Kernel.pulse (o,o)) ∧
    SecondExchange.total K15Code.f (read (d+2))=1 ∧
    SecondExchange.total K15Code.f (read (d+1))≠1 ∧
    read 0=(fun _ _ => true) ∧
    (∃ next : Dialogue Bool (r+1) h, Joint b Finset.univ m.R.fn next ∧
      (∀ Q φ, Port.Legal Q φ next ↔ Port.Legal Q φ p) ∧ Fold.output b e o next.call=read (d+2))

theorem match_at (s : Record q m.A x.val b) (e : Corner ↪ Slot (3*u))
    (meeting : Meeting m b y p e) (atLast : e o=s.last)
    (base : Center b) (contract : Contract ρ)
    {G : W → W} (ref : Reference (Select.packet m.A x.val) (observes G (Shore.page m.A x.val)))
    (i : s.Early) : Coincidence (x:=x) s e p ρ G i := by
  obtain ⟨early,atOne,all⟩ := masks s e x.property contract ref atLast base i
  have old := meeting.test
  have cmp := atOne.trans old.atOld.symm
  obtain ⟨d,works,legal,correction⟩ := old.corrected
  refine ⟨early.trans (before s e).symm,early.trans old.owner.symm,cmp,
    cmp.trans (meeting.projection _ contract).1.symm,?_,?_,?_,all,
    d,works,legal,correction.trans early.symm⟩
  · rw [early,atOne]; exact Fold.toggle_one b e o base
  · rw [early];exact old.oldOne
  rw [cmp];exact old.failure

end
end CoastlineQ.Own.Cube.Plate
#print axioms CoastlineQ.Own.Cube.Plate.masks
#print axioms CoastlineQ.Own.Cube.Plate.match_at
