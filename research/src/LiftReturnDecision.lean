import LiftHandoff

/-!
Uniform determination of the missing second lift at a single fixed
port, using the entire first receipt, already implies P = NP.
The semantic negative at that port has no separate certificate
assumption. A valid negative must be correct about the original
extension language, even though its payload is an easy witness.
-/
namespace Elevator.Reverse
open Complexity LivePairs LiveFork FixedTests BarrierRoundTrip
open scoped Classical
noncomputable section

def zero : Slot := (false,false)
theorem at_zero (b : Bool) : zero=lost b ↔ b=true := by cases b <;> decide

def Locator (G : W → W) :=
  ∃ c : W → Bool, quick c ∧ ∀ q w, Ticket.Names q w → c (first G q zero)=w.2

def Responder (G : W → W) :=
  ∃ f∈FP, ∀ q w, Ticket.Names q w → ∀ a, validReply (first G q a) (f (first G q a))

variable {G : W → W} (g : Compiler G)
include g

theorem locate_implies (p : Locator G) : P=NP := by
  obtain ⟨c,t,law⟩ := p
  obtain ⟨F,cert⟩ := Ticket.build
  let word (z : W) := transfer G zero (packed (Ticket.ticket F z))
  have t0 := mem_FP_comp cert.fast (quick_first g zero)
  have fp : word∈FP := t0
  have read : quick (fun z => c (word z)) := fun i => (t i).comp fp
  apply ride_iff.mp
  refine ⟨_,map_quick read byPhase,fun z w p => ?_⟩
  change wins (byPhase (c (word z))) w
  unfold word
  rw [transfer_at,law _ _ (cert.gives p)]
  exact phase_ok _

theorem reply_of_eq (eq : P=NP) : Responder G := by
  obtain ⟨f,fp,ok⟩ := Plain.choose eq
  refine ⟨_,mem_FP_comp Plain.back_fp fp,fun q w a s => ?_⟩
  have h := Ticket.phase a
  change validReply _ (f (Plain.back _))
  rw [validReply,(read g h s).1,(read g h s).2,(clean g h s).2.1]
  exact ok _ _ (vertex_at g h _)

theorem reply_locates (r : Responder G) : Locator G := by
  obtain ⟨f,p,h⟩ := r
  let c (s : W) := !(Cut.tag (f s))
  have test : FPPred (fun s => Cut.tag (f s)=true) := Cut.tag_public.comp p
  have quickC : quick c := by
    intro i
    cases i
    · apply test.of_iff
      intro z;unfold c;cases Cut.tag (f z) <;> decide
    · apply test.not.of_iff
      intro z;unfold c;cases Cut.tag (f z) <;> decide
  refine ⟨c,quickC,fun q w a => ?_⟩
  have no := ((completed g (Ticket.phase a) zero).2 _ (h _ _ a zero)).1.trans (at_zero w.2)
  apply Bool.eq_iff_iff.mpr
  exact (by decide : ∀ b : Bool, (!b)=true ↔ b=false) _ |>.trans no

theorem complete_iff : Responder G ↔ P=NP :=
  ⟨fun r => locate_implies g (reply_locates g r),reply_of_eq g⟩

theorem one_port_iff : Locator G ↔ P=NP :=
  ⟨locate_implies g,fun eq => reply_locates g (reply_of_eq g eq)⟩

end
end Elevator.Reverse
#print axioms Elevator.Reverse.locate_implies
#print axioms Elevator.Reverse.complete_iff
#print axioms Elevator.Reverse.one_port_iff
