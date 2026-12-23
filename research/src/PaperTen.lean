import PaperCost

/-! The precise number of behaviours, when the later program may
inspect left availability and extend the current request list with
any additional rows, retaining the original quantifier on the rows. -/
namespace Elevator.Paper
open Complexity Middle Finset
open scoped Classical
noncomputable section

def allowedCode (p : Frame) :=
  ((!p.2.1.1 || p.1.1) && (!p.2.1.2 || p.1.2) && (!p.2.2 || (p.2.1.1 && p.2.1.2)))
def states := (univ : Finset Frame).filter fun p => allowedCode p=true

theorem code (p : Frame) : p∈states ↔ Legal p := by
  simp only [states,mem_filter,mem_univ,true_and]
  rcases p with ⟨⟨a,b⟩,⟨c,d⟩,e⟩
  unfold Legal
  revert a b c d e
  decide

theorem ten : states.card=10 := by decide +kernel

def representative (p : Frame) := install p.1 (pairSnd (print p))
theorem reaches (p : Frame) (good : Legal p) : whole (representative p)=p := by
  rw [←computed,representative,transfer]
  have raw : board p.1 (pairSnd (print p))=print p := by
    simp only [print,board,pairSnd_pair]
  rw [raw];exact restore good

theorem range (p : Frame) : (∃ z, whole z=p) ↔ p∈states := by
  rw [code]
  exact ⟨fun ⟨z,e⟩ => e ▸ (show Legal (whole z) from legal _ _),
    fun h => ⟨_,reaches p h⟩⟩

variable {X : Type}
def sufficient (C : W → X) :=
  ∃ (left : X → Bool → Prop) (next : X → Bool → List Slot → Prop), ∀ z,
    (∀ b, left (C z) b ↔ Left z b) ∧ (∀ b xs, next (C z) b xs ↔ anchor z b xs)

theorem factors (C : W → X) :
    sufficient C ↔ ∀ z w, C z=C w → compressAll z=compressAll w := by
  constructor
  · rintro ⟨l,q,p⟩ z w e
    apply (quotient _ _).mpr
    exact ⟨fun b => by rw [←(p z).1,←(p w).1,e],fun b xs => by rw [←(p z).2,←(p w).2,e]⟩
  · intro law
    refine ⟨fun x b => ∃ z, C z=x ∧ Left z b,
      fun x b xs => ∃ z, C z=x ∧ anchor z b xs,fun z => ⟨fun b => ?_,fun b xs => ?_⟩⟩
    · exact ⟨fun ⟨w,e,p⟩ => (((quotient _ _).mp (law w z e)).1 b).mp p,fun h => ⟨z,rfl,h⟩⟩
    · exact ⟨fun ⟨w,e,p⟩ => (((quotient _ _).mp (law w z e)).2 b xs).mp p,fun h => ⟨z,rfl,h⟩⟩

theorem minimum [Fintype X] {C : W → X} (h : sufficient C) : 10≤Fintype.card X := by
  let f : ↥states → X := fun p => C (representative p.val)
  have inj : Function.Injective f := by
    intro p q eq
    have v := (factors C).mp h (representative p.val) (representative q.val) eq
    have g := (exact_observations _ _).mpr ((quotient _ _).mp v)
    rw [reaches _ ((code _).mp p.property),reaches _ ((code _).mp q.property)] at g
    exact Subtype.ext g
  have le := Fintype.card_le_of_injective f inj
  rwa [Fintype.card_coe,ten] at le

def classOf (z : W) : ↥states := ⟨whole z,(code _).mpr (legal _ _)⟩
theorem attained :
    sufficient classOf ∧ Fintype.card ↥states=10 ∧ sufficient compressAll := by
  refine ⟨(factors _).mpr (fun z w e => ?_),by rw [Fintype.card_coe,ten],
    (factors _).mpr (fun _ _ e => e)⟩
  exact congrArg print (show whole z=whole w from congrArg Subtype.val e)

end
end Elevator.Paper
#print axioms Elevator.Paper.ten
#print axioms Elevator.Paper.minimum
#print axioms Elevator.Paper.attained
