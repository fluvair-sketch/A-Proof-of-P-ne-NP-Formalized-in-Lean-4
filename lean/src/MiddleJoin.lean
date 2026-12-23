import MiddleBoards

/-!
The two arms share only a middle state. The clause circuit on the
right is entirely specified before either answer is chosen. The
two new choices must agree. MiddlePlate identifies this condition
with the original K15 cut equations. No original witness is an input.
-/
namespace Elevator.Middle
open Complexity Complexity.SAT
open scoped Classical
noncomputable section

def phase (r : W) := Assignment.get r 0
def acceptsLeft (m : State) (l : W) := ThreeSAT.Witness (left m).encode l
def acceptsRight (m : State) (a : Slot) (r : W) := ThreeSAT.Witness (right m a).encode r
def agrees (l r : W) := phase l=phase r
def lifts (m : State) (l : W) (a : Slot) := ∃ r, acceptsRight m a r ∧ agrees l r

theorem plate (l r : W) : agrees l r ↔ phase l=phase r := Iff.rfl

theorem lread {m : State} {l : W} (p : acceptsLeft m l) : allow m (phase l)=true := by
  obtain ⟨⟨φ,e,_,t⟩,_⟩ := p
  have eq : left m=φ := CNF.encode_injective e
  subst φ
  exact (left_eval m l).mp t

theorem rread {m : State} {a : Slot} {r : W} (p : acceptsRight m a r) :
    allow m (phase r)=true ∧ a≠lost (phase r) := by
  obtain ⟨⟨φ,e,_,t⟩,_⟩ := p
  have eq : right m a=φ := CNF.encode_injective e
  subst φ
  exact (right_eval m a r).mp t

theorem lwrite {m : State} {b : Bool} (p : allow m b=true) : acceptsLeft m [b] := by
  have h := shapes m (false,false)
  exact ⟨⟨left m,rfl,by rw [h.2.2.1,List.length_singleton];decide,(left_eval _ _).mpr p⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr h.1⟩

theorem rwrite {m : State} {b : Bool} {a : Slot} (p : allow m b=true) (q : a≠lost b) :
    acceptsRight m a [b] := by
  have h := shapes m a
  exact ⟨⟨right m a,rfl,by rw [h.2.2.2,List.length_singleton];decide,(right_eval _ _ _).mpr ⟨p,q⟩⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr h.2.1⟩

theorem fixed_left {m : State} {l : W} (p : acceptsLeft m l) (a : Slot) :
    lifts m l a ↔ a≠lost (phase l) := by
  constructor
  · rintro ⟨r,h,e⟩
    rw [(plate _ _).mp e]
    exact (rread h).2
  · intro h
    exact ⟨[phase l],rwrite (lread p) h,(plate _ _).mpr rfl⟩

theorem first_choice (a : Slot) :
    acceptsLeft both [a.1] ∧ acceptsRight both a [a.1] ∧
    agrees [a.1] [a.1] := by
  have ok : allow both a.1=true := by cases a.1 <;> rfl
  exact ⟨lwrite ok,rwrite ok ((by decide : ∀ t : Slot, t≠lost t.1) a),
    rfl⟩

theorem unavoidable {m : State} {l : W} (ok : acceptsLeft m l) :
    ∃! a, ¬lifts m l a := by
  simp_rw [fixed_left ok,not_ne_iff]
  exact ⟨_,rfl,fun _ h => h⟩

/-- The exceptional port is a YES instance on the independent right
board. Every solution has the opposite phase and cannot agree with this left reply. -/
theorem exceptional {l : W} (ok : acceptsLeft both l) :
    ∃! a, (right both a).encode∈ThreeSAT.language ∧
      (∀ r, acceptsRight both a r → phase r=(!phase l) ∧ ¬agrees l r) := by
  let a := lost (phase l)
  have no : ¬lifts both l a := fun h => (fixed_left ok a).mp h rfl
  refine ⟨a,⟨(right_decision _ _).mpr (free _),fun r p => ?_⟩,fun t e => ?_⟩
  · have neq : ¬agrees l r := fun z => no ⟨r,p,z⟩
    have diff := mt (plate l r).mpr neq
    exact ⟨(by decide : ∀ b c : Bool, b≠c → c=(!b)) _ _ diff,neq⟩
  · by_contra ne
    obtain ⟨r,p,g⟩ := (fixed_left ok t).mpr ne
    exact (e.2 r p).2 g

theorem order :
    (∀ a, ∃ l, acceptsLeft both l ∧ lifts both l a) ∧
    ¬∃ l, acceptsLeft both l ∧ ∀ a, lifts both l a := by
  constructor
  · intro a
    have p := first_choice a
    exact ⟨_,p.1,_,p.2.1,p.2.2⟩
  · rintro ⟨l,h,t⟩
    obtain ⟨a,fail,_⟩ := unavoidable h
    exact fail (t a)

/-- Even a joint program returning all four right words at once must
fail to glue somewhere if one and the same left word is required. -/
theorem bundle (l : W) (r : Slot → W) (p : acceptsLeft both l)
    (v : ∀ a, acceptsRight both a (r a)) :
    ∃ a, phase (r a)=(!phase l) ∧ ¬agrees l (r a) := by
  obtain ⟨a,⟨_,h⟩,_⟩ := exceptional p
  exact ⟨a,h _ (v a)⟩

theorem all_from_middle :
    ∃ L : State → W, ∃ R : State → Slot → W,
      acceptsLeft both (L both) ∧ (∀ a, acceptsRight both a (R both a)) ∧
      (∃! a, ¬agrees (L both) (R both a)) := by
  let r (a : Slot) := [a.1 && a.2]
  have good (a : Slot) : acceptsRight both a (r a) :=
    rwrite (by cases a.1 <;> cases a.2 <;> rfl) ((by decide : ∀ t : Slot, t≠lost (t.1 && t.2)) a)
  refine ⟨fun _ => [false],fun _ => r,lwrite rfl,good,?_⟩
  simp_rw [plate]
  refine ⟨(true,true),by decide,fun a p => ?_⟩
  exact (by decide : ∀ a : Slot, phase [false]≠phase [a.1 && a.2] → a=(true,true)) _ p

end
end Elevator.Middle
#print axioms Elevator.Middle.exceptional
#print axioms Elevator.Middle.order
#print axioms Elevator.Middle.bundle
#print axioms Elevator.Middle.all_from_middle
