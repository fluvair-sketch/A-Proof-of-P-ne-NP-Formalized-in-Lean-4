import CarryCopy

/-! A variant using only reversible maps and one explicit work bit.
Composition tests both values of the bit. An additional condition
says that an observation of initialized calls cannot depend on
the unused branch. Neither hypothesis is imposed on a decider. -/
namespace KnotRoundTrip.Next.Coherence
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Spot (wire forget k15)
open Spot.Ordered (code)
open scoped Classical
noncomputable section
def inverseOn (d : Bool) (f g : Op) :=
  ∀ z w, valid d z w → run g z (run f z w)=w
def iso (d : Bool) (f : Op) :=
  endo d f ∧ ∃ g, endo d g ∧ inverseOn d f g ∧ inverseOn d g f

def record (d : Bool) (z t : W) := ∃ (b : Bool) (w : W), t=b::w ∧ valid d z w
def actsOn (d : Bool) (f : Op) :=
  f∈FP ∧ ∀ z b w, valid d z w →
    record d z (run f z (b::w)) ∧ sig z (run f z (b::w)).tail=sig z w

def inverseBoth (d : Bool) (f g : Op) :=
  ∀ z b w, valid d z w → run g z (run f z (b::w))=b::w
def reversible (d : Bool) (f : Op) :=
  actsOn d f ∧ ∃ g, actsOn d g ∧ inverseBoth d f g ∧ inverseBoth d g f

def blink : Op := Thread.flip ∘ pairSnd
def choice (f g : Op) (p : W) :=
  let b := Assignment.get (pairSnd p) 0
  b::(if b then g else f) (pair (pairFst p) ((pairSnd p).drop 1))

theorem use_stay (z w : W) : run stay z w=w := pairSnd_pair _ _
theorem use_blink (z w : W) (b : Bool) : run blink z (b::w)=(!b)::w := by
  simp [run,blink,Thread.flip]

theorem use_choice (f g : Op) (z w : W) (b : Bool) :
    run (choice f g) z (b::w)=b::run (if b then g else f) z w := by
  simp [run,choice,Assignment.get]

theorem choice_fp {f g : Op} (p : f∈FP) (q : g∈FP) : choice f g∈FP := by
  let h := fun x => pair (pairFst x) ((pairSnd x).drop 1)
  have hv : h∈FP := mem_FP_pair pairFst_mem_FP (drop_mem_FP pairSnd_mem_FP (UnaryFn.const 1))
  have a := Cobham.appendFn_mem_FP (constFn_mem_FP [true]) (mem_FP_comp hv q)
  have b := Cobham.appendFn_mem_FP (constFn_mem_FP [false]) (mem_FP_comp hv p)
  have r := (FPPred.getBit pairSnd_mem_FP (UnaryFn.const 0)).ite_mem_FP a b
  refine mem_FP_of_eq r ?_
  intro x
  cases y : Assignment.get (pairSnd x) 0 <;>
    simp [Assignment.get] at y <;> simp [choice,Assignment.get,y,h]

variable {d : Bool} {f g : Op}

theorem identity (d) : iso d stay :=
  ⟨stay_ok d,stay,stay_ok d,fun _ _ _ => by rw [use_stay,use_stay],
    fun _ _ _ => by rw [use_stay,use_stay]⟩
theorem reversible_id (d) : reversible d stay := by
  have h : actsOn d stay := by
    refine ⟨pairSnd_mem_FP,fun z b w p => ?_⟩
    rw [use_stay];exact ⟨⟨_,_,rfl,p⟩,rfl⟩
  have v : inverseBoth d stay stay := fun _ _ _ _ => by rw [use_stay,use_stay]
  exact ⟨h,_,h,v,v⟩
theorem reversible_blink (d) : reversible d blink := by
  have h : actsOn d blink := by
    refine ⟨mem_FP_comp pairSnd_mem_FP Thread.public_flip,fun z b w p => ?_⟩
    rw [use_blink];exact ⟨⟨_,_,rfl,p⟩,rfl⟩
  have v : inverseBoth d blink blink :=
    fun _ _ _ _ => by rw [use_blink,use_blink,Bool.not_not]
  exact ⟨h,_,h,v,v⟩
theorem enabled (p : endo d f) (q : endo d g) : actsOn d (choice f g) := by
  refine ⟨choice_fp p.1 q.1,fun z b w t => ?_⟩
  rw [use_choice]
  have a : endo d (if b then g else f) := by split;exact q;exact p
  have b := a.2 z w t
  exact ⟨⟨_,_,rfl,b.1⟩,b.2⟩

theorem reversible_choice (p : iso d f) (q : iso d g) : reversible d (choice f g) := by
  obtain ⟨p,F,c,v,t⟩ := p
  obtain ⟨q,G,u,w,h⟩ := q
  refine ⟨enabled p q,_,enabled c u,?_,?_⟩
  · intro z b a e
    rw [use_choice,use_choice]
    cases b <;> simp [v z a e,w z a e]
  intro z b a e
  rw [use_choice,use_choice]
  cases b <;> simp [t z a e,h z a e]

end
end KnotRoundTrip.Next.Coherence
