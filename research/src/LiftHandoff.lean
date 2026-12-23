import LiftRight
import LiftReverse

/-! A P handoff is not a claim that the second route has a solution.
The reverse machine receives only the first receipt. Its input
recovers both the common compiled formula and the selected address. -/
namespace Elevator.Reverse
open Complexity LivePairs LiveFork FixedTests BarrierRoundTrip
open Weave.OddCube (Corner)
open Elevator.Return (receipt second handoff second_iff)
open TwistSeal (Rail charge)
open scoped Classical
noncomputable section

def first (G : W → W) (q : Query) (a : Slot) := receipt (G q.1) (port q a)
def transfer (G : W → W) (a : Slot) (z : W) :=
  Plain.down Plain.easy (pair (G (pairFst z)) (portOf a z))
def origin (s : W) := pairFst (Plain.back s)
def address (s : W) := pairSnd (Plain.back s)
def useSecond (s : W) (i : Corner) (w : W) :=
  Plain.routed (origin s) (address s) i i w
def validReply (s : W) (w : W) := Plain.answer (origin s) (address s) w
def replies (s : W) := ∃ w, validReply s w

variable {G : W → W} (g : Compiler G) {q : Query} {b : Bool} (f : Forced q b)

theorem transfer_at (G : W → W) (a : Slot) (q : Query) :
    transfer G a (packed q)=first G q a := by
  rw [transfer,port_at,packed,pairFst_pair];rfl

include g in
theorem quick_first (a : Slot) : transfer G a∈FP := by
  have u := mem_FP_comp pairFst_mem_FP g.fp
  have z := mem_FP_pair u (port_fp a)
  exact mem_FP_comp z (Plain.down_fp Plain.easy_fp)

include g f
theorem clean (a : Slot) :
    (∀ i, Plain.firstRoute (G q.1) (port q a) i (pairSnd (first G q a))) ∧
    Plain.back (first G q a)=pair (G q.1) (port q a) ∧
    Plain.same (G q.1) (port q a) K15Code.f K15Code.f=K15Code.f :=
  handoff (g.link _) (vertex_at g f _)

theorem read (a : Slot) :
    origin (first G q a)=G q.1 ∧ address (first G q a)=port q a := by
  rw [origin,address,(clean g f a).2.1,pairFst_pair,pairSnd_pair]
  exact ⟨rfl,rfl⟩

theorem exists_iff (a : Slot) (i : Corner) :
    (∃ w, useSecond (first G q a) i w) ↔ a≠lost b := by
  simp only [useSecond,(read g f a).1,(read g f a).2]
  exact (second_iff (g.link _) _ _).trans (reverse_iff g f _)

theorem blank_iff (a : Slot) :
    Plain.series (G q.1) (port q a) K15Code.f K15Code.f =
      if a=lost b then Cut.blank else K15Code.f := by
  have h := (Plain.modes (g.link _) (vertex_at g f a) SecondExchange.odd_k15 K15Code.f).2.2
  rw [h,reverse_iff g f]
  by_cases e : a=lost b <;> simp [e]

theorem gap (a : Slot) :
    (Static.value (Static.base (G q.1)) (port q a)=1 ↔ a=lost b) ∧
    (Plain.spare (G q.1) (port q a) ↔ a=lost b) := by
  have v := vertex_at g f a
  have x := (g.link _ _ v).2.2.2
  rw [reverse_iff g f,not_ne_iff] at x
  rw [Plain.spare_iff (g.link _),Shores.hole,and_iff_right v,reverse_iff g f,not_ne_iff]
  exact ⟨x,Iff.rfl⟩

theorem unique_gap (i : Corner) : ∃! a, ¬∃ w, useSecond (first G q a) i w := by
  simp_rw [exists_iff g f,not_ne_iff]
  exact ⟨_,rfl,fun _ e => e⟩

theorem completed (a : Slot) :
    replies (first G q a) ∧ ∀ w, validReply (first G q a) w →
      (Cut.tag w=false ↔ a=lost b) ∧
      Plain.back (pair (G q.1) w)=Plain.back (first G q a) := by
  have v := vertex_at g f a
  have e : ∀ w, validReply (first G q a) w ↔ Plain.answer (G q.1) (port q a) w := by
    intro w
    rw [validReply,(read g f a).1,(read g f a).2]
  constructor
  · unfold replies
    by_cases z : Stars.live (G q.1) (port q a)
    · obtain ⟨w,h⟩ := z;exact ⟨w,(e _).mpr (Or.inl h)⟩
    · exact ⟨_,(e _).mpr (Or.inr ⟨⟨v,z⟩,rfl⟩)⟩
  · intro w p
    have t := Plain.once ((e w).mp p)
    refine ⟨?_,?_⟩
    · have k := t.2.2.trans (reverse_iff g f a)
      exact (by decide : ∀ x : Bool, x=false ↔ ¬x=true) (Cut.tag w) |>.trans
        ((not_congr k).trans not_ne_iff)
    · rw [(clean g f a).2.1,Plain.back,pairFst_pair,pairSnd_pair,t.1]

def sectionAt (G : W → W) (q : Query) (i : Corner) (s : Bool) :=
  Finset.univ.filter fun a : Slot => Plain.occupied (G q.1) (port q a) i s

theorem counts (i : Corner) :
    (sectionAt G q i false).card=4 ∧ (sectionAt G q i true).card=3 := by
  have all : sectionAt G q i false=Finset.univ := by
    ext a
    rw [sectionAt,Finset.mem_filter]
    exact ⟨And.left,fun ha => ⟨ha,show ∃ w, Plain.firstRoute (G q.1) (port q a) i w from
      ⟨_,(clean g f a).1 i⟩⟩⟩
  have subset : sectionAt G q i true=Finset.univ.erase (lost b) := by
    ext a
    have h : Plain.occupied (G q.1) (port q a) i true ↔ a≠lost b :=
      (second_iff (g.link _) _ i).trans (reverse_iff g f a)
    simp only [sectionAt,Finset.mem_filter,Finset.mem_univ,true_and,h,Finset.mem_erase,and_true]
  rw [all,subset,Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp [Slot]

def current (G : W → W) (q : Query) (i : Corner) (j : ℤ) : Rail :=
  fun s => decide (j=0) && decide ((sectionAt G q i s).card%2=1)

theorem measured (i : Corner) : current G q i=charge := by
  obtain ⟨u,v⟩ := counts g f i
  funext j s
  cases s <;> simp [current,charge,u,v]

end
end Elevator.Reverse
#print axioms Elevator.Reverse.quick_first
#print axioms Elevator.Reverse.clean
#print axioms Elevator.Reverse.blank_iff
#print axioms Elevator.Reverse.gap
#print axioms Elevator.Reverse.unique_gap
#print axioms Elevator.Reverse.completed
#print axioms Elevator.Reverse.measured
