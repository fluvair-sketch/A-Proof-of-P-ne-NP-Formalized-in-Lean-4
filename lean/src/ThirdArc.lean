import LiftFinish
import Mathlib.Data.Finset.Lattice.Fold

/-! Reusing the actual six-layout obstruction. The two observations
must preserve the same four consecutive layouts, not merely two
possibly different four-layout arcs. -/
namespace Elevator.Third.Arc
open scoped Classical
noncomputable section
variable {A B : Type} {k : ℕ} {Q : Family} (scene : Scene k Q)

def meet (f : World → A) (g : World → B) (w : World) :=
  blockOf f (f w) ∩ blockOf g (g w)

theorem narrower {U V : Set World} (sub : V⊆U) (p : containsArc V) : containsArc U := by
  obtain ⟨w,q⟩ := p
  exact ⟨w,q.trans sub⟩

include scene in
theorem criterion (f : World → A) (g : World → B) :
    (∃ w, locked Q (meet f g w)) ↔ ∃ u, flatAt f u ∧ flatAt g u := by
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨u,t⟩ := (lock_iff scene _).mp h
    obtain ⟨e,_⟩ := (in_arc _ _).mp t
    have a : f u=f w := e.1
    have b : g u=g w := e.2
    refine ⟨u,(constant_arc _ _).mpr ?_,(constant_arc _ _).mpr ?_⟩
    · rw [a];exact fun x hx => (t hx).1
    · rw [b];exact fun x hx => (t hx).2
  · rintro ⟨u,s,r⟩
    exact ⟨u,(lock_iff scene _).mpr ⟨u,fun _ hx =>
      ⟨(constant_arc _ _).mp s hx,(constant_arc _ _).mp r hx⟩⟩⟩

def history (H : ℕ → World → A) (t : ℕ) (w : World) :=
  fun j : Fin t => H j.val w

theorem flat_history (H : ℕ → World → A) (t : ℕ) (w : World) :
    flatAt (history H t) w ↔ ∀ j<t, flatAt (H j) w := by
  constructor
  · rintro ⟨p,q,r⟩ j l
    exact ⟨congrFun p ⟨j,l⟩,congrFun q ⟨j,l⟩,congrFun r ⟨j,l⟩⟩
  · intro h
    exact ⟨funext fun j => (h j.val j.isLt).1,funext fun j => (h j.val j.isLt).2.1,
      funext fun j => (h j.val j.isLt).2.2⟩

include scene in
theorem update (H : ℕ → World → A) (t : ℕ) :
    (∃ w, locked Q (meet (history H t) (H t) w)) ↔ ∃ u, ∀ j≤t, flatAt (H j) u := by
  rw [criterion scene]
  apply exists_congr
  intro u
  rw [flat_history]
  exact ⟨fun ⟨a,b⟩ j le => le.eq_or_lt.elim (fun e => e.symm ▸ b) (a j),
    fun h => ⟨fun j l => h j l.le,h _ le_rfl⟩⟩

/- Each observable may have been chosen as a function of the
previous observations. The conclusion fixes an arc for all time. -/
include scene in
theorem throughout (H : ℕ → World → A) :
    (∀ t, ∃ w, locked Q (meet (history H t) (H t) w)) ↔ ∃ u, ∀ j, flatAt (H j) u := by
  simp only [update scene]
  constructor
  · intro h
    by_contra! none
    choose failure atFail using none
    obtain ⟨u,all⟩ := h (Finset.univ.sup failure)
    exact atFail u (all (failure u) (Finset.le_sup (f:=failure) (Finset.mem_univ u)))
  · rintro ⟨u,ok⟩ t
    exact ⟨u,fun j _ => ok j⟩

def single (b : Bool) (w : World) := decide (w=(0,b))
def start : World := (1,true)
theorem opposite : ¬∃ u, flatAt (single false) u ∧ flatAt (single true) u := by
  unfold flatAt
  decide

include scene in
theorem counter :
    locked Q (blockOf (single false) (single false start)) ∧
    locked Q (blockOf (single true) (single true start)) ∧
    (∀ w, ¬locked Q (meet (single false) (single true) w)) ∧
    adapt (fun w => (single false w,single true w)) := by
  refine ⟨(lock_iff scene _).mpr ⟨(1,true),?_⟩,(lock_iff scene _).mpr ⟨(1,false),?_⟩,
    fun w t => opposite ((criterion scene _ _).mp ⟨w,t⟩),?_⟩
  · rw [in_arc];exact ⟨rfl,rfl,rfl,rfl⟩
  · rw [in_arc];exact ⟨rfl,rfl,rfl,rfl⟩
  · by_contra fail
    obtain ⟨u,a,b,c⟩ := (strategy _).mp fail
    exact opposite ⟨u,⟨congrArg Prod.fst a,congrArg Prod.fst b,congrArg Prod.fst c⟩,
      congrArg Prod.snd a,congrArg Prod.snd b,congrArg Prod.snd c⟩

end
end Elevator.Third.Arc
#print axioms Elevator.Third.Arc.criterion
#print axioms Elevator.Third.Arc.throughout
#print axioms Elevator.Third.Arc.counter
