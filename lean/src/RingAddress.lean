import MiddleExit

/-!
# A single closed fibre, with no privileged cut

The public input is y.  A candidate chooses only one address a.
The records on either side are actual satisfying continuations of
cells on Static.main a.  The first eight bits specify the port.
Closure requires a common port for all *live* continuations at a.
No source CNF or private witness from outside y is consulted.
-/
namespace Elevator.Circuit
open Complexity LivePairs FixedTests SecondExchange BarrierRoundTrip
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

abbrev I := Board.I
def path (y a w : W) := ∃ i j : I,
  Follow.Ext (cell (Static.base y) (Static.main a) i j) w

def initialWord (a : W) := Pinned.easy ++ a
def phase (w : W) := decide (w.take 8 ≠ Pinned.easy)
def fitsAt (y a u v : W) :=
  Stars.owner y u=a ∧ Stars.owner y v=a ∧
    ∃! x, K15Board.cut (phase u) (phase v) (phase v) x

def completeAt (y a : W) :=
  Static.valid y a ∧ ∀ u, path y a u → ∀ v, path y a v → fitsAt y a u v
def rotation (y a : W) :=
  Static.valid y a ∧ ∃ u, path y a u ∧ ∀ v, path y a v → fitsAt y a u v
def reverse (y a : W) :=
  Static.valid y a ∧ ∃ v, path y a v ∧ ∀ u, path y a u → fitsAt y a u v
def somePair (y a : W) :=
  Static.valid y a ∧ ∃ u v, path y a u ∧ path y a v ∧ fitsAt y a u v
def closed : Language := {y | ∃ a, completeAt y a}
def localPair : Language := {y | ∃ a, somePair y a}

theorem init_phase (a : W) : phase (initialWord a)=false := by
  rw [phase,initialWord,List.take_left' Pinned.easy_length];simp

theorem parts (y a : W) (i j : I) {w : W}
    (p : Follow.Ext (cell (Static.base y) (Static.main a) i j) w) :
    (w.take 8)++a=Static.main a i j ∧ (w.take 8).length=8 ∧
    (w.drop 8).take a.length=a := by
  let h := PanelFormula.candidate (Weave.OddCube.add (e.symm i) (e.symm j))
  have l : h.length=8 := PanelFormula.length_candidate _
  obtain ⟨t,eq⟩ := p.2
  change (h++a)++t=w at eq
  rw [← eq,List.append_assoc]
  change ((h++(a++t)).take 8)++a=h++a ∧ _
  rw [← l,List.take_left,List.drop_left,List.take_left]
  exact ⟨rfl,rfl,rfl⟩

theorem diag {y a : W} (s : Static.valid y a) (i : I) :
    Static.main a i i=initialWord a := by
  have h := (parts y a i i (s.2.2 i)).1
  change (initialWord a).take 8++a=_ at h
  rw [initialWord,List.take_left' Pinned.easy_length] at h
  exact h.symm

theorem position {y a w : W} (s : Static.valid y a) (i j : I)
    (p : Follow.Ext (cell (Static.base y) (Static.main a) i j) w) :
    phase w=false ↔ j=i := by
  have h := (parts y a i j p).1
  rw [phase,decide_eq_false_iff_not,not_not]
  constructor
  · intro hit
    apply s.2.1.2.2.1 i
    rw [← h,hit,diag s];rfl
  · rintro rfl
    exact List.append_cancel_right (h.trans (diag s _))

theorem first {y a : W} (s : Static.valid y a) : path y a (initialWord a) :=
  ⟨none,none,s.2.2 _⟩

theorem returns {y a w : W} (s : Static.valid y a) (p : path y a w) :
    Stars.owner y w=a := by
  obtain ⟨i,j,q⟩ := p
  rw [Stars.owner,Stars.address_length (show Stars.vertex y a from s.1)]
  exact (parts y a i j q).2.2

theorem join {y a u v : W} (s : Static.valid y a) (p : path y a u) (q : path y a v) :
    fitsAt y a u v ↔ phase u=phase v := by
  rw [fitsAt,returns s p,returns s q,K15Board.copier];simp

theorem cuts {y a : W} (s : Static.valid y a) :
    somePair y a ∧ (completeAt y a ↔ rotation y a) ∧
    (completeAt y a ↔ reverse y a) ∧
    (completeAt y a ↔ ∀ v, path y a v → phase v=false) := by
  have k := first s
  have equiv : completeAt y a ↔ ∀ v, path y a v → phase v=false := by
    constructor
    · intro all v p
      exact ((join s p k).mp (all.2 _ p _ k)).trans (init_phase _)
    · exact fun all => ⟨s,fun u p v q => (join s p q).mpr ((all _ p).trans (all _ q).symm)⟩
  refine ⟨⟨s,_,_,k,k,(join s k k).mpr rfl⟩,⟨?_,?_⟩,⟨?_,?_⟩,equiv⟩
  · exact fun t => ⟨s,_,k,t.2 _ k⟩
  · rintro ⟨_,u,p,h⟩
    exact equiv.mpr (fun v q => ((join s p q).mp (h _ q)).symm.trans
      (((join s p k).mp (h _ k)).trans (init_phase _)))
  · exact fun t => ⟨s,_,k,fun _ p => t.2 _ p _ k⟩
  · rintro ⟨_,v,p,h⟩
    exact equiv.mpr (fun u q => ((join s q p).mp (h _ q)).trans
      (((join s k p).mp (h _ k)).symm.trans (init_phase _)))

theorem named_at (y a : W) :
    completeAt y a ↔ Static.valid y a ∧ Square 2 (Static.base y) (Static.main a) := by
  constructor
  · intro c
    have s := c.1
    have livePhase := (cuts s).2.2.2.mp c
    refine ⟨s,fun i => ⟨s.2.1.1 i,fun j => ⟨?_,?_⟩⟩,s.2.1.2⟩
    · rintro ⟨w,h⟩
      exact (position s _ _ h).mp (livePhase w ⟨i,j,h⟩)
    · intro e
      subst j
      exact ⟨_,s.2.2 i⟩
  · rintro ⟨s,sq⟩
    apply (cuts s).2.2.2.mpr
    rintro w ⟨i,j,p⟩
    exact (position s _ _ p).mpr (((sq.1 i).2 j).mp ⟨w,p⟩)

theorem same_input : closed=Static.named := by
  ext y
  exact exists_congr fun a => named_at y a

theorem complete : Static.Complete closed := by
  rw [same_input]; exact Static.both_complete.2

theorem fixed_level :
    closed∈SigmaP 2 ∧ (closed∈P ↔ P=NP) ∧ (closed∈NP ↔ NP=coNP) :=
  ⟨complete.1,Static.decision_iff complete,Static.collapse_iff complete⟩

end
end Elevator.Circuit
#print axioms Elevator.Circuit.cuts
#print axioms Elevator.Circuit.same_input
#print axioms Elevator.Circuit.complete
#print axioms Elevator.Circuit.fixed_level
