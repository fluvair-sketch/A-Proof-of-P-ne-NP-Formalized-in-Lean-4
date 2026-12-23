import LiftRetry

/-! A wrong room joins exactly two layouts. The six such unordered
pairs are the edges of a cycle. Three steps project to a full trip
around the three doors, interchanging the two layouts over the start. -/
namespace Elevator
open scoped Classical
noncomputable section

def turn (w : World) : World := (w.1+1,!w.2)
def flip (w : World) : World := (w.1,!w.2)

theorem twist : ∀ w : World, turn (turn (turn w))=flip w ∧
    turn (turn (turn (turn (turn (turn w)))))=w ∧ flip w≠w := by decide

theorem neighbours : ∀ u v : World, u≠v →
    ((∃ d, room u d≠0 ∧ room u d=room v d) ↔ turn u=v ∨ turn v=u) := by decide

theorem pair_at : ∀ (d : Door) (s : Bool),
    room (d+1,s) d≠0 ∧ room (d+1,s) d=room (d+2,!s) d ∧ d+1≠d+2 := by decide

theorem pair_only : ∀ (d : Door) (u v : World),
    room u d≠0 → room u d=room v d → u.1≠v.1 →
    ∃ s : Bool, (u=(d+1,s) ∧ v=(d+2,!s)) ∨
      (v=(d+1,s) ∧ u=(d+2,!s)) := by
  simp only [Bool.exists_bool]
  decide

def bad (U : Set World) (d : Door) := ∃ v : Venue, v≠0 ∧ ¬direct (after U d v)
def edge (U : Set World) (d : Door) := ∃ s : Bool, (d+1,s)∈U ∧ (d+2,!s)∈U

theorem fork_iff (U : Set World) (d : Door) : bad U d ↔ edge U d := by
  constructor
  · rintro ⟨v,hv,no⟩
    unfold direct at no
    rw [constant_iff _ (fun w => w.1)] at no
    push Not at no
    obtain ⟨p,hp,q,hq,diff⟩ := no
    obtain ⟨s,cs⟩ := pair_only d p q (hp.2.symm ▸ hv) (hp.2.trans hq.2.symm) diff
    rcases cs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨s,hp.1,hq.1⟩
    · exact ⟨s,hq.1,hp.1⟩
  · rintro ⟨s,p,q⟩
    obtain ⟨a,e,ne⟩ := pair_at d s
    refine ⟨_,a,?_⟩
    rintro ⟨i,all⟩
    exact ne ((all _ ⟨p,rfl⟩).symm.trans (all _ ⟨q,e.symm⟩))

def arc (w : World) : Finset World := {w,turn w,turn (turn w),flip w}
theorem four : ∀ w : World, (arc w).card=4 := by decide
def containsArc (U : Set World) := ∃ w, ↑(arc w) ⊆ U
theorem in_arc (U : Set World) (w : World) :
    ↑(arc w) ⊆ U ↔ w∈U ∧ turn w∈U ∧ turn (turn w)∈U ∧ flip w∈U := by
  simp [arc,Set.insert_subset_iff]

theorem every_start : ∀ w : World, ∀ d : Door, edge (↑(arc w)) d := by
  unfold edge;decide

theorem three_edges (U : Set World) : (∀ d, edge U d) ↔ containsArc U := by
  constructor
  · intro h
    obtain ⟨a,a1,a2⟩ := h 0
    obtain ⟨b,b1,b2⟩ := h 1
    obtain ⟨c,c1,c2⟩ := h 2
    unfold containsArc
    simp only [in_arc]
    cases a <;> cases b <;> cases c
    · exact ⟨(0,false),c1,c2,b1,b2⟩
    · exact ⟨(2,false),b1,b2,a1,a2⟩
    · exact ⟨(1,false),a1,a2,b2,c2⟩
    · exact ⟨(0,true),c1,a1,a2,b2⟩
    · exact ⟨(0,false),c1,a1,a2,b2⟩
    · exact ⟨(1,true),a1,a2,b2,c2⟩
    · exact ⟨(2,true),b1,b2,a1,a2⟩
    · exact ⟨(0,false),b2,a1,a2,c1⟩
  · rintro ⟨w,sub⟩ d
    obtain ⟨s,l,r⟩ := every_start w d
    exact ⟨s,sub l,sub r⟩

theorem arc_iff (U : Set World) : cost U=5 ↔ containsArc U := by
  rw [best,second,← three_edges]
  push Not
  exact forall_congr' fun d => fork_iff U d

theorem minimum (U : Finset World) (h : cost (↑U)=5) : 4≤U.card := by
  obtain ⟨w,sub⟩ := (arc_iff _).mp h
  rw [← four w]
  exact Finset.card_le_card (show arc w ⊆ U from fun _ h => sub h)

theorem minimal (w : World) : cost (↑(arc w))=5 ∧
    ∀ U : Finset World, U ⊂ arc w → two (↑U) := by
  refine ⟨(arc_iff _).mpr ⟨w,Set.Subset.rfl⟩,fun U sub => ?_⟩
  by_contra no
  have small := Finset.card_lt_card sub
  rw [four] at small
  exact (not_le.mpr small) (minimum U ((best _).mpr no))

theorem time_twist {k : ℕ} {Q : Family} (s : Scene k Q)
    (U : Set World) (j n : ℕ) (hn : 0<n) :
    containsArc U ↔ ∀ d : Door, ∃ v : Venue, v≠0 ∧
      let X := roster Q (after U d v) orientation
      HiddenPhase.dynamic X j ∧ ¬RingBridge.commonRing X n :=
  (arc_iff _).symm.trans (obstruction s U j n hn)

end
end Elevator
#print axioms Elevator.neighbours
#print axioms Elevator.twist
#print axioms Elevator.arc_iff
#print axioms Elevator.minimal
#print axioms Elevator.time_twist
