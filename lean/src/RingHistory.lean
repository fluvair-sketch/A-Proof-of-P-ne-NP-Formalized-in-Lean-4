import RingCases

/-!
No observer is given a private copy of the witness. The phase is read
from the header of an actual full-length record. A single board may
or may not work for all such records. A common sequence of observed
answers is weaker than a single board.
-/
namespace Elevator.Circuit
open Complexity BarrierRoundTrip OpenRail RingPlay
open scoped Classical
noncomputable section

def sharedRing (y a : W) (n : ℕ) :=
  ∃ x r, ∀ w, uniformPath y a w → RingPlay.Valid n (phase w) x r

def logs (u : ReturnChoice.Script) (s : Seed) (b : Bool) (n : ℕ) :=
  ∀ m, 0<m → m≤n → logLine (ReturnChoice.choose u) s n b (u m).1 (u m).2 =
    ReturnChoice.reply u s m

def allHistories (y a : W) :=
  Static.valid y a ∧ ∃ center, uniformPath y a center ∧
    ∀ u : ReturnChoice.Script, ReturnChoice.allowed u → ∀ s : Seed, ∀ n : ℕ, 0<n →
      logs u s (phase center) n ∧
      ∀ w, uniformPath y a w →
        RingPlay.Valid n (phase w) (RingPlay.wire (ReturnChoice.choose u) s n (phase center))
          (rung (ReturnChoice.choose u) s)

theorem same_direction {n : ℕ} {x : ℤ → TwistSeal.Rail} {r : ℤ → Bool} {a b : Bool}
    (h : RingPlay.Valid n a x r) (k : RingPlay.Valid n b x r) : a=b := by
  cases a <;> cases b
  · rfl
  · exact (RingPlay.no_joint h k).elim
  · exact (RingPlay.no_joint k h).elim
  · rfl

theorem history_iff (y a : W) : allHistories y a ↔ completeAt y a := by
  constructor
  · rintro ⟨s,u,p,all⟩
    let f : ReturnChoice.Script := fun _ => (0,false)
    have ok : ReturnChoice.allowed f := by
      intro n _
      change -(n:ℤ)≤0 ∧ (0:ℤ)≤n
      omega
    have law := (all f ok (false,false) 1 (by decide)).2
    apply (full_iff y a).mp
    exact ⟨s,u,p,fun v q => (join s p.1 q.1).mpr (same_direction (law u p) (law v q))⟩
  · intro c
    obtain ⟨s,w,p,h⟩ := (full_iff y a).mpr c
    refine ⟨s,w,p,fun u hu seed n hn => ⟨?_,?_⟩⟩
    · exact fun i lo hi => ReturnChoice.all_past _ hu _ _ lo hi
    · intro v q
      have e := (join s p.1 q.1).mp (h v q)
      rw [← e]
      exact RingPlay.valid _ _ _ hn _

theorem one_ring {y a : W} (s : Static.valid y a) (n : ℕ) (hn : 0<n) :
    sharedRing y a n ↔ completeAt y a := by
  constructor
  · rintro ⟨x,r,ok⟩
    have p := (keep s (first s)).1
    exact (full_iff y a).mp ⟨s,_,p,fun w q =>
      (join s p.1 q.1).mpr (same_direction (ok _ p) (ok _ q))⟩
  · intro h
    let m : Mask := fun _ => false
    let k : Seed := (false,false)
    refine ⟨RingPlay.wire m k n false,rung m k,fun w hw => ?_⟩
    rw [(cuts s).2.2.2.mp h w hw.1]
    exact RingPlay.valid _ _ _ hn _

/-- The two genuine SAT words are chosen before the observer, seed
and horizon. They return to the same address. Their two legal
histories give identical replies at all asked sites. -/
theorem hidden {y a : W} (s : Static.valid y a) (bad : ¬completeAt y a) :
    ∃ u v, uniformPath y a u ∧ uniformPath y a v ∧ phase u=false ∧ phase v=true ∧
      u.length=v.length ∧ Stars.owner y u=a ∧ Stars.owner y v=a ∧
      (∀ n, 0<n → ¬sharedRing y a n) ∧
      ∀ f : ReturnChoice.Script, ReturnChoice.allowed f → ∀ z : Seed, ∀ n : ℕ, 0<n →
        let m := ReturnChoice.choose f
        let x := RingPlay.wire m z n (phase u)
        let x' := RingPlay.wire m z n (phase v)
        RingPlay.Valid n (phase u) x (rung m z) ∧ RingPlay.Valid n (phase v) x' (rung m z) ∧
        (∀ j, 0<j → j≤n →
          logLine m z n (phase u) (f j).1 (f j).2=logLine m z n (phase v) (f j).1 (f j).2) ∧
        (∀ d, x n d=x' n d ↔ d=m n) := by
  have both := not_not.mp (mt (at_address s).1.mpr bad)
  obtain ⟨l,p,e⟩ := both false
  obtain ⟨r,q,g⟩ := both true
  obtain ⟨i,i0,_⟩ := keep s p
  obtain ⟨j,j0,_⟩ := keep s q
  have a0 := i0.trans e
  have a1 := j0.trans g
  refine ⟨_,_,i,j,a0,a1,i.2.trans j.2.symm,returns s i.1,returns s j.1,
    fun n hn => mt (one_ring s n hn).mp bad,?_⟩
  intro f ok seed n hn m x x'
  refine ⟨RingPlay.valid _ _ _ hn _,RingPlay.valid _ _ _ hn _,fun v lo hi => ?_,?_⟩
  · exact (ReturnChoice.all_past f ok seed _ lo hi).trans (ReturnChoice.all_past f ok seed _ lo hi).symm
  · unfold x x'
    rw [a0,a1]
    exact RingPlay.one_difference _ _ _ hn

theorem uncut_class : {y : W | ∃ a, allHistories y a}=closed := by
  ext y;exact exists_congr fun a => history_iff _ _

end
end Elevator.Circuit
#print axioms Elevator.Circuit.history_iff
#print axioms Elevator.Circuit.one_ring
#print axioms Elevator.Circuit.hidden
#print axioms Elevator.Circuit.uncut_class
