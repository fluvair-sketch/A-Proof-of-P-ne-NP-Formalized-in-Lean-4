import ThirdTailExact
import ThirdWrap

/-! A single actual transition on any globally correct deterministic
decider. The anchor and two concrete legal rivals are chosen before
the decider. The time of first contact is chosen by that computation. -/
namespace Elevator.Third.Tail
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {n j : ℕ} {M : TM n} {f : CNF}

theorem outcome {L : Language} {x : Bits} {b : Bool} (ok : History.Correct M L)
    (truth : x∈L ↔ b=true) : Verdict M x b := by
  obtain ⟨c,h,halt,yes,no⟩ := ok x
  obtain ⟨j,p⟩ := History.counted h
  refine ⟨j,?_⟩
  rw [show run M x j=c from sim _ p]
  exact ⟨halt,by cases b;exact no (fun t => Bool.false_ne_true (truth.mp t));exact yes (truth.mpr rfl)⟩

theorem ready (sat : f.Satisfiable) (ok : History.Correct M Circuit.closed) :
    ∃! j, arrival M (base f) (cut f) j := by
  have v : Verdict M (base f) false :=
    outcome ok (iff_of_false (closed_no sat) Bool.false_ne_true)
  have w : Verdict M (other f) true := outcome ok (iff_of_true (yes f) rfl)
  exact forced (Nat.zero_lt_of_lt (beyond f)) (bounds f).2.2.1 v w (by decide)

theorem lifespan (sat : f.Satisfiable) (hit : arrival M (base f) (cut f) j) (t : ℕ) :
    Depth.net regular Circuit.closed (base f) M t ↔ t<j := by
  constructor
  · rintro ⟨y,h,p⟩
    by_contra! le
    exact (last_pair sat hit).2.2 ⟨y,h,move M _ _ le p⟩
  · intro lt
    have e := (same_arrival hit (bounds f).2.2.1).1
    exact ⟨_,other_rival sat,(intersection _ _ _ t).mpr (before M e lt)⟩

theorem necessary (sat : f.Satisfiable) (ok : History.Correct M Circuit.closed)
    (hit : arrival M (base f) (cut f) j) : ¬M.halted (run M (base f) j) := by
  have x : Verdict M (base f) false := outcome ok (iff_of_false (closed_no sat) Bool.false_ne_true)
  have y : Verdict M (other f) true := outcome ok (iff_of_true (yes f) rfl)
  exact needs_more (same_arrival hit (bounds f).2.2.1).1 x y (by decide)

def Break (M : TM n) (f : CNF) (j : ℕ) :=
  arrival M (base f) (cut f) j ∧
  (∀ t, Depth.net regular Circuit.closed (base f) M t ↔ t<j) ∧
  (current M (base f) (earlierBoard f) j ∧
    samePast M (base f) (other f) j ∧ ¬Depth.net regular Circuit.closed (base f) M j) ∧
  (read M (base f) j=Γ.one ∧ read M (other f) j=Γ.zero) ∧
  M.reachesIn j (M.initCfg (base f)) (run M (base f) j) ∧
  M.step (run M (base f) j)=some (run M (base f) (j+1)) ∧
  M.reachesIn (j+1) (M.initCfg (base f)) (run M (base f) (j+1)) ∧
  (∀ t, M.halted (run M (base f) t) → j<t)

theorem gate (sat : f.Satisfiable) (ok : History.Correct M Circuit.closed) :
    ∃! j, Break M f j := by
  obtain ⟨t,h,u⟩ := ready sat ok
  have action := necessary sat ok h
  obtain ⟨r,step,l⟩ := on_time M _ _ action
  obtain ⟨prev,next⟩ := same_arrival h (bounds f).2.2.1
  refine ⟨t,⟨h,lifespan sat h,⟨?_,prev,(last_pair sat h).2.2⟩,⟨?_,?_⟩,
    r,step,l,?_⟩,fun t p => u t p.1⟩
  · rw [current,h.1];exact last_cell f
  · rw [read_at,h.1];exact (bounds f).2.2.2.1
  · rw [read_at,next.1];exact (bounds f).2.2.2.2
  · intro s halt
    exact lt_of_not_ge fun le => action (by rw [after _ _ le halt];exact halt)

theorem handoff (sat : f.Satisfiable) (M : TM n) :
    (∀ t, Depth.net regular Circuit.closed (base f) (Walk.wrap M) t ↔ t<cut f) ∧
    (∀ t, cut f≤t → ¬Depth.net regular Circuit.closed (base f) (Walk.wrap M) t) ∧
    (Walk.wrap M).reachesIn (2*(base f).length+4) ((Walk.wrap M).initCfg (base f))
      (Walk.liftCfg M (M.initCfg (base f))) := by
  have e (i) (l : i≤cut f) : pos (Walk.wrap M) (base f) i=i :=
    (Walk.trajectory M _ (by rw [(bounds f).1];omega : i≤(base f).length+1)).1
  have a : arrival (Walk.wrap M) (base f) (cut f) (cut f) :=
    ⟨e _ le_rfl,fun i h => (e _ h.le).trans_lt h⟩
  exact ⟨lifespan sat a,fun t gt p => not_lt.mpr gt ((lifespan sat a t).mp p),Walk.return_as _ _⟩

end
end Elevator.Third.Tail
#print axioms Elevator.Third.Tail.gate
#print axioms Elevator.Third.Tail.handoff
