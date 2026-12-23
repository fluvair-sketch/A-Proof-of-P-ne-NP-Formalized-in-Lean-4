import LiftArc
import LiftTest

/-! The decision tree takes the actual public report as an input.
The second move can use that report and the full first feedback.
A constant four-vertex path is necessary and sufficient for failure. -/
namespace Elevator
open LivePairs LiveFork FixedTests
open scoped Classical
noncomputable section
variable {Y : Type}

def adapt (f : World → Y) :=
  ∃ (first : Y → Door) (next : Y → Venue → Door), ∀ w,
    first (f w)=w.1 ∨ next (f w) (room w (first (f w)))=w.1

def blockOf (f : World → Y) (y : Y) : Set World := {w | f w=y}

def flatAt (f : World → Y) (w : World) :=
  f w=f (turn w) ∧ f (turn w)=f (turn (turn w)) ∧ f (turn (turn w))=f (flip w)

theorem constant_arc (f : World → Y) (w : World) :
    flatAt f w ↔ ↑(arc w) ⊆ blockOf f (f w) := by
  rw [in_arc]
  change _ ↔ f w=f w ∧ f (turn w)=f w ∧ f (turn (turn w))=f w ∧ f (flip w)=f w
  exact ⟨fun ⟨a,b,c⟩ => ⟨rfl,a.symm,(a.trans b).symm,(a.trans (b.trans c)).symm⟩,
    fun ⟨_,a,b,c⟩ => ⟨a.symm,a.trans b.symm,b.trans c.symm⟩⟩

theorem by_report (f : World → Y) : adapt f ↔ ∀ y, two (blockOf f y) := by
  constructor
  · rintro ⟨a,b,works⟩ y
    refine ⟨a y,b y,fun w eq => ?_⟩
    change f w=y at eq
    subst y
    exact works w
  · intro h
    unfold two at h
    choose a b hit using h
    exact ⟨a,b,fun w => hit (f w) w rfl⟩

theorem strategy (f : World → Y) : ¬adapt f ↔ ∃ w, flatAt f w := by
  rw [by_report]
  push Not
  constructor
  · rintro ⟨y,fail⟩
    obtain ⟨w,sub⟩ := (arc_iff _).mp ((best _).mpr fail)
    have e : f w=y := ((in_arc _ _).mp sub).1
    exact ⟨w,(constant_arc _ _).mpr (e.symm ▸ sub)⟩
  · rintro ⟨w,flat⟩
    exact ⟨_,(best _).mp ((arc_iff _).mpr ⟨w,(constant_arc _ _).mp flat⟩)⟩

theorem use_phase {f : World → Y} (read : ∃ g : Y → Bool, ∀ w, g (f w)=w.2) :
    adapt f := by
  obtain ⟨g,h⟩ := read
  by_contra fail
  obtain ⟨w,a,_,_⟩ := (strategy _).mp fail
  have eq := congrArg g a
  rw [h,h] at eq
  exact (by decide : ∀ b : Bool, b≠(!b)) w.2 eq

def strip (k : ℕ) (Q : Family) (w : World) := fun b : Spec => EqualReturn.exposed k (Q w b)

theorem agree {k : ℕ} {Q : Family} (h : Scene k Q) (u v : World) :
    strip k Q u=strip k Q v := funext (h.agreement _ _)

theorem feedback (f : World → Y) {k : ℕ} {Q : Family} (s : Scene k Q)
    (j n : ℕ) (hn : 0<n) :
    ¬ adapt f ↔ ∃ y, ∀ d : Door, ∃ v : Venue, v≠0 ∧
      let X := roster Q (after (blockOf f y) d v) orientation
      HiddenPhase.dynamic X j ∧ ¬RingBridge.commonRing X n := by
  rw [by_report]
  push Not
  exact exists_congr fun _ => (best _).symm.trans (obstruction s _ _ _ hn)

namespace Concrete
theorem threshold (n k : ℕ) : adapt (strip k (Q n)) ↔ 3≤k := by
  constructor
  · intro fast
    by_contra! small
    have e := agree ((sharp n k).mpr (by omega))
    exact (strategy _).mpr ⟨(0,false),e _ _,e _ _,e _ _⟩ fast
  · intro le
    obtain ⟨read,h⟩ := phaseReader
    obtain ⟨drop,law⟩ := PNP.TriangleSimulation.signature_refines le
    apply use_phase
    refine ⟨fun x => read (drop (x orientation).1),fun w => ?_⟩
    change read (drop (PNP.TriangleSimulation.signature k (packed (Q n w orientation)))) = _
    rw [law]
    exact h _ _ _

theorem repaired (n k : ℕ) (le : 3≤k) (w : World) (j m : ℕ) (hm : 0<m) :
    let U := blockOf (strip k (Q n)) (strip k (Q n) w)
    ∀ d : Door, ∀ v : Venue, v≠0 →
      let S := roster (Q n) (after U d v) orientation
      direct (after U d v) ∧ ¬HiddenPhase.dynamic S j ∧ RingBridge.commonRing S m := by
  intro U d v ne S
  have ok : direct (after U d v) := by
    apply (after_iff U d v ne).mpr
    refine ⟨w.2,fun a p => ?_⟩
    have same : strip k (Q n) a=strip k (Q n) w := p.1
    have eq : view 3 (Q n a orientation)=view 3 (Q n w orientation) :=
      LivePairs.lower le (congrArg Prod.fst (congrFun same orientation))
    obtain ⟨f,h⟩ := phaseReader
    exact (h n w orientation).symm.trans ((congrArg f eq.symm).trans (h n a orientation))
  have t := retry (scene n) U d v ne j m hm
  exact ⟨ok,fun h => (t.1.mpr h) ok,t.2.mp ok⟩

theorem unbounded (N : ℕ) : ∃ n, N ≤ (form n).encode.length ∧
    ∀ k, (¬ adapt (strip k (Q n)) ↔ k≤2) := by
  have big : N+22 < 2^(N+22) := Nat.lt_two_pow_self
  refine ⟨N+10,?_,fun k => by rw [threshold];omega⟩
  have q : (form (N+10)).encode.length+22=2^(N+22) := (sizes (N+10)).1
  omega
end Concrete
end
end Elevator
#print axioms Elevator.strategy
#print axioms Elevator.feedback
#print axioms Elevator.Concrete.threshold
#print axioms Elevator.Concrete.repaired
#print axioms Elevator.Concrete.unbounded
