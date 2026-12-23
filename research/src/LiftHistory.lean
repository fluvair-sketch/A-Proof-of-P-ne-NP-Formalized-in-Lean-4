import LiftRoot

/-! The original dynamic point-observer histories and the original
Möbius closure are attached to the SAME forced parents. One literal
child witness survives every stage and every legal script. -/
namespace Elevator
open LivePairs LiveFork ForkCover FixedTests
open DoubleRail Counterplay OpenRail RingPlay ReturnChoice
open scoped Classical
noncomputable section

def roster (Q : Family) (W0 : Set World) (b : Spec) : Set Query :=
  {q | ∃ w ∈ W0, Q w b=q}

def varied (W0 : Set World) (b : Spec) :=
  ∀ d : Bool, ∃ w ∈ W0, b (serial w)=d

def survives (q : Query) (b : Bool) :=
  ∃ w : W, Follow.Ext (child q b) w ∧
    (∀ (A : Counterplay.Observer) (n : ℕ),
      let X := half (lane (Counterplay.ask A)) n b
      HiddenPhase.history q n X ∧ Boundary.total X (2*n+2)=b ∧
      ∀ j≤n, DoubleRail.read X (Counterplay.ask A j) = Counterplay.answer (Counterplay.ask A) j) ∧
    ∀ (u : ReturnChoice.Script), ReturnChoice.allowed u →
      ∀ s : Seed, ∀ n : ℕ, 0<n →
        let x := RingPlay.wire (ReturnChoice.choose u) s n b
        Valid n b x (rung (ReturnChoice.choose u) s) ∧
        (∀ a, x n a = x (-(n:ℤ)-1) (!a)) ∧
        ∀ j, 0<j → j≤n → logLine (ReturnChoice.choose u) s n b (u j).1 (u j).2 =
          ReturnChoice.reply u s j

theorem survivor {q : Query} {b : Bool} (h : Forced q b) : survives q b := by
  obtain ⟨w,e⟩ := (h.2 b).mpr rfl
  refine ⟨w,e,fun A n => ?_,fun u ok s n hn => ?_⟩
  · have truth := HiddenPhase.realize (q:=q) (b:=b) ⟨w,e⟩ (lane (Counterplay.ask A)) n
    exact ⟨truth,HiddenPhase.phase truth h,(Counterplay.all_histories A n b).2.2⟩
  · have ring := RingPlay.valid (ReturnChoice.choose u) s n hn b
    exact ⟨ring,ring.1,fun _ hm le => ReturnChoice.all_past _ ok s b hm le⟩

variable {k : ℕ} {Q : Family} (r : Scene k Q)
include r
theorem mixed_at (W0 : Set World) (b : Spec) :
    mixed (roster Q W0 b) ↔ varied W0 b := by
  constructor
  · intro both d
    obtain ⟨p,⟨w,h,rfl⟩,a⟩ := both d
    exact ⟨w,h,(a.2 _).mp (((r.truth w b).2 _).mpr rfl)⟩
  · intro all d
    obtain ⟨w,h,e⟩ := all d
    exact ⟨_,⟨w,h,rfl⟩,e ▸ r.truth w b⟩

theorem bridge (W0 : Set World) (b : Spec) (j n : ℕ) (hn : 0<n) :
    (HiddenPhase.dynamic (roster Q W0 b) j ↔ varied W0 b) ∧
    (¬RingBridge.commonRing (roster Q W0 b) n ↔ varied W0 b) := by
  rw [HiddenPhase.mixed_iff,RingBridge.common_iff _ hn,no_common_iff,mixed_at r]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem protocols (w : World) (b : Spec) : survives (Q w b) (b (serial w)) :=
  survivor (r.truth _ _)

theorem at_every_door (d : Door) (j n : ℕ) (hn : 0<n) :
    HiddenPhase.dynamic (roster Q Set.univ (here d)) j ∧
    ¬ RingBridge.commonRing (roster Q Set.univ (here d)) n := by
  have mixed : varied Set.univ (here d) := by
    intro t
    cases t
    · refine ⟨(d+1,false),Set.mem_univ _,?_⟩
      rw [here,named]
      exact decide_eq_false ((by decide : ∀ k : Door, k+1≠k) d)
    · exact ⟨(d,false),Set.mem_univ _,(named _ _).trans (decide_eq_true rfl)⟩
  have e := bridge r Set.univ (here d) j n hn
  exact ⟨e.1.mpr mixed,e.2.mpr mixed⟩

/-- Two worlds with opposite orientations may share a meeting door;
three worlds with one orientation may require every meeting door. -/
theorem independent (d : Door) (j n : ℕ) (hn : 0<n) :
    let one : Set World := {w | w.1=d}
    let flat : Set World := {w | w.2=false}
    (∀ w∈one, w.1=d) ∧
    HiddenPhase.dynamic (roster Q one orientation) j ∧
    ¬ RingBridge.commonRing (roster Q one orientation) n ∧
    (∀ a : Door, ∃ w∈flat, w.1=a) ∧
    RingBridge.commonRing (roster Q flat orientation) n := by
  let one : Set World := {w | w.1=d}
  let flat : Set World := {w | w.2=false}
  have twist : varied one orientation :=
    fun b => ⟨(d,b),rfl,by rw [orientation,named]⟩
  have uniform : ¬varied flat orientation := by
    intro h
    obtain ⟨w,h,e⟩ := h true
    rw [orientation,named] at e
    exact Bool.false_ne_true ((show w.2=false from h).symm.trans e)
  have e := bridge r one orientation j n hn
  exact ⟨fun _ h => h,e.1.mpr twist,e.2.mpr twist,fun a => ⟨(a,false),rfl,rfl⟩,
    Classical.byContradiction fun hit => uniform ((bridge r flat orientation j n hn).2.mp hit)⟩

end
end Elevator
#print axioms Elevator.survivor
#print axioms Elevator.bridge
#print axioms Elevator.at_every_door
#print axioms Elevator.independent
