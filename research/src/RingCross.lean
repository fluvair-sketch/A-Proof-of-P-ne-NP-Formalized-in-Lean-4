import RingCompile

/-!
A switch has an exact local cost even when the total monodromy is
trivial. All four ports, both directions and all choices of the base
address are represented on one public output formula.
-/
namespace Elevator.Circuit
open Complexity LivePairs FixedTests BarrierRoundTrip
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

def diagPort (b : Bool) : Port := (b,b)
def sheet (b c : Bool) : W → W := if b=c then id else Thread.flip

theorem action (a : W) (z : Port) (b c : Bool) :
    sheet b c (key a b z)=key a c z := by
  cases b <;> cases c <;> rfl

theorem diag_ok : ∀ b c : Bool, diagPort b ≠ Middle.lost c ↔ c=b := by decide
theorem other (b : Bool) : Middle.lost (!b)=diagPort b := by cases b <;> rfl

variable {G : W → W} {y a : W} (g : Compile G) (s : Static.valid y a)

include g s in
theorem supported (z : Port) :
    z∈ports y a ↔ ∃ b, Stars.live (G y) (key a b z) := by
  simp only [ports,Middle.opened,Finset.mem_filter,Finset.mem_univ,true_and,
    Middle.accepts,bit,physical g s]

include g s in
theorem diagonal (b c : Bool) :
    Stars.live (G y) (key a c (diagPort b)) ↔ seen y a b ∧ c=b := by
  rw [physical g s,diag_ok]
  exact and_congr_left fun e => by rw [e]

include g s in
theorem one_side (t : twoSides y a) (b : Bool) :
    (∀ z : Port, z∈ports y a) ∧
    (∀ z : Port, ¬Stars.live (G y) (key a b z) ↔ z=Middle.lost b) ∧
    (∃! z, ¬Stars.live (G y) (key a b z)) := by
  have active (z : Port) : z∈ports y a := by
    rw [ports,(twice_at _ _).mp t]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Middle.free _⟩
  have miss (z : Port) : ¬Stars.live (G y) (key a b z) ↔ z=Middle.lost b := by
    rw [physical g s,and_iff_right (t b),not_ne_iff]
  exact ⟨active,miss,_,(miss _).mpr rfl,fun _ n => (miss _).mp n⟩

include g s in
theorem step_iff (t : twoSides y a) (b c : Bool) (z : Port) :
    Thread.escapes (G y) (sheet b c) (key a b z) ↔ b≠c ∧ z=diagPort b := by
  rw [Thread.escapes,action,physical g s,physical g s,and_iff_right (t b),
    and_iff_right (t c),not_ne_iff]
  exact (by decide : ∀ p q : Bool, ∀ i : Port,
    i≠Middle.lost p ∧ i=Middle.lost q ↔ p≠q ∧ i=diagPort p) b c z

include g s in
theorem one_lost (t : twoSides y a) {b c : Bool} (change : b≠c) :
    ∃! z : Port, Thread.escapes (G y) (sheet b c) (key a b z) :=
  ⟨_,(step_iff g s t _ _ _).mpr ⟨change,rfl⟩,
    fun _ h => ((step_iff g s t _ _ _).mp h).2⟩

/- Actual disappearance of the whole positive fibre, not merely
failure to reuse one proof. The straight witness at the target
remains valid. Its K15 scalar is computed by the original circuit. -/
include g s in
theorem literal_loss (t : twoSides y a) (b : Bool) :
    let source := key a b (diagPort b)
    let target := key a (!b) (diagPort b)
    Thread.flip source=target ∧
    Thread.escapes (G y) Thread.flip source ∧
    (∀ i : Corner, ∃ w, Plain.routed (G y) source i i w) ∧
    (∀ w, Stars.edge (G y) source w → ∀ v, ¬Stars.edge (G y) target v) ∧
    Plain.spare (G y) target ∧ Static.value (Static.base (G y)) source≠1 ∧
    Static.value (Static.base (G y)) target=1 := by
  intro u v
  have f : Thread.flip u=v := rfl
  have live : Stars.live (G y) u := (diagonal g s b b).mpr ⟨t b,rfl⟩
  have dead : ¬Stars.live (G y) v := by
    intro bad
    exact (by decide : ∀ d : Bool, (!d)≠d) b ((diagonal g s b (!b)).mp bad).2
  have l := g.linked y
  have vu : Stars.vertex (G y) u := located g s _ _
  have vv : Stars.vertex (G y) v := located g s _ _
  exact ⟨f,⟨live,by rw [f];exact dead⟩,fun i => (Return.second_iff l _ i).mpr live,
    fun _ _ _ p => dead ⟨_,p⟩,(Plain.spare_iff l v).mpr ⟨vv,dead⟩,
    fun e => ((l u vu).2.2.2.mp e) live,(l v vv).2.2.2.mpr dead⟩

/-- The returned owner is readable on the NEW board. -/
theorem read_key (z : Port) (b : Bool) (w : W) (ok : Stars.edge (G y) (key a b z) w) :
    Stars.owner (G y) w=key a b z ∧ tail (Stars.owner (G y) w)=a := by
  rw [Stars.owned ok]
  exact ⟨rfl,(key_identifies _ _ _).1⟩

end
end Elevator.Circuit
#print axioms Elevator.Circuit.one_side
#print axioms Elevator.Circuit.step_iff
#print axioms Elevator.Circuit.literal_loss
