import RingFrame
import RingHistory

/-!
A condition with no time axis. Quantify only over live jobs, so a
job that never had a positive reply cannot be counted as a loss.
The same fixed two-bit AND rule serves every live site locally,
independently of y, a and the two semantic support flags.
-/
namespace Elevator.Circuit
open Complexity BarrierRoundTrip
open scoped Classical
noncomputable section

def rule (z : Port) := z.1 && z.2
def compatibleEverywhere (G : W → W) (y a : W) (d : Policy) :=
  ∀ z∈ports y a, ∀ u∈ports y a, Stars.live (G y) (key a (d u) z)
def activeWalk (G : W → W) (y a : W) (σ : Port → Port) (d : Policy) :=
  ∀ z∈ports y a, ∀ n : ℕ, σ^[n] z∈ports y a →
    Stars.live (G y) (key a (d (σ^[n] z)) z)

theorem no_order {G : W → W} {y a : W} {σ : Port → Port} (c : cycle σ) (d : Policy) :
    activeWalk G y a σ d ↔ compatibleEverywhere G y a d := by
  constructor
  · intro all z p u q
    obtain ⟨n,rfl⟩ := c z u
    exact all z p n q
  · exact fun h z p n q => h z p _ q

variable {G : W → W} {y a : W} (g : Compile G) (s : Static.valid y a)
include g s

theorem easy_rule : area G y a rule := by
  intro z h
  obtain ⟨b,p⟩ := (supported g s _).mp h
  obtain ⟨yes,good⟩ := (physical g s b z).mp p
  apply (physical g s _ _).mpr
  constructor
  · have e := (by decide : ∀ z : Port, ∀ b : Bool,
        z≠Middle.lost b → rule z=false ∨ rule z=b) z b good
    rcases e with e|e
    · rw [e];exact base_seen s
    · rw [e];exact yes
  · exact (by decide : ∀ z : Port, z≠Middle.lost (rule z)) z

theorem classification :
    (completeAt y a ↔ compatibleEverywhere G y a rule) ∧
    (completeAt y a ↔ ∃ d, compatibleEverywhere G y a d) := by
  have from_all {d : Policy} (p : compatibleEverywhere G y a d) : completeAt y a := by
    have v : diagPort false∈ports y a := (supported g s _).mpr
      ⟨_,(diagonal g s false false).mpr ⟨base_seen s,rfl⟩⟩
    apply (at_address s).2.2.mpr
    exact ⟨d (diagPort false),((physical g s _ _).mp (p _ v _ v)).1,
      fun z q => ((physical g s _ _).mp (p _ q _ v)).2⟩
  have to_rule (p : completeAt y a) : compatibleEverywhere G y a rule := by
    intro z q u v
    obtain ⟨w,h,e⟩ := ((physical g s _ _).mp (easy_rule g s _ v)).1
    have mark : rule u=false := e.symm.trans ((cuts s).2.2.2.mp p w h)
    have other := easy_rule g s _ q
    obtain ⟨x,h,t⟩ := ((physical g s _ _).mp other).1
    have base : rule z=false := t.symm.trans ((cuts s).2.2.2.mp p x h)
    rw [mark,← base]
    exact other
  exact ⟨⟨to_rule,from_all⟩,fun h => ⟨_,to_rule h⟩,fun ⟨_,p⟩ => from_all p⟩

/- Every individually successful policy, even one that sees the
whole board, sends the two diagonal requests to opposite directions.
The original live request from either diagonal cannot be carried to
the other while preserving its two payload bits. -/
theorem cross_obligation (h : twoSides y a) (d : Policy) (each : area G y a d) (b : Bool) :
    let z := diagPort b
    let z' := diagPort (!b)
    d z=b ∧ d z'=(!b) ∧ z∈ports y a ∧ z'∈ports y a ∧
    Stars.live (G y) (key a (d z) z) ∧ Stars.live (G y) (key a (d z') z') ∧
    Thread.escapes (G y) (sheet (d z) (d z')) (key a (d z) z) := by
  have m (u : Port) := (one_side g s h false).1 u
  have f (t : Bool) : d (diagPort t)=t := ((diagonal g s _ _).mp (each _ (m _))).2
  refine ⟨f _,f _,m _,m _,each _ (m _),each _ (m _),?_⟩
  rw [step_iff g s h,f,f]
  exact ⟨by cases b <;> decide,rfl⟩

theorem chain {σ : Port → Port} (c : cycle σ) (d : Policy) (each : area G y a d)
    (fail : ¬completeAt y a) (b : Bool) :
    let z := diagPort b
    ∃ n, (∀ i≤n, Stars.live (G y) (along σ d z i (key a b z))) ∧
      (∀ w, Stars.edge (G y) (key a b z) w →
        ∀ v, ¬Stars.edge (G y) (along σ d z (n+1) (key a b z)) v) ∧
      Plain.spare (G y) (along σ d z (n+1) (key a b z)) := by
  have t := not_not.mp (mt (at_address s).1.mpr fail)
  obtain ⟨n,p,late,_⟩ := selected g s t c each b
  obtain ⟨_,_,_,gone,spare,_⟩ := literal_loss g s t b
  dsimp only
  refine ⟨n,fun i le => (p i le).2,?_,?_⟩
  · rw [late];exact gone
  · rw [late];exact spare

omit s in
theorem same_circle :
    {y : W | ∃ a, Static.valid y a ∧ compatibleEverywhere G y a rule}=closed := by
  ext u
  exact ⟨fun ⟨a,v,p⟩ => ⟨a,(classification g v).1.mpr p⟩,
    fun ⟨a,t⟩ => ⟨a,t.1,(classification g t.1).1.mp t⟩⟩

end
end Elevator.Circuit
#print axioms Elevator.Circuit.easy_rule
#print axioms Elevator.Circuit.classification
#print axioms Elevator.Circuit.cross_obligation
#print axioms Elevator.Circuit.chain
#print axioms Elevator.Circuit.same_circle
