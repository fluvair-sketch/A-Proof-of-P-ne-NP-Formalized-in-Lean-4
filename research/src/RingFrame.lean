import RingCases

/-! A change of sheet and a change of port labels are distinct
operations. Exactly when the missing labels correspond does a
bijection of the two port sets carry all nonempty fibres.
The explicit control also checks a one-turn word by word return.
-/
namespace Elevator.Circuit
open Complexity BarrierRoundTrip
open scoped Classical
noncomputable section

def relabel (b c : Bool) : Port ≃ Port where
  toFun := shift (b ^^ c)
  invFun := shift (c ^^ b)
  left_inv := (by decide : ∀ b c : Bool, ∀ z : Port, shift (c ^^ b) (shift (b ^^ c) z)=z) _ _
  right_inv := (by decide : ∀ b c : Bool, ∀ z : Port, shift (b ^^ c) (shift (c ^^ b) z)=z) _ _

theorem rebase (b c e : Bool) (z : Port) :
    relabel c e (relabel b c z)=relabel b e z :=
  (by decide : ∀ b c e : Bool, ∀ z : Port,
    shift (c ^^ e) (shift (b ^^ c) z)=shift (b ^^ e) z) _ _ _ _

theorem maps_gap (b c : Bool) : relabel b c (Middle.lost b)=Middle.lost c :=
  (by decide : ∀ b c : Bool, shift (b ^^ c) (Middle.lost b)=Middle.lost c) b c

def carries (G : W → W) (y a : W) (b c : Bool) (R : Port ≃ Port) :=
  ∀ z, Stars.live (G y) (key a b z) → Stars.live (G y) (key a c (R z))

def unchanged (R : Port ≃ Port) := ∀ z, R z=z

def reindexed (σ : Port → Port) (d : Policy) (z : Port) : ℕ → Port
  | 0 => z
  | n+1 => relabel (d (σ^[n] z)) (d (σ^[n+1] z)) (reindexed σ d z n)

theorem rebased (σ : Port → Port) (d : Policy) (z : Port) (n : ℕ) :
    reindexed σ d z n=relabel (d z) (d (σ^[n] z)) z := by
  induction n with
  | zero =>
    change z=shift (d z ^^ d z) z
    rw [Bool.xor_self]
    exact (by decide : ∀ z : Port, z=shift false z) z
  | succ n ih => rw [reindexed,ih,rebase]

def firstBit (z : Port) := z.1

theorem local_rule : (¬common firstBit) ∧
    (∀ b : Bool, ∃ z : Port, firstBit z=b) ∧
    (∀ z, z≠Middle.lost (firstBit z)) ∧
    (∀ z, along square firstBit z 4=id) := by
  refine ⟨?_,fun b => ⟨diagPort b,rfl⟩,by decide,fun z => back _ (cycles.2.2 z).1⟩
  rintro ⟨b,h⟩
  exact Bool.false_ne_true ((h (diagPort false)).trans (h (diagPort true)).symm)

variable {G : W → W} {y a : W} (g : Compile G) (s : Static.valid y a)
    (t : twoSides y a)
include g s t

theorem transport_iff (b c : Bool) (R : Port ≃ Port) :
    carries G y a b c R ↔ R (Middle.lost b)=Middle.lost c := by
  constructor
  · intro h
    let u := R.symm (Middle.lost c)
    have e : R u=Middle.lost c := R.apply_symm_apply _
    by_contra fail
    have a0 : u≠Middle.lost b := fun p => fail ((congrArg R p.symm).trans e)
    exact ((physical g s c _).mp
      (h u ((physical g s b _).mpr ⟨t b,a0⟩))).2 e
  · intro h z live
    refine (physical g s c _).mpr ⟨t c,fun eq => ?_⟩
    exact ((physical g s b _).mp live).2 (R.injective (eq.trans h.symm))

theorem rigid (b c : Bool) {R : Port ≃ Port} (p : unchanged R) :
    carries G y a b c R ↔ b=c := by
  rw [transport_iff g s t,p]
  exact (by decide : ∀ b c : Bool, Middle.lost b=Middle.lost c ↔ b=c) _ _

theorem reindexed_legal (σ : Port → Port) {d : Policy} (p : area G y a d)
    (z : Port) (n : ℕ) :
    let state := key a (d (σ^[n] z)) (reindexed σ d z n)
    Stars.live (G y) state ∧ (σ^[n] z=z → state=key a (d z) z) := by
  intro state
  unfold state
  rw [rebased]
  constructor
  · exact (transport_iff g s t _ _ _).mpr (maps_gap _ _) z
      (p z ((one_side g s t false).1 _))
  · intro e
    rw [e]
    have id (b : Bool) : relabel b b z=z :=
      (by decide : ∀ b : Bool, ∀ z : Port, shift (b ^^ b) z=z) b z
    rw [id]

/- A single witness cannot be reissued at another address. -/
omit g s t in
theorem different_ticket {y a u v : W} {b c : Bool} {r z : Port}
    (p : Stars.edge y (key a b r) u) (q : Stars.edge y (key a c z) v)
    (moved : b≠c ∨ r≠z) : u≠v := by
  rintro rfl
  have eq := Stars.star p q
  have f := congrArg (fun w => atBit w 0) eq
  have x := congrArg (fun w => atBit w 1) eq
  have t := congrArg (fun w => atBit w 2) eq
  exact moved.elim (fun n => n f) (fun n => n (Prod.ext x t))

theorem counterexample :
    area G y a firstBit ∧ ¬common firstBit ∧
    (∀ z, along square firstBit z 4=id) ∧ ¬kept G y a square firstBit ∧
    (∀ z n, Stars.live (G y) (key a (firstBit (square^[n] z)) (reindexed square firstBit z n))) := by
  have p : area G y a firstBit := fun z _ =>
    (physical g s _ _).mpr ⟨t _,local_rule.2.2.1 _⟩
  refine ⟨p,local_rule.1,local_rule.2.2.2,?_,fun z n => (reindexed_legal g s t _ p z n).1⟩
  exact fun h => ((at_address s).1.mp ((coherent g s cycles.1).mpr ⟨_,h⟩)) t

end
end Elevator.Circuit
#print axioms Elevator.Circuit.rigid
#print axioms Elevator.Circuit.reindexed_legal
#print axioms Elevator.Circuit.different_ticket
#print axioms Elevator.Circuit.counterexample
