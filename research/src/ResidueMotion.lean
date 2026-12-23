import ResiduePublic

/-! Relative experiment on the literal panels. The only oracle
dependency is the designated second sign at each time slot. Both
strands occupy the old high seats. The geometric formula uses the
decoded public panel alone. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}

open Spot.Free (board)
open Turns (weave circuit locate read)
open Coherence.High (strand delta clear active)
open Spot.Ordered.Screen (advance angular slide)
open B2 (Diagram)

def diagram (A : BooleanOracle) (z : W) :=
  weave (depthAt z) (openCell A (decode z))
def path (A : BooleanOracle) (z : W) :=
  circuit (decode z) (depthAt z) (openCell A (decode z))
def turns (A : BooleanOracle) (z : W) := count A (decode z)
def fox (A : BooleanOracle) : Language := {z | B2.coloured (B2.exp (diagram A z))}
def nonzero (A : BooleanOracle) : Language := {z | B2.exp (diagram A z)≠0}

theorem visible (A : BooleanOracle) (z : W) :
    B2.links (B2.exp (diagram A z)) (turns A z) ∧
    (z∈parityBoard A ↔ turns A z%2=1) ∧
    (z∈fox A ↔ turns A z%3=0) := by
  refine ⟨(Turns.populations _ _).2,?_,rule A (decode z)⟩
  exact decide_eq_true_iff

theorem tested (U B : BooleanOracle) :
    let A := close U B
    question A∈det A ∧ nonzero A∈det A ∧ fox A∈det A ∧ parityBoard A∈modClass 2 A := by
  let A := close U B
  have d := (collapse U B).2.2
  have t := tasks U B
  have s : nonzero A=decode ⁻¹' supported A := by
    ext z
    change B2.exp (diagram A z)≠0 ↔ 0<turns A z
    rw [show B2.exp (diagram A z)=2*(turns A z:ℤ) from (visible _ _).1]
    omega
  refine ⟨queried _,?_,project d t.2.1,public_class _ _⟩
  exact s.symm ▸ project d t.2.2

theorem experiment (U B : BooleanOracle) (x : W) (l : 8≤x.length) :
    let A := close U B
    let z := board x
    (∀ b, Elevator.Middle.compress (blind b x)=z) ∧
    decode z=x ∧
    (∀ t, clear (decode z) (path A z t)) ∧
    advance (delta (decode z) ∘ path A z) (angular (2*(turns A z:ℤ))) ∧
    (∀ a : W, a.length=depthAt z → ∀ t, path A z (locate a t)=
        strand (decode z) false [true,decide (pair z a∈question A)] t) ∧
    slide (active (decode z)) (strand (decode z) false (diagram A z))
      (strand (decode z) false []) := by
  let z := board x
  let A := close U B
  have h : 8≤(decode z).length := by rw [key];exact l
  have r := (visible A z).1
  refine ⟨fun b => (independent b x).1,key x,Turns.every h _ _,?_,?_,?_⟩
  · rw [←show B2.exp (diagram A z)=2*(turns A z:ℤ) from r]
    exact Turns.increment h _ _
  · intro a s t
    have y : decide (pair z a∈question A) = openCell A (decode z) a := by
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,answer_at z a];exact and_iff_right s
    rw [y,path,←s,Turns.local_value];rfl
  exact (Coherence.High.whole h).mpr (by
    rw [show B2.exp (diagram A z)=2*(turns A z:ℤ) from r,B2.exp];omega)

theorem no_prediction (s : strong A) :
    let outputs := fun x => turns A (board x)%2=1
    ∀ V∈det A, ∀ p : Polynomial ℕ, ∃ K, ∀ n≥K,
      ∀ a : W, a.length≤p.eval (42*n+54) →
        2^n<8*((Expo.widthSet n).filter fun x =>
          ¬(pair (board x) a∈V ↔ outputs x)).card := by
  intro outputs V v p
  obtain ⟨k,t⟩ := raw_hard s v p
  refine ⟨k,fun n m a l => ?_⟩
  apply (t _ m _ l).trans_le
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x h
  obtain ⟨b,c⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨b,fun e => c (e.trans (visible _ _).2.1.symm)⟩

end
end KnotRoundTrip.Next.Residue
