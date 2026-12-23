import ResiduePair
import OracleResult

/-! Two relative equality worlds with the same ordinary board
behavior. The local path rule explicitly consults an extra oracle.
No such query is available in the ordinary separation problem. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}

open OracleControl (entire exposes build SameTask BoardAgreement)
open Spot.Free (board)

structure Equal (A : BooleanOracle) : Prop where
  collapseNP : det A=nondet A
  closure : det A=modClass 3 A
  manyOne : det A=reducible A
  point : question A∈det A
  positive : nonzero A∈det A
  colour : fox A∈det A
  bit : parityBoard A∈modClass 2 A

theorem equality (U B : BooleanOracle) : Equal (close U B) := by
  obtain ⟨l,t,m⟩ := collapse U B
  obtain ⟨p,r,f,q⟩ := tested U B
  exact ⟨l,t,m,p,r,f,q⟩

def almost (A : BooleanOracle) := ∀ V∈det A, ∀ p : Polynomial ℕ, ∃ K, ∀ n≥K,
  ∀ a : W, a.length≤p.eval (42*n+54) → 2^n<8*((Expo.widthSet n).filter fun x =>
    ¬(pair (board x) a∈V ↔ amount A (board x)%2=1)).card

theorem hard_bit (h : strong A) : almost A := by
  intro V v p
  obtain ⟨k,t⟩ := raw_hard h v p
  refine ⟨k,fun n e a g => ?_⟩
  apply (t n e a g).trans_le
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro x y
  obtain ⟨u,z⟩ := mem_filter.mp y
  exact mem_filter.mpr ⟨u,fun b => z (b.trans (lift _ _).2.2.2.1.symm)⟩

theorem relative (U : BooleanOracle) :
    ∃ B : BooleanOracle, let A := close U B
      Equal A ∧ strong A ∧ almost A ∧
      parityBoard A∉advice A ∧ parityBoard A∉det A ∧
      ¬modClass 2 A⊆advice A ∧ det A≠modClass 2 A := by
  obtain ⟨b,s⟩ := common U
  have p := equality U b
  have n := panel_lost (A:=close U b) s
  have l : parityBoard (close U b)∉det (close U b) := fun h => n (unadvised p.manyOne h)
  exact ⟨b,p,s,hard_bit s,n,l,fun u => n (u p.bit),fun c => l (c.symm ▸ p.bit)⟩

theorem comparison (U : BooleanOracle) :
    let C := build U
    ∃ (B : BooleanOracle) (f g : W → W),
      let P₀ := idle C
      let P₁ := close C B
      entire C ∧ SameTask C f g ∧ BoardAgreement P₀ P₁ f g ∧
      Equal P₀ ∧ Equal P₁ ∧
      parityBoard P₀∈det P₀ ∧ parityBoard P₁∉advice P₁ ∧ almost P₁ ∧
      (∀ z, (adjusted P₀ z).length=(adjusted P₁ z).length ∧
        B2.coloured (B2.exp (adjusted P₀ z)) ∧ B2.coloured (B2.exp (adjusted P₁ z)) ∧
        0<amount P₀ z ∧ 0<amount P₁ z) ∧
      ∀ x : W, 8≤x.length →
        let z := board x
        (∀ b, Elevator.Middle.compress (blind b x)=z) ∧ decode z=x ∧
        (∃! y, Spot.Ordered.bad z y) ∧
        ¬Spot.Ordered.shrinks false z ∧ Spot.Ordered.shrinks true z := by
  let C := build U
  obtain ⟨B,_,_,q,v,_⟩ := relative C
  obtain ⟨f,g,s⟩ := OracleControl.source U
  have e (T : BooleanOracle) : exposes C (close C T) := fun w => (copies _ _ w).1
  refine ⟨B,f,g,OracleControl.common_all U,s,s.copy _ _ (e _) (e _),equality _ _,
    equality _ _,(easy_control C).1,v,q,equal_observations _ _,fun x l => ?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,t⟩ := Spot.Ordered.single_board
  exact ⟨fun b => (independent b x).1,key x,(t x l).2.2.2.1,(Spot.Ordered.two_returns x).2⟩

end
end KnotRoundTrip.Next.Residue
