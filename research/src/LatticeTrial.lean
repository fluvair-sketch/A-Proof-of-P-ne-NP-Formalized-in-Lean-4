import LatticeRead

/-! Uniformity on a whole subcube is about the row, not merely the circuit currently being tested. The conclusion quantifies over all invariants after choosing the subcube. -/
namespace KnotRoundTrip.Next.OwnerRows
open scoped Classical
noncomputable section

namespace Cube
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own
open PNPBlueprint.FixedAlternation
variable {j m k n t i : ℕ} {M : TM j} {u v : Digits m} {x y r : Word}

open Coast.Native (Meta Writable Ink viewMeta viewCell Addr testTrial testTrialBits Trial BoolInv)
variable {D : TMDesc} {X : Face m} {C : Digits m → Cfg 1 D.toTM.Q}
def localCell {D : TMDesc} (C : Digits m → Cfg 1 D.toTM.Q) :=
  ∀ (u : Digits m) a, ∃ s : Finset (Fin m), s.card≤1 ∧ ∀ v : Digits m, (∀ i∈s, v i=u i) →
    viewCell (C v) a=viewCell (C u) a
def localInput {D : TMDesc} (C : Digits m → Cfg 1 D.toTM.Q) :=
  ∀ (X : Face m) (u : Digits m), Midpoint X u → ∀ i, ∃ Y, within Y X ∧ Y.pins.card≤X.pins.card+1 ∧
    ∀ v, live Y v → (C v).input.cells i=(C u).input.cells i

theorem agree_step (d t : ℕ) (a : Addr) (M : Meta D.toTM.Q)
    (z : Fin 2 ⊕ Bool → Γ) {x y : Cfg 1 D.toTM.Q}
    (p : x.input.cells M.inputHead=y.input.cells M.inputHead) (A : BoolInv 2 D.toTM.Q) :
    testTrial D.toTM x d A (.closure t M a z)=testTrial D.toTM y d A (.closure t M a z) := by
  simp only [testTrial,Coast.Native.nextMeta,Coast.Native.nextCell,p]

theorem group (same : ∀ u v, viewMeta (C u) = viewMeta (C v))
    (atCell : localCell (D:=D) C) (atInp : localInput (D:=D) C)
    (h : Midpoint X u) (d w : ℕ) (state : ℕ → Option D.toTM.Q) (r : Word) :
    ∃ Y, within Y X ∧ Y.pins.card≤X.pins.card+2 ∧
      ∀ v, live Y v → ∀ A : BoolInv 2 D.toTM.Q,
        testTrialBits D.toTM (C v) d w state A r=testTrialBits D.toTM (C u) d w state A r := by
  unfold testTrialBits
  cases dec : Coast.Native.decodeTrialBits (k:=2) w state r with
  | none => exact ⟨X,fun _ f => f,by omega,fun _ _ _ => rfl⟩
  | some q =>
    cases q with
    | initial a =>
      obtain ⟨s,l,f⟩ := atCell u (a 0)
      obtain ⟨y,q,g⟩ := atCell u (a 1)
      have z := price X u (s∪y)
      have j := Finset.card_union_le s y
      refine ⟨_,fits h.1 (s∪y),by omega,fun v e A => ?_⟩
      have data : (fun i => viewCell (C v) (a i))=(fun i => viewCell (C u) (a i)) := by
        funext i
        fin_cases i
        · exact f v (fun _ k => holds e (Finset.mem_union.mpr (.inl k)))
        exact g v (fun _ k => holds e (Finset.mem_union.mpr (.inr k)))
      simp only [testTrial,same v u,data]
    | forbid => exact ⟨X,fun _ f => f,by omega,fun _ _ _ => rfl⟩
    | closure t M a z =>
      obtain ⟨Y,v,f,k⟩ := atInp X u h M.inputHead
      exact ⟨Y,v,by omega,fun w r => agree_step (D:=D) d t a M z (k _ r)⟩

end Cube

end
end KnotRoundTrip.Next.OwnerRows
