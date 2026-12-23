import FWAlign

/-! Compare both measurements on exactly the old board words, then
    identify the corresponding rows of the archive. The archived word
    for a row need not be the original one-bit variant. -/
namespace FinalWeave.Alignment
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Port
open CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail)
open CoastlineQ.Own.Cube.Bundle.Trail (answer failure)
open Feedback.Native (demand)
open PNP.Replay (Slot Run)
open PNP.Weaving (Supply)
open _root_.Weave.OddCube (Corner)
open Pairs (Input)
open scoped Classical
noncomputable section
variable {u b t n h r : ℕ} {F H R : Bits → Bits} {T : Finset Bits}
    {e : Corner ↪ Slot (3*u)}

theorem embedded (B : Board (3*u)) (a : Trail.Final F H B.page (t+1) T) :
    ∃ atRound : Slot (3*u) ↪ Fin (t+1), ∀ i,
      failure F H B.page (atRound i).val=B.row i ∧
      ∀ z∈T, demand B.page (answer F H B.page (atRound i).val) z ↔
        demand B.page (B.codes i).encode z := by
  choose k lt eq using fun i => a.appears.mp (FinalWeave.Cube.inside B a.core i)
  let place : Slot (3*u) → Fin (t+1) := fun i => ⟨k i,lt i⟩
  have inj : Function.Injective place := by
    intro i j same
    apply B.distinct
    exact (eq i).symm.trans ((congrArg (failure F H B.page) (congrArg Fin.val same)).trans (eq j))
  refine ⟨⟨place,inj⟩,fun i => ⟨eq i,?_⟩⟩
  intro z mem
  have old := (a.rows _ (lt i)).2.1.2.2 z mem
  rw [eq i] at old
  exact (not_not.symm.trans (not_congr old)).trans (FinalWeave.Cube.cell B i z).symm

def boardLocator (B : Board (3*u)) (s : Supply) (P : Pairs B.page n)
    (f : Slot (3*u) → Input n) (e : Corner ↪ Slot (3*u)) (R : Bits → Bits) (b : ℕ) :=
  ∃ (tag : Slot (3*u) → Input b) (read : Run (3*u) → Input b → Bits),
    ∀ i, read (LastStep.account s P f e R (B.codes i).encode) (tag i)=B.row i

theorem board_tags (B : Board (3*u)) (a : Trail.Final F H B.page (t+1) T)
    (s : Supply) (P : Pairs B.page n) (f : Slot (3*u) → Input n)
    (src : Press.SourceTest R) (inj : Function.Injective f) (pos : 0<u) :
    boardLocator B s P f e R b ↔ 3*u≤b := by
  constructor
  · rintro ⟨tag,read,hits⟩
    obtain ⟨w,_,all⟩ := LastStep.all_codes a s P f e src B.valid inj pos
    have agrees (i) : read w.run (tag i)=B.row i :=
      (congrArg (fun v => read v (tag i)) (all _ (B.short i)).2).trans (hits i)
    have unique : Function.Injective tag := fun i j eq =>
      B.distinct ((agrees i).symm.trans ((congrArg (read w.run) eq).trans (agrees j)))
    have size : 2^(3*u) ≤ (2:ℕ)^b := by
      simpa [Slot,Input] using Fintype.card_le_of_injective tag unique
    exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp size
  intro enough
  have card : Fintype.card (Slot (3*u)) ≤ Fintype.card (Input b) := by
    simpa [Slot,Input] using (Nat.pow_le_pow_right (by decide : 0<2) enough)
  obtain ⟨tag⟩ := Function.Embedding.nonempty_of_card_le card
  exact ⟨tag,fun _ => Function.extend tag B.row (fun _ => []),
    fun i => tag.injective.extend_apply _ _ i⟩

theorem compare (B : Board (3*u)) (a : Trail.Final F H B.page (t+1) T)
    (s : Supply) (P : Pairs B.page n) (f : Slot (3*u) → Input n)
    (src : Press.SourceTest R) (inj : Function.Injective f) (pos : 0<u)
    (eq : 2^(3*u)=2^h*(r+1)) (extra : 2^(3*u)<t+1) :
    (∃ d : Dialogue Bool r h, B.solves s.reader.answers d) ∧
    (boardLocator B s P f e R h ↔ r=0) ∧
    boardLocator B s P f e R (3*u) ∧
    ¬LastStep.locator s P f e F H R T t (3*u) := by
  have lift := board_tags (e:=e) (b:=h) B a s P f src inj pos
  refine ⟨(B.reader s r h).mpr eq.le,?_,
    (board_tags B a s P f src inj pos).mpr le_rfl,fun all =>
      extra.not_ge ((LastStep.exact_tags a s P f src B.valid inj pos).mp all)⟩
  rw [lift,← Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2),eq]
  constructor
  · intro small
    by_contra nz
    exact (context_only eq (Nat.pos_of_ne_zero nz)).not_ge (eq.le.trans small)
  intro zero
  simp [zero]

end
end FinalWeave.Alignment
#print axioms FinalWeave.Alignment.embedded
#print axioms FinalWeave.Alignment.board_tags
#print axioms FinalWeave.Alignment.compare
