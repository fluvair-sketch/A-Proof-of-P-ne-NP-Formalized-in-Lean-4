import OwnCubePressParallel

/-! Translate the largest class into every row. The same family of
differences works for every external choice of the row and every
column. This is simultaneous over all positive clock degrees. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

namespace Shared.Binary
open VerifierLift.Binary (signal)
variable {E : ℕ}

def slack (E : ℕ) := E-(totalSize E).log2

theorem some_bits (big : 22≤E) : 0<slack E := by
  have nonzero := Nat.two_pow_pos E
  have n := enough E big
  have v := cap E
  have lt : 2^((totalSize E).log2)<2^E := by omega
  exact Nat.sub_pos_of_lt ((Nat.pow_lt_pow_iff_right (by decide : (1:ℕ)<2)).mp lt)

theorem group (big : 22≤E) :
    ∃ f : Slot (slack E) → Input E, Function.Injective f ∧
      ∀ i j, codeword (f i)=codeword (f j) := by
  have size : (Finset.univ : Finset (Fin (totalSize E).log2 → Fin 2)).card *
      2^(slack E)≤(Finset.univ : Finset (Input E)).card := by
    have pos := some_bits big
    unfold slack at *
    simp only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Input,Fintype.card_bool,
      ←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨f,inj,_,ok⟩ := IndexSAT.pick_group codeword
    (fun _ _ => Finset.mem_univ _) size Finset.univ_nonempty
  exact ⟨f,inj,ok⟩

def change (x y z : Input E) : Input E := fun i => x i ^^ y i ^^ z i

theorem compare (u v x : Input E) :
    same_change u v x (change x u v) := by
  intro i
  unfold change
  cases u i <;> cases v i <;> cases x i <;> decide

theorem bits {u v : Input E} (h : codeword u=codeword v) (x : Input E) :
    codeword x=codeword (change x u v) := by
  funext i
  exact delta_signal (compare u v x) _ _ (congrFun h i)

theorem add_cancel (x u : Input E) : change x u u=x := by
  funext i;unfold change
  cases x i <;> cases u i <;> rfl

theorem add_injective (x u : Input E) : Function.Injective (change x u) := by
  intro a b eq
  funext i
  have evt := congrFun eq i
  unfold change at evt
  exact (by decide : ∀ x u a b : Bool, (x ^^ u ^^ a)=(x ^^ u ^^ b) → a=b) _ _ _ _ evt

theorem every (big : 22≤E) :
    ∃ F : Input E → Slot (slack E) → Input E, ∀ x,
      Function.Injective (F x) ∧ F x (Refund.root _)=x ∧
      ∀ i j, matching (code x j) (code (F x i) j) := by
  obtain ⟨f,inj,all⟩ := group big
  let u := f (Refund.root _)
  exact ⟨fun x i => change x u (f i),
    fun x => ⟨(add_injective x u).comp inj,add_cancel x u,
      fun i => preserves (bits (all _ _) x)⟩⟩

theorem off_diagonal (big : 22≤E) (x : Input E) :
    ∃ y, y≠x ∧ (∀ j, matching (code x j) (code y j)) ∧
      code x x∈SAT.language ∧ code y x∉SAT.language := by
  obtain ⟨F,all⟩ := every big
  have size : 1<2^(slack E) := Nat.one_lt_two_pow (some_bits big).ne'
  let j : Slot (slack E) := ⟨1,size⟩
  have diff : F x j≠x := fun same =>
    (by decide : (1:ℕ)≠0) (congrArg Fin.val ((all x).1 (same.trans (all x).2.1.symm)))
  exact ⟨_,diff,(all x).2.2 j,(truth ..).mpr rfl,mt (truth ..).mp diff⟩
end Shared.Binary

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.some_bits
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.bits
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.every
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.off_diagonal
