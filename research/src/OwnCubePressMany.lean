import OwnCubePressRectangle

/-! For all but at most four rows, a satisfiable diagonal formula
is indistinguishable at level two from a different unsatisfiable
formula in the very same column. Different columns have disjoint
source pairs. The witnesses precede every level-two reader. -/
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
open PNP.Transfer (Reader)
variable {E : ℕ} {x y u v : Input E}

theorem units_inj : Function.Injective (units (E:=E)) := by
  intro a b eq
  have same : code a b=code a a := by rw [code,code,puzzle,puzzle,eq]
  exact (truth _ _).mp (same.symm ▸ (truth a a).mpr rfl)

theorem unique (e : code x y=code u v) : x=u ∧ y=v := by
  have words : units x++units y=units u++units v := CNF.encode_injective e
  have left := congrArg (List.take E) words
  have right := congrArg (List.drop E) words
  rw [List.take_left' (size x),List.take_left' (size u)] at left
  rw [List.drop_left' (size x),List.drop_left' (size u)] at right
  exact ⟨units_inj left,units_inj right⟩

def twins (x y : Input E) :=
  y≠x ∧ ∀ j, view 2 (code x j)=view 2 (code y j)
def exposed (E : ℕ) : Finset (Input E) :=
  Finset.univ.filter fun x => ∃ y, twins x y

theorem count (E : ℕ) : 2^E≤(exposed E).card+4 := by
  let zero : Input E := fun _ => false
  let sendBit := fun x => marks (question x zero)
  have inj : Set.InjOn sendBit (↑(exposed E)ᶜ : Set (Input E)) := by
    intro i clean h _ equal
    by_contra ne
    have yes : i∈exposed E := Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,Ne.symm ne,
      same_everywhere question frontWord backWord pair_shape row_size col_size head
        (i:=i) (h:=h) (k:=zero) equal⟩
    exact (Finset.mem_compl.mp clean) yes
  have high := Finset.card_le_univ (((exposed E)ᶜ).image sendBit)
  rw [Finset.card_image_iff.mpr (by simpa using inj)] at high
  change ((exposed E)ᶜ).card≤Fintype.card (Fin 2 × Fin 2) at high
  rw [Fintype.card_prod,Fintype.card_fin] at high
  have n := Finset.card_add_card_compl (exposed E)
  simp only [Input,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at n
  omega

theorem signs (h : twins x y) :
    code x x∈SAT.language ∧ code y x∉SAT.language ∧
    (code x x).length=(code y x).length ∧
    (send (code x x)).length=(send (code y x)).length ∧
    view 2 (code x x)=view 2 (code y x) := by
  refine ⟨(truth _ _).mpr rfl,mt (truth _ _).mp h.1,?_,equal_length ..,h.2 x⟩
  rw [code,code,puzzle,puzzle,CNF.encode_append,CNF.encode_append,
    List.length_append,List.length_append,len x y]

theorem fails (h : twins x y) (r : Reader) (small : r.level≤2) :
    let hit := fun a => answer r a=true ↔ Live (send a) [false,true]
    ¬hit (code x x) ∨ ¬hit (code y x) := by
  obtain ⟨yes,no,_,_,same⟩ := signs h
  apply or_iff_not_imp_left.mpr
  intro notBad pass
  have on := (not_not.mp notBad).mpr ((Shared.truth _ _ _).mpr ⟨rfl,.inr yes⟩)
  have off := pass.mp ((Shared.same small same).symm.trans on)
  exact no (((Shared.truth _ _ _).mp off).2.resolve_left (by decide))

theorem many (E : ℕ) :
    ∃ S : Finset (Input E), 2^E≤S.card+4 ∧
      ∀ x∈S, ∃ y, twins x y ∧ mixed 2 (code x x) ∧ mixed 2 (code y x) := by
  refine ⟨exposed E,count E,fun x m => ?_⟩
  obtain ⟨y,h⟩ := (Finset.mem_filter.mp m).2
  obtain ⟨yes,no,_,_,same⟩ := signs h
  exact ⟨_,h,⟨⟨_,rfl,yes⟩,⟨_,same.symm,no⟩⟩,⟨⟨_,same,yes⟩,⟨_,rfl,no⟩⟩⟩
end Shared.Binary

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.unique
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.count
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.fails
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.many
