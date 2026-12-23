import OwnCubePressReturn

/-! Exact characterization of all realizable discrepancy sets,
not merely their minimum size. The set of right acceptances is a
diagonal projection with zeros exactly at those disagreements. -/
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

namespace Shared
open PNP.Transfer (Reader)
open _root_.Weave.Anchored (Rows Accepts)
open Binary (code BlindAt)
open _root_.CoastlineQ.Own.Cube.OriginCut.Press.Plain (digits)
variable {E u b : ℕ} {L : Layout} {U : Rows} {a r : Reader}

def slots (E : ℕ) (a r : Reader) :=
  (losses E a r).map (digits E).symm.toEmbedding

theorem slots_iff (E : ℕ) (a r : Reader) (i : Slot E) :
    i∈slots E a r ↔ answer a (code (digits E i) (digits E i))≠
      answer r (code (digits E i) (digits E i)) := by
  rw [slots,Finset.mem_map]
  simp only [losses,Finset.mem_filter,Finset.mem_univ,true_and,
    Equiv.toEmbedding_apply,Equiv.symm_apply_eq]
  simp

theorem number (E : ℕ) (a r : Reader) : (slots E a r).card=(losses E a r).card :=
  Finset.card_map _

def actual (E : ℕ) (r : Reader) : Square E := Matrix.of fun i j =>
  if answer r (code (digits E i) (digits E j)) then 1 else 0

theorem grid (legal : Accepts U) (left : side L U a false) (right : side L U r true)
    (E : ℕ) : actual E r=diag (slots E a r)ᶜ := by
  ext i j
  have m := (positive L legal).mp left _ ((Binary.truth (digits E i) (digits E i)).mpr rfl)
  by_cases same : i=j
  · subst j
    simp only [actual,Matrix.of_apply,diag,Finset.mem_compl,slots_iff,m,and_true]
    cases answer r (code (digits E i) (digits E i)) <;> simp
  have no : answer r (code (digits E i) (digits E j))≠true :=
    fun hit => same ((digits E).injective ((Binary.truth ..).mp
      (((negative L legal).mp right _).1 hit)))
  simp [actual,diag,no,same]

def Realized (L : Layout) (U : Rows) (b : ℕ) (S : Finset (Slot E)) :=
  ∃ a r, side L U a false ∧ side L U r true ∧ Tags r E b ∧ slots E a r=S

theorem realize (L : Layout) (legal : Accepts U) (S : Finset (Slot E))
    (fit : lowerCost E b≤S.card) : Realized L U b S := by
  let D := (Sᶜ).map (digits E).toEmbedding
  have here (i : Slot E) : digits E i∈D ↔ i∉S := by simp [D]
  have supply : ∃ tag : Input E → Input b, Isolated D tag := by
    by_cases small : b<E
    · rw [lowerCost,ite_eq_left small] at fit
      have bound := Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) small
      have sum := Finset.card_add_card_compl S
      rw [Fintype.card_fin] at sum
      apply small_table
      rw [show D=(Sᶜ).map (digits E).toEmbedding from rfl,Finset.card_map]
      omega
    have card : Fintype.card (Input E)≤Fintype.card (Input b) := by
      simp only [Input,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
      exact Nat.pow_le_pow_right (by decide) (not_lt.mp small)
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le card
    exact ⟨g,fun _ _ _ h => g.injective h⟩
  obtain ⟨tag,isolated⟩ := supply
  obtain ⟨reader,law,table⟩ := printer L legal D
  refine ⟨always,reader,(positive L legal).mpr (fun _ _ => rfl),law,
    ⟨tag,fun i j t eq _ => Bool.eq_iff_iff.mpr ?_⟩,?_⟩
  · rw [table,table]
    constructor
    · rintro ⟨hit,yes⟩
      rwa [←isolated i hit j eq,and_iff_right hit]
    rintro ⟨hit,yes⟩
    rwa [←isolated j hit i eq.symm,and_iff_right hit]
  ext i
  rw [slots_iff,ne_comm,Ne]
  change (¬answer reader _=true) ↔ _
  rw [table,here,and_iff_left rfl,not_not]

theorem exact_masks (blind : BlindAt u) (legal : Accepts U) (L : Layout)
    (b : ℕ) (S : Finset (Slot (3*u))) :
    Realized L U b S ↔ lowerCost (3*u) b≤S.card := by
  refine ⟨?_,realize L legal S⟩
  rintro ⟨a,r,yes,no,paid,rfl⟩
  rw [number]
  exact lower_bound blind legal yes no paid
end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.grid
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.realize
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.exact_masks
