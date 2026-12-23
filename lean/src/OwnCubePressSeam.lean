import OwnCubePressBatches

/-! Uniformity enters in just one place. The first batch forces a
yes on every positive source. The other batch forbids that yes on
every negative source. Agreement is required only on their common
first prefix, not on the remaining probes, programs or levels. -/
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
open PNP.Weaving (Batch Active ExactHit response)
open _root_.Weave.Anchored (Rows Accepts)
variable (L : Layout) {r a b : Reader} {u : Rows}

def side (L : Layout) (u : Rows) (r : Reader) (mode : Bool) :=
  ∀ z, Protects r u (group L z mode)
def answer (r : Reader) (z : Bits) := r.answers (send z) [false,true]

theorem positive (legal : Accepts u) :
    side L u r false ↔ ∀ z, z∈SAT.language → answer r z=true := by
  constructor
  · intro left z sat
    have required := insisted legal (left z) ((live_a L z false).mpr sat)
      (fun _ => only L z)
    change r.answers (send z) (name L false L.a)=true at required
    rwa [at_a] at required
  intro first z live
  have yes := (exists_active L z).mp live
  have a := first z yes
  unfold answer at a
  refine (selected legal r _).mpr ⟨L.a,?_,(live_a L z false).mpr yes⟩
  simp [PNP.Weaving.first,group,at_a,a]

theorem negative (legal : Accepts u) :
    side L u r true ↔ ∀ z,
      (answer r z=true → z∈SAT.language) ∧
      (answer r z=false → r.answers (send z) [false,false]=true) := by
  constructor
  · intro right z
    have existsB : Active (group L z true) L.b := (live_b L z true).mpr rfl
    have a : (group L z true).pref L.a=[false,true] := at_a L _
    constructor
    · intro yes
      have first : r.answers (group L z true).formula ((group L z true).pref L.a)=true := by
        rw [a];exact yes
      have active := held_back legal (right z) ⟨_,existsB⟩ L.a [L.b,L.c] rfl first
      exact (live_a L z true).mp ⟨by simp [group],active⟩
    intro no
    obtain ⟨i,chosen,alive⟩ := (selected legal r _).mp (right z ⟨_,existsB⟩)
    have mark := List.find?_some
      (show (group L z true).order.find? (fun j => r.answers (group L z true).formula
        ((group L z true).pref j))=some i from chosen)
    have mem : i∈[L.a,L.b,L.c] := alive.1
    simp at mem
    rcases mem with rfl|rfl|rfl
    · rw [a] at mark
      exact (Bool.false_ne_true (no.symm.trans mark)).elim
    · simpa [group,at_b] using mark
    exact (dead_c L z true alive).elim
  intro ok z _
  apply (selected legal r _).mpr
  cases h : answer r z
  · have yes := (ok z).2 h
    unfold answer at h
    refine ⟨L.b,?_,(live_b L z true).mpr rfl⟩
    simp [PNP.Weaving.first,group,at_a,at_b,h,yes]
  have sat := (ok z).1 h
  unfold answer at h
  exact ⟨L.a,by simp [PNP.Weaving.first,group,at_a,h],(live_a L z true).mpr sat⟩

theorem order (legal : Accepts u) (left : side L u a false) (right : side L u b true) (z : Bits) :
    (answer b z=true → z∈SAT.language) ∧ (z∈SAT.language → answer a z=true) :=
  ⟨((negative L legal).mp right z).1,(positive L legal).mp left z⟩

theorem join (legal : Accepts u) (left : side L u a false) (right : side L u b true)
    (tied : ∀ z, answer a z=answer b z) : Complexity.P=Complexity.NP := by
  apply SAT.NPHard_language.P_eq_NP_of_mem_P
  apply FPPred.mem_P
  refine (any_reader a).of_iff fun z => ?_
  have rule := order L legal left right z
  exact ⟨fun y => rule.1 ((tied z).symm.trans y),rule.2⟩

theorem same_reader (legal : Accepts u) :
    (∃ r, side L u r false ∧ side L u r true) ↔ Complexity.P=Complexity.NP := by
  constructor
  · rintro ⟨r,l,h⟩
    exact join L legal l h (fun _ => rfl)
  intro collapse
  obtain ⟨s⟩ := PNP.ArithmeticTransfer.supply_of_collapse collapse
  exact ⟨s.reader,fun _ live => PNP.Weaving.exact_hit s.correct legal live,
    fun _ live => PNP.Weaving.exact_hit s.correct legal live⟩

end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.positive
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.negative
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.order
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.join
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.same_reader
