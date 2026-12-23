import FWAfterAddress
import FWAfterClosure

/-! For a loss at a physical slot reuse the *stored* answer at that
    very slot. This needs no new row translation or rebuilt circuit. -/
namespace FinalWeave.After
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Process Record Alone)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open Feedback.Native (demand agrees)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate Run)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Paid (Vec signal)
open AfterImprove (shared best)
open scoped Classical
noncomputable section
variable {p c v r j e d z : Bits} {F H R : Bits → Bits} {t E n q : ℕ}
    {T D : Finset Bits} {A : List Bits}

open LoopMax (preserves)
variable {G J : Bits → Bits}

theorem exact_loss (valid : p∈Shore.dom) (no : p∉Shore.Q) (top : LastStep.maximal p c)
    (step : move p c d r) (miss : lost p c d j) (word : Cube.Fault p e j) :
    preserves p d e ∧ Turn p c d r e j ∧ ∀ k, lost p c e k ↔ k=j := by
  have sub : preserves p d e := fun i _ old =>
    (word.pass valid i).mpr (fun eq => miss.2.2 (eq ▸ old))
  have re : move p c e r := ⟨word.1,step.2.1,sub r step.2.1 step.2.2.1,step.2.2.2⟩
  have single (k) : lost p c e k ↔ k=j := by
    refine ⟨fun h => (word.2.2 _ h.1).mp h.2.2,?_⟩
    rintro rfl
    exact ⟨word.2.1,miss.2.1,(word.2.2 _ word.2.1).mpr rfl⟩
  have unable (u : Bits) (price : u.length≤p.length^3) (keep : preserves p e u)
      (yes : demand p u j) : False := by
    refine no ((Shore.original _).mpr ⟨valid,u,price,fun i w => ?_⟩)
    by_cases eq : i=j
    · exact eq.symm ▸ yes
    exact keep i w ((word.pass valid i).mpr eq)
  have full : LastStep.maximal p e := ⟨word.1,fun u price keep k _ ok =>
    (word.pass valid k).mpr (fun eq => unable u price keep (eq ▸ ok))⟩
  have pinned : best p c r e := by
    apply (iff_pinned word.1 re.2.2.1).mpr
    intro k h u price both pair
    exact must_lose (d:=u) (r:=r) top ⟨price,step.2.1,pair.1,step.2.2.2⟩ (fun i len old => by
      by_cases eq : i=j
      · have same : i=k := eq.trans ((single k).mp h).symm
        exact same.symm ▸ pair.2
      exact both _ len old ((word.pass valid i).mpr eq))
  have loss := (single j).mpr rfl
  exact ⟨sub,⟨step,fun i w _ y => sub i w y,full,pinned,miss,loss,
    fun eq => step.2.2.2 (eq ▸ miss.2.1),indivisible pinned loss,
    common_core top.1 step.2.1 step.2.2.2 pinned loss⟩,single⟩

variable {u : ℕ} {a i : Slot (3*u)} {U : Finset (Slot (3*u))}

private theorem spare (a i : Slot (3*u)) (L : Finset (Slot (3*u))) (big : 2<L.card) :
    ∃ k∈L, k≠i ∧ k≠a := by
  by_contra! none
  have sub : L ⊆ {i,a} := by
    intro k m
    by_cases h : k=i
    · exact Finset.mem_insert.mpr (.inl h)
    exact Finset.mem_insert.mpr (.inr (Finset.mem_singleton.mpr (none _ m h)))
  exact big.not_ge ((Finset.card_le_card sub).trans Finset.card_le_two)

theorem at_slot (s : Supply) (run : Run (3*u)) (pos : 0<u)
    (half : U.card=2^(3*u)/2) (first : a∈U) (diff : i≠a) :
    let w := Allocate.allocate s run Uᶜ
    ∃ k, k≠i ∧ k≠a ∧
      let x := Mask.pin i + Mask.pin k
      Loop.silentAt w.toBook a x 0 i ∧
      StopParity.part U x=StopParity.part U 0 := by
  intro w
  have size : 8≤(2:ℕ)^(3*u) := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤3*u)
  have other : ∃ k, k≠i ∧ k≠a ∧ (i∈U ↔ k∈U) := by
    by_cases inU : i∈U
    · obtain ⟨k,m,l,r⟩ := spare a i U (by omega)
      exact ⟨k,l,r,iff_of_true inU m⟩
    obtain ⟨k,m,l,r⟩ := spare a i Uᶜ (by rw [Finset.card_compl,Fintype.card_fin]; omega)
    exact ⟨k,l,r,iff_of_false inU (Finset.mem_compl.mp m)⟩
  obtain ⟨k,l,r,same⟩ := other
  have hit := Loop.pair (V:={i,a}) (j:=k) a w (StopCross.one_cut s run pos U) first run rfl
    (Finset.mem_insert_self ..) (by simp [l,r]) (by simp) diff same
  exact ⟨k,l,r,hit.1,hit.2.1⟩

theorem price_or_loss (top : LastStep.maximal p c) (step : move p c d r)
    (keep : LoopMax.preserves p c v) (gain : demand p v r) :
    p.length^3<v.length :=
  lt_of_not_ge fun fee => must_lose (d:=v) (r:=r) top ⟨fee,step.2.1,gain,step.2.2.2⟩ keep

end
end FinalWeave.After
#print axioms FinalWeave.After.exact_loss
#print axioms FinalWeave.After.at_slot
#print axioms FinalWeave.After.price_or_loss
