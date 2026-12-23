import OwnCubePressEight

/-! The common 01 prefix is the only observation restricted here.
The strategies are ordinary finite-level readers and must satisfy
their individual protection laws on all source words. At an all-
degree blind size, each successful diagonal entry needs a private
tag of the right reader, leaving one more tag for all other rows. -/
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
open Binary (record code BlindAt)

def Tags (r : Reader) (E b : ℕ) :=
  ∃ tag : Input E → Input b, ∀ i j t, tag i=tag j → record i t=record j t →
    answer r (code i t)=answer r (code j t)

def losses (E : ℕ) (a b : Reader) :=
  Finset.univ.filter fun i : Input E => answer a (code i i)≠answer b (code i i)

def lowerCost (E b : ℕ) := if b<E then 2^E-2^b+1 else 0

variable {u b E : ℕ} {L : Layout} {U : Rows} {a r : Reader}

theorem singleton {tag : Input E → Input b} (legal : Accepts U)
    (yes : side L U a false) (no : side L U r true)
    (only : ∀ i j t, tag i=tag j → answer r (code i t)=answer r (code j t))
    {i : Input E} (good : i∉losses E a r) {j} (equal : tag i=tag j) : i=j := by
  have yesAt := (positive L legal).mp yes _ ((Binary.truth i i).mpr rfl)
  have same : answer a (code i i)=answer r (code i i) := by simpa [losses] using good
  have on := (only i j i equal).symm.trans (same.symm.trans yesAt)
  exact ((Binary.truth ..).mp (((negative L legal).mp no _).1 on)).symm

theorem lower_bound (blind : BlindAt u) (legal : Accepts U) (yes : side L U a false)
    (no : side L U r true) (paid : Tags r (3*u) b) :
    lowerCost (3*u) b≤(losses (3*u) a r).card := by
  by_cases small : b<3*u
  · rw [lowerCost,ite_eq_left small]
    obtain ⟨tag,law⟩ := paid
    have exact (i j t) (eq : tag i=tag j) :=
      law i j t eq (congrFun (blind i j) t)
    have sep := fun {i} (h : i∉losses (3*u) a r) {j} (e : tag i=tag j) =>
      singleton legal yes no exact h e
    have not_inj : ¬Function.Injective tag := by
      intro inj
      have size := Fintype.card_le_of_injective _ inj
      simp only [Input,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at size
      exact small.not_ge ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp size)
    unfold Function.Injective at not_inj
    push Not at not_inj
    obtain ⟨x,y,eq,ne⟩ := not_inj
    let good := (losses (3*u) a r)ᶜ
    have absent : x∉good := fun mem => ne (sep (Finset.mem_compl.mp mem) eq)
    have inj : Set.InjOn tag (↑(insert x good) : Set (Input (3*u))) := by
      intro i m j n same
      rcases Finset.mem_insert.mp m with rfl|left
      · rcases Finset.mem_insert.mp n with rfl|right
        · rfl
        exact (sep (Finset.mem_compl.mp right) same.symm).symm
      exact sep (Finset.mem_compl.mp left) same
    have max := Finset.card_le_univ ((insert x good).image tag)
    rw [Finset.card_image_iff.mpr inj,Finset.card_insert_of_notMem absent] at max
    have sum := Finset.card_add_card_compl (losses (3*u) a r)
    have high := Nat.pow_lt_pow_right (by decide : (1:ℕ)<2) small
    unfold good at max
    simp only [Input,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at max sum
    omega
  rw [lowerCost,ite_eq_right small];exact Nat.zero_le _
end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.singleton
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.lower_bound
