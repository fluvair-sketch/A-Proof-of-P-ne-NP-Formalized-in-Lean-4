import OwnCubePressOptimalLoss

/-! A concrete loss of prefix sufficiency. Even all binary degrees
and an arbitrary fixed-level record of the preceding prefix cannot
determine the final verdict on the diagonal family. The same fixed
higher reader works for both batches at all widths. -/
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
open PNP.TriangleSimulation (signature)
open _root_.Weave.Anchored (Rows Accepts)
open Binary (record code BlindAt frontWord backWord)

def SplitAt (E k : ℕ) (i j : Input E) :=
  i≠j ∧ (frontWord i).length=(frontWord j).length ∧
  signature k (frontWord i)=signature k (frontWord j) ∧
  request (code i i)=frontWord i++backWord i ∧
  request (code j i)=frontWord j++backWord i ∧
  record i=record j ∧
  (∀ r, Scan.Four r → answer r (code i i)=true ∧ answer r (code j i)=false ∧
    view r.level (code i i)≠view r.level (code j i))

theorem after_cut {E : ℕ} {i j : Input E} (diff : i≠j)
    (r : Reader) (ok : Scan.Four r) :
    answer r (code i i)=true ∧ answer r (code j i)=false ∧
    view r.level (code i i)≠view r.level (code j i) := by
  have a := (ok E i i false true).mpr
    ((truth _ _ _).mpr ⟨rfl,.inr ((Binary.truth i i).mpr rfl)⟩)
  have b : answer r (code j i)=false := by
    rw [Bool.eq_false_iff,Ne,answer,ok,truth,Binary.truth]
    simp [Ne.symm diff]
  exact ⟨a,b,fun eq => Bool.false_ne_true
    (b.symm.trans ((same (r:=r) le_rfl eq).symm.trans a))⟩

theorem separate {k E : ℕ} {A : List (List ℕ)}
    (covers : ∀ w, signature k w∈A)
    (small : A.toFinset.card<2^E)
    (blind : ∀ x y : Input E, record x=record y) :
    ∃ i j, SplitAt E k i j := by
  let tag := fun x : Input E => signature k (frontWord x)
  have miss : ¬Function.Injective tag := by
    intro inj
    have inc : Finset.univ.image tag ⊆ A.toFinset := by
      intro z mem
      obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp mem
      exact List.mem_toFinset.mpr (covers _)
    have bound := Finset.card_le_card inc
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ] at bound
    simp only [Input,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool] at bound
    exact small.not_ge bound
  unfold Function.Injective at miss
  push Not at miss
  obtain ⟨i,j,eq,diff⟩ := miss
  exact ⟨i,j,diff,Binary.row_size _ _,eq,Binary.pair_shape i i,Binary.pair_shape j i,
    blind i j,after_cut diff⟩

theorem cofinal_cut (k U : ℕ) :
    ∃ u≥U, BlindAt u ∧ ∃ i j, SplitAt (3*u) k i j := by
  obtain ⟨A,covers⟩ := PNP.TriangleSimulation.signature_finite k
  obtain ⟨_,_,_,all⟩ := Binary.net
  obtain ⟨u,ge,_,frozen,_⟩ := all (max U A.toFinset.card)
  have cap : A.toFinset.card<2^(3*u) :=
    lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
  exact ⟨u,by omega,frozen,separate covers cap frozen⟩

theorem price (u b : ℕ) (frozen : BlindAt u) {U : Rows} (legal : Accepts U) (L : Layout) :
    IsLeast (Prices L U (3*u) b) (lowerCost (3*u) b) ∧
    ((0∈Prices L U (3*u) b) ↔ 3*u≤b) := by
  have key := minimum frozen legal L b
  refine ⟨key,?_⟩
  by_cases small : b<3*u
  · rw [lowerCost,ite_eq_left small] at key
    exact iff_of_false (fun ok => Nat.not_succ_le_zero _ (key.2 ok)) small.not_ge
  rw [lowerCost,ite_eq_right small] at key
  exact iff_of_true key.1 (le_of_not_gt small)

theorem operational :
    ∃ (a : Rows) (L : Layout) (r : Reader), Accepts a ∧ Scan.Four r ∧
      (∀ E, ∀ i j : Input E, ∀ mode, Protects r a (group L (code i j) mode)) ∧
      (∀ b, IsLeast (Prices L a 3 b) (lowerCost 3 b)) ∧
      ∀ k U, ∃ u≥U, (∃ i j, SplitAt (3*u) k i j) ∧
        ∀ b, IsLeast (Prices L a (3*u) b) (lowerCost (3*u) b) ∧
          ((0∈Prices L a (3*u) b) ↔ 3*u≤b) := by
  obtain ⟨_,a,_,legal,_⟩ := Plain.local_source
  obtain ⟨L⟩ := available
  obtain ⟨r,ok,_⟩ := Scan.realize
  refine ⟨a,L,r,legal,ok,fun _ => Scan.both ok legal L,fun _ => minimum Binary.eight legal L _,
    fun k U => ?_⟩
  obtain ⟨u,high,blind,cut⟩ := cofinal_cut k U
  exact ⟨u,high,cut,fun b => price u b blind legal L⟩
end Shared

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.after_cut
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.cofinal_cut
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.price
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.operational
