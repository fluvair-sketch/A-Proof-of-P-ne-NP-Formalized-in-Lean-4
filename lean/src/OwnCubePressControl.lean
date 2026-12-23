import OwnCubePressPlainRead

/-! Unconditional control experiment at every nontrivial scale.
The same one-cell twist and strict refund coexist with the exact
diagonal price. This is an ordinary Replay.Book, deliberately
without an assumption of Supply. -/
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

namespace Plain
open Weave.OddCube (Corner)
open FinalWeave.Kernel (Panel overlay pulse pass)
open PNP.Replay (Book Accurate)
open VerifierLift
variable {E : ℕ} (S : Finset (Slot E)) (e : Corner ↪ Slot E) (k : Corner)

def run : Run E where
  replay := ⟨0,fun i => i.elim0⟩
  fast := ⟨1,fun _ => raw S⟩

theorem total : DefectBill.change (run S)=mask S := by
  change (∑ _ : Fin 1, raw S)-(∑ i : Fin 0, (i.elim0 : Square E))=mask S
  rw [Fin.sum_univ_one,Finset.univ_eq_empty,Finset.sum_empty,sub_zero,raw_eq]

theorem pulse_eq :
    panel {e k} e = overlay (panel ∅ e) (pulse (k,k)) := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [panel_eq,Finset.mem_singleton,e.injective.eq_iff,overlay,pulse]
  dsimp only
  by_cases hit : j=k
  · subst j
    rw [ite_eq_left rfl]
    by_cases same : i=k
    · subst i
      have zero : panel ∅ e k k=false := by
        rw [Bool.eq_false_iff,Ne,panel_eq];simp
      rw [zero,beq_self_eq_true]
      exact iff_of_true (.inr rfl) rfl
    have yes := (panel_eq ∅ e i k).mpr (.inl same)
    rw [yes,beq_eq_false_iff_ne.mpr same]
    exact iff_of_true (.inl same) rfl
  rw [ite_eq_right hit]
  have id (v : Bool) : Weave.OddCube.bitXor v false=v := by cases v <;> rfl
  rw [id,panel_eq]
  simp only [Finset.notMem_empty,or_false]
  exact or_iff_left_of_imp (fun eq h => hit (h.symm.trans eq))

theorem counter (pos : 0<E) :
    let old := panel ∅ e
    let now := panel {e k} e
    let r := run {e k}
    (example3 E).Is3CNF ∧
    (∃ j, firstP (board E) (w (e k) (e j)) ∧ ¬firstNP (board E) (w (e k) (e j))) ∧
    now = overlay old (pulse (k,k)) ∧
    SecondExchange.total K15Code.f old=1 ∧ SecondExchange.total K15Code.f now≠1 ∧
    (∀ q, 4*E≤q →
      IsLeast {fee : ℕ | ∃ v : Book E, v.run=r ∧ DefectBill.Exact v ∧ v.total q=fee}
        (q*(2^E+1)) ∧
      IsLeast {fee : ℕ | ∃ v : Book E, v.run=r ∧ Accurate v q ∧ v.total q=fee}
        (q*2^E) ∧ q*2^E<q*(2^E+1)) := by
  have same : panel ∅ e=pass id := by
    funext i j
    apply Bool.eq_iff_iff.mpr
    simp [panel_eq,pass]
  have started := same.symm ▸ (FinalWeave.Kernel.same_kernel id).1
  have changed : SecondExchange.total K15Code.f (panel {e k} e)≠1 := by
    intro ok
    have neutral := FinalWeave.Kernel.neutral ok
    rw [pulse_eq,FinalWeave.Kernel.linear,FinalWeave.Kernel.neutral started,
      FinalWeave.Kernel.toggle] at neutral
    contradiction
  obtain ⟨j,ne⟩ := exists_ne k
  have neq : e k≠e j := fun h => ne (e.injective h).symm
  refine ⟨legal _,⟨j,(direct _ _).1,mt (direct _ _).2.mp neq⟩,pulse_eq e k,started,
    changed,fun q bits => ?_⟩
  let r := run {e k}
  have ok : PNP.Determinant.Dyadic 0 (DefectBill.change r) := by
    unfold r;rw [total];exact integer _
  have rank : DefectBill.excess r=1 := by
    rw [DefectBill.excess,show r=run {e k} from rfl,total]
    exact defect_live _ pos (Finset.singleton_nonempty _)
  obtain ⟨a,ar,valid,optimal⟩ := DefectBill.optimal r ok
  obtain ⟨_,_,cost,best⟩ := optimal q
  rw [rank] at cost
  obtain ⟨v,vr,_,_,_,h⟩ := Retarget.split r (k:=2^E-1) (Nat.sub_le ..)
  obtain ⟨precise,_,_,fee,small⟩ := h q
  refine ⟨⟨⟨a,ar,valid,cost⟩,?_⟩,⟨⟨v,vr,precise,fee⟩,?_⟩,?_⟩
  · rintro _ ⟨u,eq,clean,rfl⟩
    exact cost.symm.trans_le (best u eq clean)
  · rintro _ ⟨u,_,acc,rfl⟩
    exact fee.symm.trans_le (small (by omega) u acc)
  rw [Nat.mul_add,Nat.mul_one];omega

theorem at_scale (E : ℕ) (enough : 3≤E) : Nonempty (Corner ↪ Slot E) := by
  apply Function.Embedding.nonempty_of_card_le
  have small : Fintype.card Corner=2^3 := by simp [Corner,Fintype.card_prod,Fintype.card_bool]
  rw [small,Fintype.card_fin]
  exact Nat.pow_le_pow_right (by decide) enough

end Plain

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Plain.total
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Plain.pulse_eq
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Plain.counter
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Plain.at_scale
