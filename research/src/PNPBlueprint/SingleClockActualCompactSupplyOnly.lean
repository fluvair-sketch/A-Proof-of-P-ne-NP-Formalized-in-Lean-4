import PNPBlueprint.SingleClockActualCompactCofinalReduction
import Complexitylib.Classes.PH
import Complexitylib.Classes.NP.Verifier.Linear
import Complexitylib.Classes.P.DecisionFn
import Complexitylib.Classes.P.Unary
import Complexitylib.Classes.P.Cobham.Internal

namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.Cobham

/-- Under P=NP the standard linear witness machine suffices: expand only
the polynomial input ruler and pull the padded P language back in P. -/
theorem compact_exists_in_P_under_collapse (hEq : P = NP) (p : Polynomial Nat)
    {M : Language} (hM : M ∈ P) : polyExistsLang p M ∈ P := by
  let pack := fun x => pair x (polyRuler p x)
  let K : Language := {z |
    pair (pairFst (pairFst z)) (pairSnd z) ∈ M ∧
      (pairSnd z).length ≤ (polyRuler p (pairFst (pairFst z))).length}
  have hf := mem_FP_comp Cobham.fstBlock_mem_FP Cobham.fstBlock_mem_FP
  have hpack : pack ∈ FP := Cobham.pairFn_mem_FP id_mem_FP (polyRulerFn_mem_FP p id_mem_FP)
  have hk1 : {z | pair (pairFst (pairFst z)) (pairSnd z) ∈ M} ∈ P :=
    mem_P_preimage (Cobham.pairFn_mem_FP hf Cobham.sndBlock_mem_FP) hM
  have hk2 : {z | (pairSnd z).length ≤ (polyRuler p (pairFst (pairFst z))).length} ∈ P :=
    (FPPred.le (UnaryFn.length Cobham.sndBlock_mem_FP)
      (UnaryFn.length (polyRulerFn_mem_FP p hf))).mem_P
  have hk : K ∈ P := P_inter hk1 hk2
  let U : Language := {z | ∃ y : List Bool, y.length ≤ z.length+1 ∧ pair z y ∈ K}
  have hu : U ∈ P := hEq.symm ▸ mem_NP_of_linear_witness hk (fun _ => Iff.rfl)
  have he : polyExistsLang p M = pack ⁻¹' U := by
    ext x
    rw [mem_polyExistsLang]
    change (∃ w : List Bool, w.length ≤ p.eval x.length ∧ pair x w ∈ M) ↔
      ∃ y : List Bool, y.length ≤ (pack x).length+1 ∧ pair (pack x) y ∈ K
    constructor
    · rintro ⟨y,hy,hm⟩
      refine ⟨y,?_,?_⟩
      · rw [show (pack x).length = 2*x.length+2+p.eval x.length by simp [pack,polyRuler_length]]
        omega
      · simpa [K,pack,polyRuler_length] using And.intro hm hy
    · rintro ⟨y,_,hy⟩
      have hh : pair x y ∈ M ∧ y.length ≤ p.eval x.length := by
        simpa [K,pack,polyRuler_length] using hy
      exact ⟨y,hh.2,hh.1⟩
  rw [he]
  exact mem_P_preimage hpack hu

theorem compact_forall_in_P_under_collapse (hEq : P = NP) (p : Polynomial Nat)
    {M : Language} (hM : M ∈ P) : polyForallLang p M ∈ P := by
  have h := P_compl (compact_exists_in_P_under_collapse hEq p (P_compl hM))
  rw [compl_polyExistsLang,compl_compl] at h
  exact h

theorem compact_SigmaP_two_in_P_under_collapse (hEq : P = NP) :
    SigmaP 2 ⊆ P := by
  intro M hM
  rw [show (2:Nat)=1+1 by decide,SigmaP_succ,PiP_one] at hM
  obtain ⟨p,L,hL,rfl⟩ := hM
  obtain ⟨q,B,hB,rfl⟩ := hL
  exact compact_exists_in_P_under_collapse hEq p
    (compact_forall_in_P_under_collapse hEq q hB)


/-- This is the complete fixed-quadratic conditional. The one remaining
mathematical assumption is a single fixed code-size-degree cofinal supply;
the actual class and the native public-decider bridge are discharged. -/
theorem actualCompact_diagonal_supply_only (k : Nat) (hk : 0 < k)
    (budget : Polynomial Nat) (hSupply : actualCofinalRejectingSupply k budget) : P ≠ NP :=
  actualCompact_diagonal_of_cofinalSupply k hk budget
    (fun he => compact_SigmaP_two_in_P_under_collapse he (actualUniformCompactLanguage_SigmaP_two k budget))
    hSupply

end PNPBlueprint.FixedAlternation.NativeSafety


namespace PNPBlueprint.FixedAlternation.NativeSafety
open Complexity Complexity.TM Complexity.CircuitCode

/-- One correctly budgeted actual packet run already suffices. The
time-bearing assumption is the literal compiled run, not abstract Q
membership nor a new clock. -/
theorem actualCompact_packet_mismatch_of_shortReader (k : Nat) (hk : 0 < k)
    (budget : Polynomial Nat) {j : Nat} (D : TM j) (pad : Nat)
    (hRun : PacketRunAt (actualCompactQ k budget) (fun N => (N+1)^2)
      (nativePackedCompilerTM D) pad)
    (hReader : ShortActualIndexedReader D k pad budget) : False := by
  obtain ⟨hfit,hphase⟩ := actualPhaseCanonical_checks D
  obtain ⟨T,ht,c,hr,hh,hbit⟩ := nativeQuadraticPacket_rawReplay D k pad hRun
  have hn : c.output.cells 1 ≠ Γ.one := by
    intro hy
    exact (uniformCompactLanguage_sound D k pad T actualMeteredPhaseWord budget hfit hphase
      hk c hr hh hy ht) (hbit.mpr hy)
  have hy := uniformCompactLanguage_complete_of_indexed_trace D k pad T actualMeteredPhaseWord
    budget hfit hphase hk c hr hh hn hReader
  exact hn (hbit.mp hy)

/-- Choose one genuine polynomial decider of the exact fixed Q under its
membership in P. A single budgeted run with a proof of its physical
quadratic bound is enough. No all-decider or cofinal requirement. -/
def actualSelectedCompiledSupply (k : Nat) (budget : Polynomial Nat) : Prop :=
  actualCompactQ k budget ∈ P →
    ∃ (j a : Nat) (D : TM j) (U : Nat → Nat),
      D.DecidesInTime (actualCompactQ k budget) U ∧ U =O (· ^ a) ∧
      ∃ pad : Nat,
        PacketRunAt (actualCompactQ k budget) (fun N => (N+1)^2) (nativePackedCompilerTM D) pad ∧
        ShortActualIndexedReader D k pad budget

/-- To avoid computing the real threshold one can instead supply cofinal
readers for the one chosen decider. Supply is only required when all
actual late replays reject; that premise follows by soundness. -/
def actualSelectedRejectingCofinalSupply (k : Nat) (budget : Polynomial Nat) : Prop :=
  actualCompactQ k budget ∈ P →
    ∃ (j a : Nat) (D : TM j) (U : Nat → Nat),
      D.DecidesInTime (actualCompactQ k budget) U ∧ U =O (· ^ a) ∧
      ∀ cut, (∀ pad ≥ cut, ActualPostPrepReject D k pad) →
        ∃ pad ≥ cut, ShortActualIndexedReader D k pad budget

theorem actualSelectedCofinal_to_one (k : Nat) (hk : 0 < k)
    (budget : Polynomial Nat) (h : actualSelectedRejectingCofinalSupply k budget) :
    actualSelectedCompiledSupply k budget := by
  intro hP
  obtain ⟨j,a,D,U,hD,hU,hR⟩ := h hP
  obtain ⟨_,cut,hRun⟩ := native_ownMutableCompiler_certificate D U hD hU
  have hReject (pad : Nat) (hpad : cut ≤ pad) : ActualPostPrepReject D k pad := by
    obtain ⟨hf,hp⟩ := actualPhaseCanonical_checks D
    obtain ⟨T,ht,c,hr,hh,hbit⟩ := nativeQuadraticPacket_rawReplay D k pad (hRun pad hpad)
    have hno : c.output.cells 1 ≠ Γ.one := by
      intro hy
      exact (uniformCompactLanguage_sound D k pad T actualMeteredPhaseWord budget hf hp
        hk c hr hh hy ht) (hbit.mpr hy)
    exact ⟨T,c,ht,hr,hh,hno⟩
  obtain ⟨pad,hpad,hReader⟩ := hR cut hReject
  exact ⟨j,a,D,U,hD,hU,pad,hRun pad hpad,hReader⟩

theorem actualCompact_diagonal_selected_supply_only (k : Nat) (hk : 0 < k)
    (budget : Polynomial Nat) (h : actualSelectedCompiledSupply k budget) : P ≠ NP := by
  intro he
  have hP : actualCompactQ k budget ∈ P :=
    compact_SigmaP_two_in_P_under_collapse he (actualUniformCompactLanguage_SigmaP_two k budget)
  obtain ⟨j,a,D,U,hD,hU,pad,hRun,hReader⟩ := h hP
  exact actualCompact_packet_mismatch_of_shortReader k hk budget D pad hRun hReader

theorem actualCompact_diagonal_selected_cofinal_only (k : Nat) (hk : 0 < k)
    (budget : Polynomial Nat) (h : actualSelectedRejectingCofinalSupply k budget) : P ≠ NP :=
  actualCompact_diagonal_selected_supply_only k hk budget (actualSelectedCofinal_to_one k hk budget h)

end PNPBlueprint.FixedAlternation.NativeSafety
