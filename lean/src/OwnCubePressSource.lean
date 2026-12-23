import OwnCubePressMemory

/-! Do not supply a standalone positive SAT instance to trigger
a twist. Use the original polynomial reduction of the failure of
the very same candidate on the same packet. The middle word is
the full arity presentation of the new labelled formula. -/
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

open Weave.OddCube (Corner)
open Feedback.Native (demand)
open Saturation hiding W
variable {p c y : Bits} {n E : ℕ} {R : Bits → Bits} {q : Polynomial ℕ}

def SourceTest (R : Bits → Bits) :=
  ∀ p∈Shore.dom, ∀ c, R (pair p c)∈SAT.language ↔
    ∃ r, r.length=Shore.width p ∧ ¬demand p c r

theorem reduce :
    ∃ R∈FP, SourceTest R ∧ ∃ q : Polynomial ℕ, Drop.Contract q ∧
      CorrectReduction Shore.bodyᶜ q R := by
  obtain ⟨q,contract⟩ := Shore.contract
  obtain ⟨R,fp,ok⟩ := SAT.NPHard_language (polyExistsLang q Shore.bodyᶜ)
    (exists_bound q (P_compl contract.cheap))
  have cut : CorrectReduction Shore.bodyᶜ q R := by
    intro p c
    rw [panel,Elevator.Screen.holds,←ok]
    simp [Pass,mem_polyExistsLang]
  refine ⟨R,fp,?_,q,contract,cut⟩
  intro p valid c
  rw [←ok,mem_polyExistsLang]
  constructor
  · rintro ⟨r,_,bad⟩
    have no : ¬demand p c r := bad
    exact ⟨r,Classical.byContradiction (fun wrong =>
      no (contract.off _ _ _ valid wrong)),no⟩
  rintro ⟨r,w,bad⟩
  exact ⟨r,w.trans_le ((contract.bound _).trans (polynomial_eval_mono_nat q
    (by rw [pair_length];omega))),bad⟩

theorem source_iff (test : SourceTest R) (valid : p∈Shore.dom) :
    R (pair p c)∈SAT.language ↔ ¬Crossing.Full p c := by
  rw [test _ valid c]
  constructor
  · rintro ⟨r,w,no⟩ all
    exact no (all.2 _ w)
  intro no
  by_contra! none
  exact no ⟨valid,none⟩

theorem from_fault (test : SourceTest R) (valid : p∈Shore.dom) (hit : Fault p c y) :
    R (pair p c)∈SAT.language :=
  (test p valid c).mpr ⟨y,hit.2.1,(hit.2.2 y hit.2.1).mpr rfl⟩

variable (P : Pairs p n) (f : Slot E → Input n) (e : Corner ↪ Slot E)

theorem same_candidate (test : SourceTest R) (valid : p∈Shore.dom)
    (inj : Function.Injective f) (c : Bits) :
    let z := R (pair p c)
    (mismatch P z f e ↔ twist P z f e) ∧
    (twist P z f e ↔ ¬Crossing.Full p c) ∧
    (∀ ρ, Drop.Contract ρ → (¬twist P z f e ↔ Drop.output (Drop.folded ρ p c)=1)) := by
  obtain ⟨a,h⟩ := crossed_iff P (R (pair p c)) f e inj
  have full := h.trans (source_iff test valid)
  exact ⟨a.trans h.symm,full,fun ρ law =>
    (not_congr full).trans (not_not.trans (Drop.ordinary law _ _).symm)⟩

theorem whole_page (test : SourceTest R) (valid : p∈Shore.dom)
    (inj : Function.Injective f) :
    p∈Shore.Q ↔ ∃ c : Bits, c.length≤p.length^3 ∧ ¬twist P (R (pair p c)) f e := by
  rw [Shore.original]
  constructor
  · rintro ⟨_,c,fee,ok⟩
    exact ⟨c,fee,fun turn => (same_candidate P f e test valid inj c).2.1.mp turn ⟨valid,ok⟩⟩
  rintro ⟨c,fee,stable⟩
  have all : Crossing.Full p c := Classical.byContradiction fun bad =>
    stable ((same_candidate P f e test valid inj c).2.1.mpr bad)
  exact ⟨valid,c,fee,all.2⟩

theorem keys (s : Supply) (fp : R∈FP) :
    (fun u => middle P (R u))∈FP ∧ (∀ d, pairRead s d∈FP) := by
  have first := mem_FP_comp fp (Switch.produces P)
  have second := mem_FP_comp first (programs s).1
  exact ⟨second,transmitted s⟩

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.reduce
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.source_iff
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.from_fault
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.same_candidate
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.whole_page
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.keys
