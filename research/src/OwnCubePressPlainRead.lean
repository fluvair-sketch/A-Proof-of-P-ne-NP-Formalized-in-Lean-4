import OwnCubePressPlain

/-! Direct control on the very same suppress and pin operations.
For every scale and every subset of open rows this ordinary family
has exactly the same released comparison entries and K15 panels as
the activated source. No Supply is used to compute the control. -/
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
open FinalWeave.Kernel (Panel)
open PNPBlueprint.FixedAlternation.NativeSafety (nativeStepWordEq_FP)
variable {E n : ℕ} {p z : Bits} (S : Finset (Slot E)) (e : Corner ↪ Slot E)

def digits (E : ℕ) : Slot E ≃ Input E :=
  (Fintype.equivFinOfCardEq (show Fintype.card (Input E)=2^E by
    simp [Input])).symm

def w (i j : Slot E) := flags (digits E i) (digits E j)

theorem support (i j : Slot E) (b : Bool) :
    fibre (board E) (w i j) b ↔ i=j ∨ b=true :=
  (real ..).trans (or_congr (digits E).injective.eq_iff Iff.rfl)

theorem direct (i j : Slot E) :
    firstP (board E) (w i j) ∧ (firstNP (board E) (w i j) ↔ i=j) := by
  refine ⟨⟨rfl,true,(support i j true).mpr (.inr rfl)⟩,?_⟩
  constructor
  · rintro ⟨b,rfl,on⟩
    exact ((support i j false).mp on).resolve_right (by decide)
  intro eq
  exact ⟨false,rfl,(support i j false).mpr (.inl eq)⟩

theorem ordinary :
    ∃ test : Bits → Prop, FPPred test ∧
      ∀ (n : ℕ) (x y : Input n), test (pair (List.ofFn x) (List.ofFn y)) ↔
        firstNP (board n) (flags x y) := by
  refine ⟨fun t => pairFst t=pairSnd t,nativeStepWordEq_FP pairFst_mem_FP pairSnd_mem_FP,
    fun n x y => ?_⟩
  simp only [pairFst_pair,pairSnd_pair]
  constructor
  · intro same
    have eq : x=y := by
      funext i
      have e := congrArg (fun v : Bits => v[i.val]?) same
      have h : i.val<(List.ofFn x).length := by simp
      have k : i.val<(List.ofFn y).length := by simp
      simpa only [List.getElem?_eq_getElem h,List.getElem?_eq_getElem k,List.getElem_ofFn,
        Option.some.injEq] using e
    exact ⟨false,rfl,(real x y false).mpr (.inl eq)⟩
  rintro ⟨b,rfl,on⟩
  rw [((real x y false).mp on).resolve_right (by decide)]

def ok (i j : Slot E) :=
  if i∈S then firstP (board E) (w i j) else firstNP (board E) (w i j)
def raw : Square E := Matrix.of fun i j => if ok S i j then 1 else 0
def panel : Panel := fun i j => decide (∃ t, ok S (e i) (e t) ∧ t≠j)

theorem cell (i j : Slot E) : ok S i j ↔ i∈S ∨ i=j := by
  by_cases active : i∈S <;> simp [ok,active,(direct i j).1,(direct i j).2]

theorem raw_eq : raw S=mask S := by ext i j;simp [raw,mask,cell]

theorem panel_eq (i j : Corner) : panel S e i j=true ↔ i≠j ∨ e i∈S := by
  simp only [panel,decide_eq_true_iff,cell,e.injective.eq_iff]
  constructor
  · rintro ⟨t,h|rfl,ne⟩
    · exact .inr h
    exact .inl ne
  rintro (ne|active)
  · exact ⟨i,.inr rfl,ne⟩
  obtain ⟨t,away⟩ := exists_ne j
  exact ⟨t,.inl active,away⟩

theorem same (s : Supply) (P : Pairs p n) (f : Slot E → Input n)
    (yes : z∈SAT.language) (inj : Function.Injective f) (dir : Bool) :
    (∀ i j b, fibre (middle P z) (queryWord P (f i) (f j)) b ↔ fibre (board E) (w i j) b) ∧
    sectionPlane s P z f S dir=raw S ∧ sectionCube s P z f S dir e=panel S e := by
  refine ⟨fun i j b => ?_,(observed s P z f S dir inj yes).trans (raw_eq S).symm,?_⟩
  · obtain ⟨zero,one⟩ := actual_fibre P z (f i) (f j)
    rw [support]
    cases b
    · exact zero.trans (inj.eq_iff.trans (or_iff_left (by decide : false≠true)).symm)
    exact iff_of_true (one.mpr yes) (.inr rfl)
  funext i j
  exact Bool.eq_iff_iff.mpr ((observed_cube s P z f S dir inj yes e i j).trans
    (panel_eq S e i j).symm)
end Plain

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Plain.ordinary
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Plain.raw_eq
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Plain.panel_eq
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Plain.same
