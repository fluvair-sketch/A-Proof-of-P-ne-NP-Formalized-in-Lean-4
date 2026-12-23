import OwnCubePressEveryRow

/-! The finite label is also necessary for reproducing all binary
probe outputs. The table computing the sum in Fin 2 is an actual
probe, recovering one data signal at each positive degree. -/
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
open VerifierLift.Binary (signal raw)
open PNP.TriangleSimulation (Probe)
variable {E : ℕ} {x y : Input E}

def sensor (d : ℕ) : Probe :=
  ⟨d,2,⟨fun a b => a+b,fun j => if j=1 then 1 else 0⟩⟩

theorem read_signal (q : LivePairs.Query) (d : ℕ) :
    (sensor d).answer (raw q)=(signal q d).val := by
  have split : VerifierLift.Binary.Split (fun a b => a+b) 0 := by
    intro a b c
    change a+b+(b+c)=a+c+0
    rw [← add_assoc,add_assoc a b b,VerifierLift.Binary.double,add_zero,add_zero]
  have positive : 0<VerifierLift.Binary.clock q d := by
    unfold VerifierLift.Binary.clock PNP.TriangleSimulation.radius;positivity
  apply congrArg Fin.val
  exact (VerifierLift.Binary.split_apex split (VerifierLift.Binary.active (raw q)) positive).trans
    (add_zero _)

abbrev Probe₂ := {c : Probe // 0<c.size ∧ c.size≤2 ∧ 0<c.degree}
abbrev History (E : ℕ) := Input E → Probe₂ → ℕ

def record (x : Input E) : History E := fun j c => c.val.answer (request (code x j))

theorem read_iff :
    record x=record y ↔ codeword x=codeword y := by
  constructor
  · intro eq
    funext i
    let c : Probe₂ := ⟨sensor (i.val+1),⟨(by decide : 0<2),le_rfl,Nat.succ_pos _⟩⟩
    let z : Input E := fun _ => false
    have same := congrFun (congrFun eq z) c
    change (sensor (i.val+1)).answer (raw (question x z))=
      (sensor (i.val+1)).answer (raw (question y z)) at same
    rw [read_signal,read_signal] at same
    exact Fin.ext same
  intro eq
  funext j c
  exact preserves eq j c.val c.property.1 c.property.2.1 c.property.2.2

theorem any_column (j : Input E) :
    record x j=record y j ↔ record x=record y := by
  refine ⟨fun same => read_iff.mpr ?_,fun eq => congrFun eq _⟩
  funext i
  let c : Probe₂ := ⟨sensor (i.val+1),⟨(by decide : 0<2),le_rfl,Nat.succ_pos _⟩⟩
  have atJ := congrFun same c
  change (sensor (i.val+1)).answer (raw (question x j))=
    (sensor (i.val+1)).answer (raw (question y j)) at atJ
  rw [read_signal,read_signal] at atJ
  have eq : signal (question x j) (i.val+1)=signal (question y j) (i.val+1) := Fin.ext atJ
  exact congrArg Prod.snd (shift question frontWord backWord pair_shape row_size col_size
    (i.val+1) eq (fun _ => false))
end Shared.Binary

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.read_signal
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.read_iff
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Shared.Binary.any_column
