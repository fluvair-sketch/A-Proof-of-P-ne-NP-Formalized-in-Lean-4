import OwnCubeOriginGrid
import OwnCubeObservationFresh

/-! Extend the argument of CubeHeadNames from the initial heads
to any distinct ordered address pair. This also covers malformed
candidate strings, since acceptance on an active INIT forces
genuine serialized circuit syntax. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open Saturation hiding W
open Feedback.Native (demand)
variable {j : ℕ} {A : TM j} {q : Qualified A} {x y z : Bits} {h : Addr}

theorem spelling (distinct : distinctB h=true) (a : Initial (packet A q) h x) :
    Aliases.init (Shore.page A q.val) x ∧
    NativeSafety.distinctB (NativeSafety.initialAddr (k:=2) (Aliases.clock (Shore.page A q.val)) x)=true := by
  let P := packet A q
  have v : Shore.page A q.val∈Shore.dom := NativeSafety.uniformCompactDomain_own A q.val
  have time : Aliases.clock (Shore.page A q.val)=P.w :=
    (Aliases.clock_width v).trans (Size.clock A q).symm
  rw [Aliases.init,time,NativeSafety.distinctB_correct]
  refine ⟨Aliases.encoded (machine A) a,?_⟩
  have addr : Shore.address ∘ (NativeSafety.initialAddr (k:=2) P.w x)=h :=
    (Shore.slots P.w x).trans (Coast.Native.decoded_initial_addr _ _ _ a).symm
  intro i k e
  apply (Coast.Native.distinctB_correct _).mp distinct
  rw [←addr,Function.comp_apply,Function.comp_apply,e]

theorem size (distinct : distinctB h=true) (a : Initial (packet A q) h x) : x.length=Shore.width (Shore.page A q.val) :=
  (spelling distinct a).1.1

set_option maxHeartbeats 950000 in
theorem typed (distinct : distinctB h=true) (a : Initial (packet A q) h x) (pass : demand (Shore.page A q.val) z x) :
    ∃ C : RawCircuit, z=C.encode := by
  obtain ⟨yes,bound⟩ := spelling distinct a
  let p := Shore.page A q.val
  let d := pairFst p
  let t := pairSnd p
  let w := Aliases.clock p
  have v := ((Shore.applies ..).mp pass).2
  simp only [Shore.rawTest,NativeSafety.uniformCompactWorker,pairFst_pair,pairSnd_pair] at v
  unfold NativeSafety.virtualTrialDispatcher at v
  unfold Aliases.init Aliases.clock at yes
  rw [ite_eq_left yes] at v
  have arm : NativeSafety.virtualInitArm w 2 z (NativeSafety.actualMeteredPhaseWord d) d t x=[true] := v
  unfold NativeSafety.virtualInitArm at arm
  rw [ite_eq_left ((NativeSafety.initGuard_exact w z x yes.1).mpr bound)] at arm
  exact OwnerRows.Cube.strictCode z (NativeSafety.virtualInitPayload w 2
    (NativeSafety.actualMeteredPhaseWord d) d t x) (List.cons.inj arm).1

theorem transfer (distinct : distinctB h=true) (a : Initial (packet A q) h x) (b : Initial (packet A q) h y)
    (pass : demand (Shore.page A q.val) z x) : demand (Shore.page A q.val) z y := by
  obtain ⟨C,rfl⟩ := typed distinct a pass
  have eq : Shore.rawTest (Shore.page A q.val) C.encode y=Shore.rawTest (Shore.page A q.val) C.encode x := by
    rw [Shore.worker,Shore.worker,Shore.time_level]
    let P := packet A q
    let H := CoastlineQ.Own.inv P C
    exact congrArg (fun v : Bool => [v])
      ((Coast.Native.testTrialBits_valid P.D.toTM P.cfg P.d P.w P.state H y _ b).trans
        (Coast.Native.testTrialBits_valid P.D.toTM P.cfg P.d P.w P.state H x _ a).symm)
  exact (Shore.applies ..).mpr ⟨NativeSafety.uniformCompactDomain_own A q.val,
    eq.trans ((Shore.applies ..).mp pass).2⟩

theorem same (distinct : distinctB h=true) (a : Initial (packet A q) h x) (b : Initial (packet A q) h y) :
    Aliases.eqRow (Shore.page A q.val) x y :=
  ⟨(size distinct b).trans (size distinct a).symm,fun _ => ⟨transfer distinct b a,transfer distinct a b⟩⟩

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.same
