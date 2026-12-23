import CubeHeadTest
import CubeKAlias
import LatticeExtract

/-! Names of the ordered initial head pair are equivalent for ALL
candidate strings. On such a row, success forces actual raw syntax. -/
namespace KnotRoundTrip.Next.Saturation.Head
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own PNPBlueprint.FixedAlternation
open Feedback.Native (demand)
open scoped Classical
noncomputable section
variable {j pad : ℕ} {M : TM j} {x y z : W}
abbrev home (M : TM j) (pad : ℕ) (r : W) := key (Select.packet M pad) r

theorem spelling (a : home M pad x) :
    Aliases.init (Shore.page M pad) x ∧
    NativeSafety.distinctB (NativeSafety.initialAddr (k:=2) (Aliases.clock (Shore.page M pad)) x)=true := by
  let P := Select.packet M pad
  have v : Shore.page M pad∈Shore.dom := NativeSafety.uniformCompactDomain_own M pad
  have time : Aliases.clock (Shore.page M pad)=P.w :=
    (Aliases.clock_width v).trans (Shore.time_level M pad).symm
  rw [Aliases.init,time,NativeSafety.distinctB_correct]
  refine ⟨Aliases.encoded (machine M) a,?_⟩
  have addr : Shore.address ∘ (NativeSafety.initialAddr (k:=2) P.w x)=startPair P :=
    (Shore.slots P.w x).trans (Coast.Native.decoded_initial_addr _ _ _ a).symm
  intro i k e
  apply (Coast.Native.distinctB_correct _).mp (distinct P)
  rw [←addr,Function.comp_apply,Function.comp_apply,e]

theorem size (a : home M pad x) : x.length=Shore.width (Shore.page M pad) :=
  (spelling a).1.1

set_option maxHeartbeats 950000 in
theorem typed (a : home M pad x) (pass : demand (Shore.page M pad) z x) :
    ∃ C : RawCircuit, z=C.encode := by
  obtain ⟨yes,bound⟩ := spelling a
  let p := Shore.page M pad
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

theorem transfer (a : home M pad x) (b : home M pad y)
    (pass : demand (Shore.page M pad) z x) : demand (Shore.page M pad) z y := by
  obtain ⟨C,rfl⟩ := typed a pass
  have eq : Shore.rawTest (Shore.page M pad) C.encode y=Shore.rawTest (Shore.page M pad) C.encode x := by
    rw [Shore.worker,Shore.worker]
    let P := Select.packet M pad
    let H := CoastlineQ.Own.inv P C
    exact congrArg (fun v : Bool => [v])
      ((Coast.Native.testTrialBits_valid P.D.toTM P.cfg P.d P.w P.state H y _ b).trans
        (Coast.Native.testTrialBits_valid P.D.toTM P.cfg P.d P.w P.state H x _ a).symm)
  exact (Shore.applies ..).mpr ⟨NativeSafety.uniformCompactDomain_own M pad,
    eq.trans ((Shore.applies ..).mp pass).2⟩

theorem same (a : home M pad x) (b : home M pad y) :
    Aliases.eqRow (Shore.page M pad) x y :=
  ⟨(size b).trans (size a).symm,fun _ => ⟨transfer b a,transfer a b⟩⟩

end
end KnotRoundTrip.Next.Saturation.Head

