import OwnCubeObservationPacking
import CubeSemanticOrbit

/-! A fixed FP fallback program on the ordinary page alone.
On qualified pages it fails precisely the initial-head class.
The proof uses the existing semantic chooser of the topology line.
It never receives the set of mandatory rows as a parameter. -/
namespace CoastlineQ.Own.Cube.Observation
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port PNP.Replay Bundle Context Plate
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

open Saturation hiding W
open PNPBlueprint.FixedAlternation.NativeSafety
open BarrierRoundTrip
variable {p z c : W} {j l : ℕ} {A : TM j} {J : W → W}

def Default (H : W → W) := ∀ (j : ℕ) (A : TM j) (l : ℕ),
  Shore.real A l → 131072≤(Shore.page A l).length →
  let p := Shore.page A l
  H p∈cover p (forcedSet p) ∧ misses p (H p)=Head.names A l

attribute [local irreducible] Head.names

set_option maxHeartbeats 1100000 in
theorem fallback (gives : Semantic.gives J) : Default (Semantic.left J) := by
  intro j A l real large
  let p := Shore.page A l
  have valid : p∈Shore.dom := uniformCompactDomain_own A l
  have neg : p∉Shore.Q := Shore.no real
  obtain ⟨T,core⟩ := core_exists valid neg
  obtain ⟨C,sole⟩ := Head.real_test real large
  have auto := Head.actual A l
  have req := Semantic.primary sole auto
  let c := Semantic.left J p
  have ok : Semantic.allows p (Head.automatic p) c :=
    gives _ _ ((Semantic.exact _ _).mp req)
  have sub : misses p c ⊆ Head.names A l := by
    intro r bad
    obtain ⟨w,f⟩ := missed.mp bad
    have eq := ok.2 r w f C.encode sole.1.2
    exact Head.mem.mpr ((sole.2 _).mp (mt eq.mpr ((sole.2 _).mpr auto)))
  obtain ⟨tiny,_,dis,_⟩ := names_or_one (C:=C) sole core
  have eq : misses p c=Head.names A l := Finset.Subset.antisymm sub
    (Classical.byContradiction (fun gap => tiny.2 _ ⟨sub,gap⟩ (fun _ k => excludes k ok.1)))
  have typed : forcedSet p ⊆ Checks p := fun _ h => checks.mpr (member.mp h).1
  exact ⟨(clear_rows typed ok.1).mpr (eq.symm ▸ dis),eq⟩

theorem choose_default (eq : Complexity.P=Complexity.NP) :
    ∃ H∈FP, Default H := by
  obtain ⟨F,fp,f⟩ := Semantic.uniform eq
  exact ⟨Semantic.left F,(Semantic.cost fp id_mem_FP).1,fallback f⟩

def resultOr (m : Machines) (H : W → W) (u : W) :=
  let p := pairFst u
  if Solo p (m.D.fn u) then m.F (pair p (m.R.fn (pair p (m.D.fn u)))) else H p

def normalized (m : Machines) (H : W → W) (u : W) :=
  if pair u (resultOr m H u) ∈ Feedback.Native.body then resultOr m H u else m.D.fn u

theorem costs (eq : Complexity.P=Complexity.NP) (m : Machines) (h : J∈FP) :
    normalized m J∈FP := by
  have d : m.D.fn∈FP := ⟨m.D.power,m.D.k,m.D.M,m.D.time,m.D.run,m.D.poly⟩
  have r : m.R.fn∈FP := ⟨m.R.power,m.R.k,m.R.M,m.R.time,m.R.run,m.R.poly⟩
  have pos := mem_FP_comp (mem_FP_pair pairFst_mem_FP d) r
  have alt : resultOr m J∈FP :=
    (solo_fp eq pairFst_mem_FP d).ite_mem_FP
      (mem_FP_comp (mem_FP_pair pairFst_mem_FP pos) m.repr)
      (mem_FP_comp pairFst_mem_FP h)
  have test : FPPred (fun u => u∈Feedback.Native.body) :=
    exists_decisionFn_of_mem_P Feedback.Native.cheap
  exact (test.comp (mem_FP_pair id_mem_FP alt)).ite_mem_FP alt d

theorem still_chooses (m : Machines) (H : W → W) : chooses (normalized m H) := by
  intro p S typed fits
  unfold Feedback.Native.print normalized
  split
  · next yes => exact (Feedback.Native.check typed).mp yes
  exact m.chooses p S typed fits

end
end CoastlineQ.Own.Cube.Observation
#print axioms CoastlineQ.Own.Cube.Observation.fallback
#print axioms CoastlineQ.Own.Cube.Observation.choose_default
#print axioms CoastlineQ.Own.Cube.Observation.costs
#print axioms CoastlineQ.Own.Cube.Observation.still_chooses
