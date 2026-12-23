import OwnCubeOriginMeeting

/-! Joint endpoint. Fix the original collection of programs once,
before the scale. The list input, the two-row question and the
ordinary input of Q remain different interfaces. No assertion of
strict_joint_replay is made or imported. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

open PNP.Weaving (Supply)
open Port PNP.Replay Context Bundle Plate
open Weave.OddCube (Corner)
variable {m : Machines} {q : Process m} {u : ℕ} {x : Qualified m.A}
    {b : Board (3*u)} {e : Corner ↪ Slot (3*u)}

theorem retained_rows (s : Record q m.A x.val b) (e : Corner ↪ Slot (3*u)) :
    visible b e ⊆ forcedSet (Shore.page m.A x.val) := by
  intro z h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact member.mpr (compulsory (s.correct (e i)))

def Integrated (m : Machines) (q : Process m) (G : Bits → Bits) (C u : ℕ)
    (x : Qualified m.A) (b : Board (3*u)) (n : ℕ) (T : Finset Bits)
    (s : Record q m.A x.val b) (e : Corner ↪ Slot (3*u)) :=
  let p := Shore.page m.A x.val
  let rule := Context.lift G p s.Early
  4096≤p.length ∧ m.D.fn∈FP ∧
    Observation.Boundary s e rule n T ∧
    (∀ U⊆unseen b e T, supplied m p (visible b e ∪ U)∈free s e rule U ↔ U≠unseen b e T) ∧
    ¬Observation.Common s e rule T ∧ ¬Restored s e ∧
    p.length^6≤C*(forcedSet p).card ∧
    Frozen p T m ∧ ∃ P : Pairs p (dimension p), Agreement m p T (visible b e) C P

set_option maxHeartbeats 1700000 in
theorem together (a : Supply) :
    ∃ (m : Machines) (q : Process m) (G : Bits → Bits) (K C N : ℕ),
      Weave.Programs m G ∧ 0<K ∧ 0<C ∧ ∀ u≥N,
      ∃ (x : Qualified m.A) (b : Board (3*u)) (y : Bits) (n : ℕ)
        (T : Finset Bits) (s : Record q m.A x.val b) (e : Corner ↪ Slot (3*u))
        (d : Dialogue Bool (2^(3*u)-1) 0),
        Aligned a m q G K u x b y n T s e d ∧ Integrated m q G C u x b n T s e := by
  obtain ⟨m,q,G,K,N,programs,positive,pages⟩ := Plate.synthesis a
  obtain ⟨_,_,run,_⟩ := m.dec
  have start := Cylinder.alive m.A run
  obtain ⟨C,N₁,pos,scale⟩ := active m.A start
  obtain ⟨J,N₂,_,grid⟩ := combined m.A start
  refine ⟨m,q,G,K,C,max N (max N₁ (max N₂ (max J 4096))),programs,positive,pos,fun u high => ?_⟩
  obtain ⟨x,b,y,n,T,s,e,d,all⟩ := pages u (by omega)
  refine ⟨x,b,y,n,T,s,e,d,all,?_⟩
  have rise : u≤(Shore.page m.A x.val).length := by
    rw [←all.stage.packet,all.stage.data.size]
    exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ m.pos)
  have large : 4096≤(Shore.page m.A x.val).length := by omega
  have a₁ : N₁≤length m.A x := (by omega : N₁≤u).trans rise
  have a₂ : N₂≤length m.A x := (by omega : N₂≤u).trans rise
  obtain ⟨bound,rates,_⟩ := scale x a₁
  obtain ⟨t,E,highT,bill,_,classes⟩ := grid x a₂
  have valid : Shore.page m.A x.val ∈ Shore.dom := NativeSafety.uniformCompactDomain_own _ _
  have core := all.stage.trail.final.core
  obtain ⟨fp,_,_,boundary,works,never⟩ := Observation.actual all large
  exact ⟨large,fp,boundary,fun U sub => (works U sub).2,never,
    must_turn s e large all.latest,bound,
    frozen m valid core highT (show J≤(Shore.page m.A x.val).length by omega) bill classes,
    meet m valid (by omega) pos rates core (retained_rows s e) (Observation.eight e).le⟩

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.retained_rows
#print axioms CoastlineQ.Own.Cube.OriginCut.together
