import OwnCubeOrdinary
import OwnCubeTickPrice

/-! The same burden at one and the same actual self-page. The
two procedures are fixed before the length, terminal core and
sampling order. The projection uses the unchanged original gate. -/
namespace CoastlineQ.Own.Cube.Weave
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Feedback.Native
open Saturation.Drop (Contract)
open PNP.Weaving (Supply)
open Bundle
open Context
open Port
open scoped Classical
noncomputable section

variable {s : Supply} {m : Machines} {q : Process m} {G : W → W}
    {K u n : ℕ} {x : Qualified m.A} {b : Board (3*u)} {y : W} {T : Finset W}
    {recorder : Record q m.A x.val b}

def Frontier (m : Machines) (G : W → W) (q : Process m)
    (x : Qualified m.A) (b : Board (3*u)) (r : Record q m.A x.val b) (ρ : Polynomial ℕ) :=
  let p := Shore.page m.A x.val
  let P := Select.packet m.A x.val
  let L := (G p).length
  let row := fun i : r.Early => b.row i
  p.length^3<L ∧ Crossing.shortest p (G p) ∧
  (∀ i, demand p r.finalCode.encode (row i)) ∧
  (EarlyFace p P ρ row r.earlier r.finalCode ↔ p∈Shore.Q) ∧
  (∀ f : Rule r.Early, Reliable P p.length f →
    ∃ h≤P.d+1, Level.Profile m.A x.val ρ L f h) ∧
  (∀ i : r.Early, ∀ h : ℕ,
    Level.Profile m.A x.val ρ L (switch P (observes G p) h i) h) ∧
  (∀ i : r.Early,
    let f := Ordinary.read m.principal p i
    Reliable P p.length f ∧ Cheap P p.length f r.finalCode ∧ SameWord p ρ P f r.finalCode ∧
      ∀ z, ¬Pinned.GoodAt P (mix P f r.earlier) z ↔ z=row i) ∧
  (let g := Context.lift G p r.Early
   Reliable P p.length g ∧ (∀ z, Pinned.GoodAt P (mix P g r.earlier) z) ∧
     ¬SameWord p ρ P g r.finalCode) ∧
  ∀ f : Rule r.Early, Reliable P p.length f → ∀ i j, r.clock i<r.clock j →
    Level.amount P L f (r.code i)≤Level.amount P L f (r.code j) ∧
      Level.coarse p ρ P f (r.code j) ⊆ Level.coarse p ρ P f (r.code i)

set_option maxHeartbeats 1000000 in
theorem at_page (stage : Stage s m q G K u x b y n T recorder)
    (big : 131072≤(Shore.page m.A x.val).length) (ρ : Polynomial ℕ) (contract : Contract ρ) :
    Frontier m G q x b recorder ρ := by
  let p := Shore.page m.A x.val
  let P := Select.packet m.A x.val
  have high : 4096≤p.length := by unfold p;omega
  have large : 7≤p.length^3 :=
    (show 7≤131072^3 by decide).trans (Nat.pow_le_pow_left big _)
  have tied := recorder.instance_at x.property high stage.trail.final.core
  have track : Context.Ordered m.A x.val recorder.earlier
      (fun i => recorder.clock i) (fun i => b.row i) recorder.finalCode
      (b.row recorder.last) (recorder.clock recorder.last) :=
    ⟨high,tied.paid,tied.events,tied.individual,tied.later,tied.last,tied.formed,tied.order⟩
  have shortest := stage.reference.1.1
  have ref := priced_reference (G:=G) shortest.1
  refine ⟨stage.reference.1.2.1,shortest,track.feasible.2,track.iff contract,
    fun f law => Level.exact_profile x.property big shortest contract law,
    fun i h => (Level.sharp x.property big shortest contract ref h i).2,?_,?_,?_⟩
  · intro i
    obtain ⟨a,c,j,_,bad⟩ := Ordinary.exactly (F:=m.principal) m.selects contract track i
    exact ⟨a,c,j,bad (Shore.no x.property)⟩
  · have g := stage.reference.1.2.2.1 recorder.Early
    exact ⟨g.1,g.2.1 recorder.earlier,
      fun echo => (word_iff x.property contract tied.last).mp echo (g.2.2 _).1⟩
  intro f law i j lt
  have cost := Level.increasing x.property high law (recorder.step i) (recorder.correct i)
    (recorder.wf i) (recorder.step j) (recorder.correct j) (recorder.wf j) lt shortest
  exact ⟨cost,(Level.dual x.property large contract shortest f _ _).mp cost⟩

def Programs (m : Machines) (G : W → W) :=
  G∈FP ∧ FPPred (Context.screen G) ∧
  (fun z => Ordinary.emit m.principal (pairFst z) (pairSnd z))∈FP ∧
  FPPred (fun z => Ordinary.inspect m.principal z=true) ∧
  ∀ c, Ordinary.Selects (fun p => Ordinary.emit m.principal p c)

set_option maxHeartbeats 1100000 in
theorem endpoint (s : Supply) :
    ∃ (m : Machines) (q : Process m) (G : W → W) (K N : ℕ),
      Programs m G ∧ 0<K ∧ ∀ u≥N,
      ∃ (x : Qualified m.A) (b : Board (3*u)) (y : W) (n : ℕ)
        (T : Finset W) (record : Record q m.A x.val b),
        Stage s m q G K u x b y n T record ∧
        ∀ ρ : Polynomial ℕ, Contract ρ → Frontier m G q x b record ρ := by
  obtain ⟨m,q,G,K,N,fp,test,positive,h⟩ := joint s
  have qP := NativeSafety.compact_SigmaP_two_in_P_under_collapse (Source.supply ⟨s⟩) Shore.in_level
  refine ⟨m,q,G,K,max N 131072,
    ⟨fp,test,Ordinary.emit_fp m.fp qP,Ordinary.inspect_fp m.fp qP,Ordinary.global m.selects⟩,
    positive,fun u wide => ?_⟩
  obtain ⟨bound,large⟩ := max_le_iff.mp wide
  obtain ⟨x,b,y,n,T,z,stage⟩ := h u bound
  have enough : 131072≤(Shore.page m.A x.val).length := by
    rw [←stage.packet,stage.data.size]
    exact large.trans (Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ m.pos))
  exact ⟨x,b,y,n,T,z,stage,at_page stage enough⟩

end
end CoastlineQ.Own.Cube.Weave
#print axioms CoastlineQ.Own.Cube.Weave.at_page
#print axioms CoastlineQ.Own.Cube.Weave.endpoint
