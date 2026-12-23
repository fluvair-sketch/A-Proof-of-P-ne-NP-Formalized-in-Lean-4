import FWReverseGlobal

/-! Scope of the requested statement at the original terminal
    archive. No nonempty global supply is obtained here. -/
namespace FinalWeave.Reverse
open Complexity
open KnotRoundTrip.Next.Coast.Native (Bits)
open BarrierRoundTrip
open GateSelf OrthCore
open PNP.PrefixLanguage (Live)
open PNP.Transfer (Reader Correct)
open SelfRecognition (ask reserve Encodes)
open SolverImage (Back)
open Parity (liveRow rightBit signal cost event asField reversed single)
open scoped Classical
noncomputable section
variable {p r j z X : Bits} {A : List Bits} {g R S : Bits → Bits} {gate : Three.Gate}
    {k m : ℕ} {M : TM k} {U : ℕ → ℕ} {C : Prog m}

open KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own
open CoastlineQ.Own.Cube.Bundle (Trail Process)
open PNP.Weaving (Supply)

def terminalForce (s : Supply) :=
  ∀ (R g : Bits → Bits) (gate : Three.Gate), R∈FP → Parity.Reduction R → g∈FP →
  (∀ u, Thread.Built u (g u)) → Three.ExactGate g gate →
  ∀ (mach : Cube.Machines) (pr : Process mach) (l h : ℕ) (T : Finset Bits),
    let p := Shore.page mach.A l
    let t := h-2
    let A := (Trail.log pr.writer.fn pr.reader.fn p t).tests
    let fault := Trail.failure pr.writer.fn pr.reader.fn p
    let f := signal R gate p A (fault t) (fault (t+1)) (fault 0)
    Shore.real mach.A l → Cube.Bundle.Output mach pr p h T →
    ∀ (k : ℕ) (M : TM k) (U : ℕ → ℕ),
      Parity.sequence R g gate M U p pr.writer.fn pr.reader.fn h →
      ∀ (m : ℕ) (C : Prog m) (X : Bits),
        TraceTarget.Calculated C → reversed C f → Return C X →
        ∀ i, SelfRecognition.reply s.reader X (liveRow C.alpha i)=1 →
          f false (rightBit i)=true

/-- The counter-instance is drawn from the same supposed solver and its
    cofinal terminal archives. It uses the uniform original gate and the
    one-product ordinary implementation, with its real exported trace. -/
theorem no_force (s : Supply) : ¬terminalForce s := by
  intro force
  obtain ⟨R,S,g,gate,k,M,U,mach,pr,fast,red,_,_,fg,built,exactGate,stages⟩ := actual s
  obtain ⟨u,l,h,T,lo,pos,real,out,seq,fin⟩ := stages 1
  obtain ⟨X,rev,old,_,split0⟩ := fin.1
  have call := force R g gate fast red fg built exactGate mach pr l h T real out k M U seq
    1 single X one_trace old rev
  exact split0.2.1 (fun i hit => call i ((read_target rev s _).1.trans hit))

/-- If the proposed transfer is required of every global supply, it
    is exactly as strong as ruling out a supply. The reverse direction
    is vacuous and does not give a construction. -/
theorem strength :
    (∀ s : Supply, terminalForce s) ↔ Complexity.P ≠ Complexity.NP := by
  constructor
  · intro all eq
    obtain ⟨s⟩ := PNP.ArithmeticTransfer.supply_of_collapse eq
    exact no_force s (all s)
  exact fun ne s => (ne (CoastlineQ.Own.Source.supply ⟨s⟩)).elim

theorem source_iff :
    (∀ s : Supply, terminalForce s) ↔ PNP.ArithmeticTransfer.SourceTransfer := by
  rw [PNP.ArithmeticTransfer.source_iff_no_supply]
  exact ⟨fun all ⟨s⟩ => no_force s (all s),fun h s => (h ⟨s⟩).elim⟩

end
end FinalWeave.Reverse
#print axioms FinalWeave.Reverse.no_force
#print axioms FinalWeave.Reverse.strength
#print axioms FinalWeave.Reverse.source_iff
