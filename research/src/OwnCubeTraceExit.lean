import OwnCubeTraceBoard

/-! Both sides refer to the same genuinely generated terminal core.
The history is never required as a free input of an ordinary Q
program. The original and predicate-level tables agree on every
represented circuit. -/
namespace CoastlineQ.Own.Cube.Bundle.Record
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Feedback.Native
open Saturation.Drop (Contract folded output on_bad words)
open FinalWeave.Cube
open Context
open Port
open scoped Classical
noncomputable section

variable {m : Machines} {q : Process m} {j E l : ℕ} {A : TM j}
    {T : Finset W} {b : Board E} (s : Record q A l b) {ρ : Polynomial ℕ}

def earlier (i : s.Early) := s.code i
def finalCode := s.code s.last

def EndReading (s : Record q A l b) (f : Rule s.Early) :=
  let P := Select.packet A l
  ∃ t y, P.D.toTM.reachesIn t P.cfg y ∧ P.D.toTM.halted y ∧ y.output.cells 1≠Γ.one ∧
    64*t≤P.d ∧ (∀ i : s.Early, s.clock i+1<t) ∧
    Carries P f t y (zero s.Early) ∧ Signal P f t y

def JointFacts (s : Record q A l b) (T : Finset W) (ρ : Polynomial ℕ) :=
  let p := Shore.page A l
  let P := Select.packet A l
  ∀ f : Rule s.Early, Reliable P p.length f →
    ((SameRows p P f s.finalCode ↔ SameWord p ρ P f s.finalCode) ∧
     (SameWord p ρ P f s.finalCode ↔ ¬Positive P f (b.row s.last))) ∧
    (SameWord p ρ P f s.finalCode →
      ∃ i : s.Early, b.row i∈T ∧ ¬Pinned.GoodAt P (mix P f s.earlier) (b.row i)) ∧
    (Solves P T f s.earlier →
      EndReading s f ∧ Passes P f s.finalCode ∧ ¬Cheap P p.length f s.finalCode ∧
      Saturation.Drop.output (Context.table P (diagonal P f s.finalCode))=1 ∧
      ∀ c : W, c.length≤p.length^3 → Saturation.Drop.output (folded ρ p c)=0xd93)

set_option maxHeartbeats 1100000 in
theorem consequences (real : Shore.real A l) (big : 4096≤(Shore.page A l).length)
    (core : Core (Shore.page A l) T) (contract : Contract ρ) :
    JointFacts s T ρ := by
  let P := Select.packet A l
  have tied := s.instance_at real big core
  intro f law
  obtain ⟨same,bit,word⟩ := exact_bit real contract law tied.later tied.last tied.formed
  refine ⟨⟨same,bit⟩,fun cost => ?_,fun done => ?_⟩
  · obtain ⟨i,miss⟩ := tied.loss contract law cost
    exact ⟨i,(compulsory (s.correct i)).2 _ core,miss⟩
  have all := Context.full law core tied.paid tied.individual done
  have diag := Context.replace big law tied.events tied.individual all
    tied.later tied.last tied.formed tied.order
  have pulse := word ((rise law tied.later tied.last tied.formed).mp diag)
  refine ⟨?_,diag,no_discount real diag,pulse⟩
  obtain ⟨t,y,path,stop,no,cap,early⟩ := s.terminal real
  have limit : t≤P.d := (Nat.le_mul_of_pos_left t (by decide : 0<64)).trans cap
  have carry := Context.empty (P:=P) (Shore.time_level A l) big (Select.codec A l) (Select.space A l)
    law all (fun i => Chrono.miss (tied.events i) (tied.individual i))
    (Context.vanishing tied.events tied.individual) path limit early
  have high : 7≤(Shore.page A l).length^3 :=
    (by decide : 7≤4096^3).trans (Nat.pow_le_pow_left big _)
  exact ⟨t,y,path,stop,no,cap,early,carry,Context.signal law high (Select.codec A l) limit stop carry⟩

def Alternatives (s : Record q A l b) (T : Finset W) (ρ : Polynomial ℕ) (G : W → W) :=
  let p := Shore.page A l
  let P := Select.packet A l
  ∀ i : s.Early, ∀ u v : Bool,
    ((∃ f : Rule s.Early, Context.Pair p ρ P T s.earlier s.finalCode f u v) ↔
      ¬(u=true ∧ v=true)) ∧
    ∀ t : ℕ, let f := switch P (observes G p) t i
      (∀ w x, screen G (Context.input p w t (x i)) ↔ f w x=true) ∧
      (Context.Pair p ρ P T s.earlier s.finalCode f u v ↔
        (u=true ↔ t≤s.clock i+1) ∧ (v=true ↔ s.clock s.last+1<t))

theorem options (real : Shore.real A l) (big : 4096≤(Shore.page A l).length)
    (core : Core (Shore.page A l) T) (contract : Contract ρ) {G : W → W} (moves : Moves A l G) :
    Alternatives s T ρ G := by
  have linked := s.instance_at real big core
  intro i u v
  exact ⟨linked.exact contract i u v,fun t =>
    ⟨(moves.2 ρ contract t s.Early i).1,linked.on_switch contract moves.1 t i u v⟩⟩

end
end CoastlineQ.Own.Cube.Bundle.Record
#print axioms CoastlineQ.Own.Cube.Bundle.Record.consequences
#print axioms CoastlineQ.Own.Cube.Bundle.Record.options
