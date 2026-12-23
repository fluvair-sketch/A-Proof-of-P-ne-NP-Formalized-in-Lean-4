import FWLastChoice

/-! All negative candidates on one page give exactly the same
    signed response histories at every fixed mask. This is equality
    of Replay.Run, not equality of the source machine configurations. -/
namespace FinalWeave.LastStep
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own.Cube.OriginCut
open Feedback.Native (demand agrees)
open PNP.Replay (Slot)
open PNP.Weaving (Supply)
open Pairs (Input)
open _root_.Weave.OddCube (Corner)
open CoastlineQ.Own.Cube.Bundle (Trail)
open CoastlineQ.Own.Cube.Bundle.Trail (log failure answer)
open scoped Classical
noncomputable section
variable {p z v c : Bits} {R F H : Bits → Bits} {n E u t : ℕ} {T : Finset Bits}

theorem same_answers (s : Supply) (P : Pairs p n) (f : Slot E → Input n)
    (a : z∈SAT.language) (b : v∈SAT.language) :
    Refund.answers s P z f = Refund.answers s P v f := by
  funext k
  ext i j
  by_cases early : k≤n+n
  · simp only [Refund.answers,Matrix.of_apply,IndexSAT.Switch.before _ _ _ _ _ early,
      a,b,or_true,ite_true]
  simp only [Refund.answers,Matrix.of_apply,IndexSAT.Switch.after _ _ _ _ _ (lt_of_not_ge early)]

theorem same_run (s : Supply) (P : Pairs p n) (f : Slot E → Input n)
    (inj : Function.Injective f) (a : z∈SAT.language) (b : v∈SAT.language)
    (S : Finset (Slot E)) (dir dir' : Bool) :
    Press.replay s P z f S dir=Press.replay s P v f S dir' := by
  unfold Press.replay
  rw [same_answers s P f a b,Press.observed s P z f S dir inj a,
      Press.observed s P v f S dir' inj b]

theorem same_four (s : Supply) (P : Pairs p n) (f : Slot E → Input n)
    (inj : Function.Injective f) (a : z∈SAT.language) (b : v∈SAT.language)
    (S : Finset (Slot E)) (dir dir' : Bool) {reader : PNP.Transfer.Reader}
    (control : IndexSAT.Handles reader) :
    Press.Shared.Four.replayAt s P z dir f S reader =
      Press.Shared.Four.replayAt s P v dir' f S reader := by
  rw [Press.Shared.Four.entire s P z dir f S control false,
    Press.Shared.Four.entire s P v dir' f S control false]
  exact same_run s P f inj a b S false false

/-- All prefix-preserving codes at the endpoint can use one and the
    same exact invoice, chosen before the new code is known. -/
theorem common_price (s : Supply) (P : Pairs p n) (f : Slot (3*u) → Input n)
    (inj : Function.Injective f) (pos : 0<u) (e : Corner ↪ Slot (3*u))
    (src : Press.SourceTest R) (valid : p∈Shore.dom) (reference : z∈SAT.language)
    (S : Finset (Slot (3*u))) (dir : Bool) :
    ∃ w : PNP.ArithmeticTransfer.Joint s u,
      w.run=Press.replay s P z f S dir ∧
      (∀ q, w.precise q ∧ w.charge q=q*2^(3*u) ∧
        w.first.price q=q*S.card ∧ w.second.price q=q*Sᶜ.card) ∧
      ∀ c : Bits, ¬Crossing.Full p c →
        Press.twist P (R (Complexity.pair p c)) f e ∧
        w.run=Press.replay s P (R (Complexity.pair p c)) f S dir := by
  obtain ⟨_,w,_,run,_,_,_,_,_,fees⟩ := Press.section_price s P z dir f S pos inj reference
  refine ⟨w,run,fun q => ?_,fun c bad => ?_⟩
  · obtain ⟨_,ok,first,second,total,_⟩ := fees q
    exact ⟨ok,total,first,second⟩
  have sat := (Press.source_iff src valid).mpr bad
  exact ⟨(Press.crossed_iff P _ f e inj).2.mpr sat,
    run.trans (same_run s P f inj reference sat S dir dir)⟩

theorem all_terminal (a : Trail.Final F H p (t+1) T) (s : Supply)
    (P : Pairs p n) (f : Slot (3*u) → Input n) (inj : Function.Injective f)
    (pos : 0<u) (e : Corner ↪ Slot (3*u)) (src : Press.SourceTest R)
    (valid : p∈Shore.dom) (reference : z∈SAT.language)
    (S : Finset (Slot (3*u))) (dir : Bool) :
    ∃ w : PNP.ArithmeticTransfer.Joint s u,
      w.run=Press.replay s P z f S dir ∧
      (∀ q, w.precise q ∧ w.charge q=q*2^(3*u) ∧
        w.first.price q=q*S.card ∧ w.second.price q=q*Sᶜ.card) ∧
      ∀ c, agrees p c (log F H p t).tests →
        ¬demand p c (failure F H p t) ∧
        Press.twist P (R (Complexity.pair p c)) f e ∧
        w.run=Press.replay s P (R (Complexity.pair p c)) f S dir := by
  obtain ⟨w,r,fee,all⟩ := common_price s P f inj pos e src valid reference S dir
  refine ⟨w,r,fee,fun c keep => ?_⟩
  have bad := (terminal a).2.2.1 c keep
  have mem := (a.rows t (Nat.lt_succ_self _)).2.1.1
  exact ⟨bad,all c (fun full => bad (full.2 _ (a.core.typed _ mem)))⟩

end
end FinalWeave.LastStep
#print axioms FinalWeave.LastStep.same_answers
#print axioms FinalWeave.LastStep.same_run
#print axioms FinalWeave.LastStep.same_four
#print axioms FinalWeave.LastStep.common_price
#print axioms FinalWeave.LastStep.all_terminal
