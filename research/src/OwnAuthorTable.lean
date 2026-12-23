import OwnAuthorTableSweep

/-! An origin constraint for a newly written high verdict bit.
The proof is pointwise on the original compiled transition table.
It needs only the finite control predicate and the true cell-zero
marker law. No reachability is assumed for an individual lookup. -/
namespace CoastlineQ.Own.Author
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast.Native (moveIndex exactLocalStep)
noncomputable section

variable {j : ℕ}

def Event (N : NTM (j+1)) (q : SimQ (j+1) N.Q) (p : ℕ) (i w o : Γ) :=
  let e := simDelta N false q i (fun _ => w) o
  stage N (moveIndex p (e.2.2.2.2.1 0)%block j) e.1 ∧
    (p=verdictAddr j → w≠Γ.one → (e.2.1 0).toΓ=Γ.one → source N q)

theorem physical (N : NTM (j+1)) (clean : records N)
    (q : SimQ (j+1) N.Q) (p : ℕ) (i w o : Γ) (here : stage N (p%block j) q)
    (mark : w=Γ.start ↔ p=0) : Event N q p i w o := by
  rcases q with q|⟨q,u,a,b,s,flag,z⟩|⟨q,f,g,d,a,b,l⟩|
    ⟨q,f,g,d,a,b,s,rc,lm,flag,mat⟩|⟨q,g,d,a,b,s,lm,lc⟩|⟨q,z,r,d,a,b⟩|⟨⟩
  · change Event N (SimQ.run q) p i w o
    simp only [Event,simDelta,runStep]
    split
    · exact ⟨trivial,fun _ old hit => (back old hit).elim⟩
    · rename_i live
      exact ⟨live,fun _ old hit => (back old hit).elim⟩
  · change Event N (SimQ.gather (q,u,a,b,s,flag,z)) p i w o
    change q≠N.qhalt at here
    simp only [Event,simDelta,gatherStep]
    split
    · exact ⟨clean q a u b here,fun _ _ hit => (by decide : Γ.blank≠Γ.one) hit |>.elim⟩
    split
    · exact ⟨here,fun _ old hit => (back old hit).elim⟩
    split <;> exact ⟨here,fun _ old hit => (back old hit).elim⟩
  · change Event N (SimQ.rewind (q,f,g,d,a,b,l)) p i w o
    change recorded N q f at here
    simp only [Event,simDelta,NTM.SingleTape.rewindStep]
    split
    · rename_i zero
      have reset : aligned j (0,0) (moveIndex p .right%block j) := by
        rw [mark.mp zero]
        exact ⟨Nat.succ_pos _,rfl⟩
      exact ⟨⟨here,reset⟩,fun _ _ hit => (by decide : Γ.blank≠Γ.one) hit |>.elim⟩
    · exact ⟨here,fun _ old hit => (back old hit).elim⟩
  · change recorded N q f ∧ aligned j s (p%block j) at here
    exact forward N q g d a b s lm rc f flag mat p i w o here.1 here.2 mark
  · exact backward N q g d a b s lm lc p i w o here mark
  · change Event N (SimQ.commit (q,z,r,d,a,b)) p i w o
    exact ⟨trivial,fun _ old hit => (back old hit).elim⟩
  · change Event N SimQ.halt p i w o
    exact ⟨trivial,fun _ _ hit => (by decide : Γ.blank≠Γ.one) hit |>.elim⟩

private theorem writer (q : (writePackedVerdictTM j).Q) (i w o : Γ) :
    ((writePackedVerdictTM j).δ q i (fun _ => w) o).2.1 0 = readBackWrite w := by
  obtain ⟨a,b,c,d⟩ := q
  simp only [writePackedVerdictTM]
  (repeat' split) <;> rfl

variable (A : TM j)

theorem law (clean : Author.clean A) (q : (machine A).toTM.Q) (p : ℕ) (i w o : Γ)
    (live : q≠(machine A).toTM.qhalt) (here : ok A q (p%block j)) (mark : w=Γ.start ↔ p=0) :
    let e := (machine A).toTM.δ q i (fun _ => w) o
    ok A e.1 (moveIndex p (e.2.2.2.2.1 0)%block j) ∧
      (p=verdictAddr j → w≠Γ.one → (e.2.1 0).toΓ=Γ.one → emits A q) := by
  obtain ⟨s,rfl,check⟩ := here
  have active : s ≠ (packetDecisionTM A).qhalt := by
    intro e
    exact live ((congrArg (tail A).f e).trans (tail_halt A))
  dsimp only
  rw [(tail A).row s i w o active]
  cases s with
  | inl s =>
    by_cases halt : s=(packedPacketReplayTM A).qhalt
    · simp only [packetDecisionTM,seqTM,ite_eq_left halt]
      exact ⟨⟨Sum.inr (writePackedVerdictTM j).qstart,rfl,trivial⟩,
        fun _ old hit => (back old hit).elim⟩
    let e := (packedPacketReplayTM A).δ s i (fun _ => w) o
    have action : (packetDecisionTM A).δ (Sum.inl s) i (fun _ => w) o =
        (Sum.inl e.1,e.2) := by
      simp only [packetDecisionTM,seqTM,ite_eq_right halt,e]
    rw [action]
    obtain ⟨next,author⟩ := physical _ (record_clean A clean) s p i w o check mark
    refine ⟨⟨Sum.inl e.1,rfl,next⟩,?_⟩
    intro atHigh old hit
    obtain ⟨f,g,d,a,b,rc,lm,mat,eq,one⟩ := author atHigh old hit
    refine ⟨f,g,d,a,b,rc,lm,mat,?_,one⟩
    exact congrArg (MotionLift.replay A).f eq
  | inr s =>
    have go : s ≠ (writePackedVerdictTM j).qhalt := fun h => active (congrArg Sum.inr h)
    let e := (writePackedVerdictTM j).δ s i (fun _ => w) o
    have action : (packetDecisionTM A).δ (Sum.inr s) i (fun _ => w) o =
        (Sum.inr e.1,e.2) := by
      simp only [packetDecisionTM,seqTM,ite_eq_right go,e]
    rw [action]
    refine ⟨⟨Sum.inr e.1,rfl,trivial⟩,?_⟩
    intro _ old hit
    have same : e.2.1 0=readBackWrite w := writer s i w o
    change (e.2.1 0).toΓ=Γ.one at hit
    rw [same] at hit
    exact (back old hit).elim

theorem begin_ok (x : Qualified A) (act : A.qstart≠A.qhalt) :
    ∃ z, (machine A).toTM.reachesIn (Enter.delay A x) (packet A x).cfg z ∧
      ok A z.state ((z.work 0).head%block j) ∧ (z.work 0).cells (verdictAddr j)≠Γ.one := by
  obtain ⟨y,step,path⟩ := Enter.first A x
  refine ⟨_,path,?_,?_⟩
  · apply replay_ok
    let N := (packetReplayTM A).toNTM
    have live := (packedPacketReplayTM A).state_ne_qhalt_of_step step
    rw [TM.step,ite_eq_right live] at step
    rw [←Option.some.inj step]
    have go : N.qstart≠N.qhalt := act
    change stage N _ (simDelta N false (SimQ.run N.qstart) _ _ _).1
    simp only [simDelta,ite_eq_right go]
    exact act
  · change (y.work 0).cells (verdictAddr j)≠Γ.one
    have e := (exactLocalStep step rfl).2.2 (.work (verdictAddr j))
    rw [show (y.work 0).cells (verdictAddr j)=_ from e]
    change (if (0:ℕ)≠0 ∧ verdictAddr j=0 then _ else (Tape.init []).cells (verdictAddr j))≠Γ.one
    rw [ite_eq_right (fun h => h.1 rfl),verdictAddr,Tape.init_nil_cells_succ]
    decide

end
end CoastlineQ.Own.Author
#print axioms CoastlineQ.Own.Author.physical
#print axioms CoastlineQ.Own.Author.law
#print axioms CoastlineQ.Own.Author.begin_ok
