import OwnNative

/-! A harmless normalization of the selected short decider. Its
only live edges to halt read the input marker. Output cells, number
of work tapes, language, and polynomial time are all preserved. -/
namespace CoastlineQ.Own.Reset
open Complexity Complexity.TM
open KnotRoundTrip.Next
open scoped Classical
noncomputable section
variable {j : ℕ}

def rewind (j : ℕ) : TM j where
  Q := Bool
  qstart := false
  qhalt := true
  δ := fun _ i w o => (decide (i=Γ.start),fun a => readBackWrite (w a),
    readBackWrite o,moveLeftDir i,fun a => idleDir (w a),idleDir o)
  δ_right_of_start := fun _ _ _ _ =>
    ⟨moveLeftDir_right_of_start,fun _ => idleDir_right_of_start,idleDir_right_of_start⟩

def cfg (q : Bool) (i : Tape) (w : Fin j → Tape) (o : Tape) : Cfg j (rewind j).Q :=
  ⟨q,i,w,o⟩

theorem step (i : Tape) (w : Fin j → Tape) (o : Tape) :
    (rewind j).step (cfg false i w o) =
      some (cfg (decide (i.read=Γ.start)) (i.move (moveLeftDir i.read))
        (fun a => transitionTape (w a)) (transitionTape o)) := rfl

theorem travel (n : ℕ) (i : Tape) (w : Fin j → Tape) (o : Tape)
    (hi : i.StartInvariant) (ho : o.StartInvariant) (atI : i.head=n) :
    ∃ f, (rewind j).reachesIn (n+1) (cfg false i w o) f ∧ (rewind j).halted f ∧
      f.output.cells = o.cells := by
  induction n generalizing i w o with
  | zero =>
    have read : i.read=Γ.start := by rw [Tape.read,atI];exact hi.1
    have s := step i w o
    rw [decide_eq_true read] at s
    exact ⟨_,.step s .zero,rfl,transitionTape_cells _ ho.2⟩
  | succ n ih =>
    have read : i.read≠Γ.start := hi.2 _ (by omega)
    have s := step i w o
    rw [decide_eq_false read] at s
    have down : (i.move (moveLeftDir i.read)).head=n := by
      simp [moveLeftDir,read,Tape.move,atI]
    obtain ⟨f,u,h,e⟩ := ih _ (fun a => transitionTape (w a)) (transitionTape o)
      (hi.move _) (ho.writeAndMove _ _) down
    exact ⟨f,.step s u,h,e.trans (transitionTape_cells _ ho.2)⟩

def normalize (A : TM j) := seqTM A (rewind j)

def marked (A : TM j) := A.qstart≠A.qhalt ∧
  ∀ q i w o, q≠A.qhalt → (A.δ q i w o).1=A.qhalt → i=Γ.start

theorem clean (A : TM j) : marked (normalize A) := by
  refine ⟨Sum.inl_ne_inr,?_⟩
  intro q i w o live h
  cases q with
  | inl q =>
    simp only [normalize,seqTM] at h
    split at h
    · exact (Bool.false_ne_true (Sum.inr.inj h)).elim
    exact (Sum.inl_ne_inr h).elim
  | inr q =>
    have l : q≠(rewind j).qhalt := fun e => live (congrArg Sum.inr e)
    simp only [normalize,seqTM,ite_eq_right l] at h
    exact of_decide_eq_true (Sum.inr.inj h)

theorem decision (A : TM j) {L : Language} {U : ℕ → ℕ} (d : A.DecidesInTime L U) :
    (normalize A).DecidesInTime L (fun n => 2*U n+3) := by
  intro x
  obtain ⟨c,t,b,u,h,yes,no⟩ := d x
  obtain ⟨hi,_,ho⟩ := reachesIn_startInvariant u (Tape.StartInvariant.init_ofBool x)
    (fun _ => Tape.StartInvariant.init_nil) Tape.StartInvariant.init_nil
  obtain ⟨f,v,z,eq⟩ := travel (transitionInput c.input).head (transitionInput c.input)
    (fun a => transitionTape (c.work a)) (transitionTape c.output) (hi.move _)
    (ho.writeAndMove _ _) rfl
  have run := seqTM_reachesIn_of_reachesIn A (rewind j) u h v
  have first : c.input.head≤0+t := A.input_head_reachesIn_bound u
  have last : (transitionInput c.input).head≤c.input.head+1 := Tape.head_move_le _ _
  have out : f.output.cells 1=c.output.cells 1 := by rw [eq,transitionTape_cells _ ho.2]
  refine ⟨phase2Wrap _ _ f,t+1+((transitionInput c.input).head+1),by dsimp only;omega,run,?_,
    fun g => out.trans (yes g),fun g => out.trans (no g)⟩
  exact congrArg Sum.inr (show f.state=(rewind j).qhalt from z)

theorem speed (A : TM j) (u : fast A) : fast (normalize A) := by
  obtain ⟨a,U,d,t⟩ := u
  exact ⟨a,_,decision A d,(BigO.const_mul_left 2 t).add (BigO.const_le_pow 3 a)⟩

theorem choose (h : Complexity.P=Complexity.NP) :
    ∃ (j : ℕ) (A : TM j), fast A ∧ marked A := by
  obtain ⟨j,A,g⟩ := selected h
  exact ⟨j,normalize A,speed A g,clean A⟩

end
end CoastlineQ.Own.Reset
#print axioms CoastlineQ.Own.Reset.clean
#print axioms CoastlineQ.Own.Reset.decision
#print axioms CoastlineQ.Own.Reset.choose
