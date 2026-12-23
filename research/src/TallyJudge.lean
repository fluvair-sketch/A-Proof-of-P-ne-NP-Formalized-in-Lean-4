import TallyLoad

/-! The second ordinary machine really starts on a clean finite
binary input, including all trailing blank cells. No behavior
outside the intended input is taken for granted. -/
namespace KnotRoundTrip.Next.Tally
open Complexity
open scoped Classical
noncomputable section
variable {r k : ℕ} (P : TM r) (N : TM k) (A : BooleanOracle)

structure Leftovers (r : ℕ) where
  input : Tape
  work : Fin r → Tape
  buffer : Tape
  query : Tape

def clear (j : Leftovers r) : Leftovers r :=
  ⟨drive j.input,unused j.work,apply j.buffer burn,apply j.query burn⟩

def judging (x : Cfg k N.Q) (b : Leftovers r) : Location P N :=
  place (State.run x.state) b.input b.query ⟨b.work,b.buffer,x.input,x.work⟩ x.output

theorem judging_step {x y : Cfg k N.Q} (v : N.step x=some y)
    (p : x.input.StartInvariant) (z : Leftovers r) :
    y.input.StartInvariant ∧
    (machine P N).step A (judging P N x z)=some (judging P N y (clear z)) := by
  have s := TM.state_ne_qhalt_of_step v
  have h := N.δ_right_of_start x.state x.input.read (fun i => (x.work i).read) x.output.read
  rw [TM.step,ite_eq_right s] at v
  generalize e : N.δ x.state x.input.read (fun i => (x.work i).read) x.output.read=q at v h
  obtain ⟨m,a,b,i,w,d⟩ := q
  obtain ⟨inD,workD,outD⟩ := h
  cases v
  have W (j) : apply (x.work j) (a j,w j)=(x.work j).writeAndMove (a j).toΓ (w j) :=
    force (workD _)
  refine ⟨p.move _,?_⟩
  rw [judging,local_step P N A (by exact fun l => s (State.run.inj l)) rfl]
  simp only [cmd,lastCmd,reads,e,following,advance,judging,
    move p i inD,W,force (a:=b) outD,sendRight,clear,drive]
  rfl

theorem judging_run {x y : Cfg k N.Q} {m : ℕ} (v : N.reachesIn m x y)
    (p : x.input.StartInvariant) (h : N.halted y) (z : Leftovers r) :
    done P N A (judging P N x z) m (y.output.cells 1) := by
  induction v generalizing z with
  | zero => exact ⟨_,.zero,show State.run _=(State.run N.qhalt : Flag P N) from
      congrArg State.run h,rfl⟩
  | step mv _ ih =>
    obtain ⟨u,t⟩ := judging_step P N A mv p z
    exact backstep P N A t (ih u h _)

def exitState (s : Flag P N) (b : Leftovers r) (line : Tape) : Location P N :=
  place s b.input b.query ⟨b.work,b.buffer,line,fun _ => bank⟩ bank

theorem prepare (z : W) (b : Leftovers r) :
    (machine P N).step A (exitState P N .prepare b ((Tape.init (z.map Γ.ofBool)).move .right))=
      some (judging P N (N.initCfg z) (clear b)) := by
  let u := Tape.init (z.map Γ.ofBool)
  have h := (Tape.StartInvariant.init_ofBool z).move .right
  have m : apply (u.move .right) (preserve (u.move .right).read .left)=u := by
    rw [move h .left (fun t => (Tape.init_ofBool_move_right_read_ne_start z t).elim)];rfl
  rw [exitState,local_step P N A (by intro t;cases t) rfl]
  change some (following P N (beginLine N.qstart (u.move .right).read)
    b.input b.query ⟨b.work,b.buffer,u.move .right,fun _ => bank⟩ bank)=_
  simp only [following,beginLine,advance,m,blank_back,sendRight]
  rfl

end
end KnotRoundTrip.Next.Tally
