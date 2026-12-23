import ListMachine

/-! The preprocessing and postprocessing portions are exactly the
previously checked tally machine transitions, in the larger control. -/
namespace KnotRoundTrip.Next.BatchRead
open Complexity Tally
open scoped Classical
noncomputable section
variable {r k : ℕ} (P : TM r) (N : TM k) (A : BooleanOracle)

theorem before {x y : Cfg r P.Q} {m : ℕ} (p : P.reachesIn m x y) {o : Tape} (v : reserve o) :
    ∃ b, reserve b ∧ (reader P N).reachesIn A m
      (lifted P N (loading P N x o)) (lifted P N (loading P N y b)) := by
  induction p generalizing o with
  | zero => exact ⟨_,v,.zero⟩
  | step h _ ih =>
    obtain ⟨b,q,t⟩ := ih (o:=bank) (.inr rfl)
    have g := loading_step P N A h v
    rw [loading] at g
    exact ⟨_,q,.step (ordinary P N A g (by intro e;cases e) rfl rfl rfl) t⟩

theorem back_one {s : Flag P N} (w : winding P N s) (b : Other r) (t o : Tape)
    (u : reserve o) (h : t.StartInvariant) :
    (reader P N).step A (lifted P N (loader P N s b t o))=
      some (lifted P N (loader P N (if t.read=Γ.start then .copy else .rewind)
        (nextJ b) (t.move (safe t.read .left)) bank)) := by
  have g := wind_step P N A w b t o u h
  rw [loader] at g
  rcases w with rfl|rfl <;> exact ordinary P N A g (by intro e;cases e) rfl rfl rfl

theorem after {x y : Cfg k N.Q} {m : ℕ} (v : N.reachesIn m x y)
    (p : x.input.StartInvariant) (h : N.halted y) (z : Leftovers r) :
    complete P N A (lifted P N (judging P N x z)) m (y.output.cells 1) := by
  induction v generalizing z with
  | zero => exact ⟨_,.zero,show Phase.old (State.run _)=
      (Phase.old (.run N.qhalt) : Ctrl P N) from congrArg (fun s => Phase.old (.run s)) h,rfl⟩
  | step mv _ ih =>
    obtain ⟨u,t⟩ := judging_step P N A mv p z
    have ne := TM.state_ne_qhalt_of_step mv
    rw [judging] at t
    exact previous P N A (ordinary P N A t (fun e => ne (State.run.inj e)) rfl rfl rfl) (ih u h _)

theorem returnToStart {z : W} {y : Cfg k N.Q} {m : ℕ} (v : N.reachesIn m (N.initCfg z) y)
    (h : N.halted y) (i : ℕ) (b : Leftovers r) :
    complete P N A (lifted P N (exitState P N .retreat b (pos z i))) (m+2+i)
      (y.output.cells 1) := by
  induction i generalizing b with
  | zero =>
    have j := after P N A v (Tape.StartInvariant.init_ofBool z) h (clear (clear b))
    have l := turn_around P N A z b
    have g := prepare P N A z (clear b)
    rw [exitState] at l g
    refine previous P N A (ordinary P N A l (by intro e;cases e) rfl rfl rfl) ?_
    exact previous P N A (ordinary P N A g (by intro e;cases e) rfl rfl rfl) j
  | succ i ih =>
    have m := shift_back P N A z b i
    rw [exitState] at m
    exact previous P N A (ordinary P N A m (by intro e;cases e) rfl rfl rfl) (ih _)

def reading (s : Ctrl P N) (b : Other r) (t q : Tape) (v : W) : Loc P N :=
  place s b.1 q ⟨b.2,t,tip v,fun _ => bank⟩ bank

theorem completed {z : W} {y : Cfg k N.Q} {m : ℕ} (v : N.reachesIn m (N.initCfg z) y)
    (h : N.halted y) (b : Other r) (u : Tape) (endOfWord : u.read=Γ.blank) :
    complete P N A (reading P N (.old .copy) b u bank z) (m+2+z.length+1) (y.output.cells 1) := by
  let leftovers : Leftovers r := ⟨drive b.1,unused b.2,apply u burn,apply bank burn⟩
  refine previous P N A ?_ (returnToStart P N A v h z.length leftovers)
  rw [reading,localStep P N A (by intro e;cases e) rfl]
  simp only [command,cmd,reads,copying,endOfWord,ite_true,mid,act,embed,advance,retreat_tip,sendRight,
    parked (show reserve bank from .inr rfl)]
  rfl

end
end KnotRoundTrip.Next.BatchRead
