import TallyJudge
import TallyTape

/-! Before the final decision, move the new input head back onto
the start marker. The last ordinary machine starts with a fresh
output and all its own work heads at zero. -/
namespace KnotRoundTrip.Next.Tally
open Complexity
open scoped Classical
noncomputable section
variable {r k : ℕ} (P : TM r) (N : TM k) (A : BooleanOracle)
theorem turn_around (z : W) (b : Leftovers r) :
    (machine P N).step A (exitState P N .retreat b (pos z 0))=
      some (exitState P N .prepare (clear b) (pos z 1)) := by
  have h : (pos z 0).read=Γ.start := (raw z 0).1
  have f : apply (pos z 0) (preserve Γ.start .left)=pos z 1 := by
    rw [apply,safe,ite_eq_left h,Tape.writeAndMove,Tape.write,ite_eq_left (show (pos z 0).head=0 from rfl)]
    rfl
  rw [exitState,local_step P N A (by intro e;cases e) rfl]
  simp only [cmd,reads,reverseLine,h,ite_true,mid,following,advance,f,sendRight,
    parked (show reserve bank from .inr rfl)]
  rfl

theorem shift_back (z : W) (b : Leftovers r) (i : ℕ) :
    (machine P N).step A (exitState P N .retreat b (pos z (i+1)))=
      some (exitState P N .retreat (clear b) (pos z i)) := by
  have h := ne_start z i
  have f : apply (pos z (i+1)) (preserve (pos z (i+1)).read .left)=pos z i :=
    move (raw z _) _ (fun p => (h p).elim)
  rw [exitState,local_step P N A (by intro e;cases e) rfl]
  simp only [cmd,reads,reverseLine,h,ite_false,mid,following,advance,f,sendRight,
    parked (show reserve bank from .inr rfl)]
  rfl

theorem before_judge {z : W} {y : Cfg k N.Q} {m : ℕ} (v : N.reachesIn m (N.initCfg z) y)
    (h : N.halted y) (i : ℕ) (b : Leftovers r) :
    done P N A (exitState P N .retreat b (pos z i)) (m+2+i) (y.output.cells 1) := by
  induction i generalizing b with
  | zero =>
    have j := judging_run P N A v (Tape.StartInvariant.init_ofBool z) h (clear (clear b))
    exact backstep P N A (turn_around _ _ _ _ _) (backstep P N A (prepare _ _ _ _ _) j)
  | succ i ih => exact backstep P N A (shift_back _ _ _ _ _ _) (ih _)

abbrev Other (r : ℕ) := Tape × (Fin r → Tape)
def nextJ (s : Other r) : Other r := (drive s.1,unused s.2)
def copyAt (s : Flag P N) (b : Other r) (u : Tape) (n : ℕ) (v : W) : Location P N :=
  place s b.1 (tip (ones n)) ⟨b.2,u,tip v,fun _ => bank⟩ bank

theorem last_copy {z : W} {y : Cfg k N.Q} {m : ℕ} (v : N.reachesIn m (N.initCfg z) y)
    (h : N.halted y) (n : ℕ) (b : Other r) (u : Tape) (endOfWord : u.read=Γ.blank) :
    done P N A (copyAt P N .copy b u n z) (m+2+z.length+1) (y.output.cells 1) := by
  let leftovers : Leftovers r := ⟨drive b.1,unused b.2,apply u burn,apply (tip (ones n)) burn⟩
  refine backstep P N A ?_ (before_judge P N A v h z.length leftovers)
  rw [copyAt,local_step P N A (by intro e;cases e) rfl]
  simp only [cmd,reads,copying,endOfWord,ite_true,mid,following,advance,retreat_tip,sendRight,
    parked (show reserve bank from .inr rfl)]
  rfl

end
end KnotRoundTrip.Next.Tally
