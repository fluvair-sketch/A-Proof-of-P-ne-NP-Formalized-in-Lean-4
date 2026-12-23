import ThirdReader

/-! The stored bit is used with the second input bit, on an
actual transition that writes the correct output and halts. -/
namespace Elevator.Third.Reader
open Complexity
variable {p r : ℕ} (x : Bits)

def answer (x : Bits) (p r : ℕ) := !(data x p && data x r)

def endCfg (p r : ℕ) (x : Bits) : Cfg 0 (machine p r).Q where
  state := (machine p r).qhalt
  input := ⟨r+1,tape x⟩
  work := fun _ => Tape.init []
  output := (outTape r).writeAndMove (Γw.ofBool (answer x p r)) (writeDir (outTape r).read)

theorem last_step (lt : p<r) :
    (machine p r).step (cfg p r x r le_rfl)=some (endCfg p r x) := by
  rw [TM.step,ite_eq_right (show (cfg p r x r le_rfl).state ≠ (machine p r).qhalt by
    simp only [cfg,machine];intro h;cases h)]
  apply congrArg some
  refine Cfg.ext ?_ ?_ ?_ ?_
  · change advance p r (some (⟨r,Nat.lt_succ_self _⟩,kept p x r)) (tape x r)=none
    simp [advance]
  · rfl
  · exact funext fun a => Fin.elim0 a
  · change (outTape r).writeAndMove
      (emit r (some (⟨r,Nat.lt_succ_self _⟩,kept p x r)) (tape x r))
      (writeDir (outTape r).read) = _
    rw [emit,ite_eq_right (Nat.lt_irrefl _),kept,ite_eq_left lt]
    rfl

theorem result (lt : p<r) :
    (endCfg p r x).output.cells 1=Γ.ofBool (answer x p r) := by
  have a : 0<r := Nat.zero_lt_of_lt lt
  have g : (outTape r).head=1 := ite_eq_right (Nat.ne_of_gt a)
  rw [endCfg]
  change ((outTape r).writeAndMove _ _).cells 1=_
  rw [Tape.writeAndMove,Tape.move_cells,Tape.write,ite_eq_right (show (outTape r).head≠0 by rw [g];decide)]
  change Function.update _ _ _ 1=_
  rw [g,Function.update_self,Γw.ofBool_toΓ]

theorem finish (lt : p<r) :
    (machine p r).reachesIn (r+1) ((machine p r).initCfg x) (endCfg p r x) ∧
    (machine p r).halted (endCfg p r x) ∧
    (endCfg p r x).output.cells 1=Γ.ofBool (answer x p r) :=
  ⟨TM.reachesIn_snoc (trace x p le_rfl) (last_step x lt),rfl,result x lt⟩

theorem agrees (lt : p<r) : Verdict (machine p r) x (answer x p r) := by
  obtain ⟨path,h,o⟩ := finish x lt
  refine ⟨r+1,?_⟩
  rw [show run (machine p r) x (r+1) = endCfg p r x from sim _ path]
  exact ⟨h,o⟩

def task (p r : ℕ) : Language := {v | answer v p r=true}

theorem actual_time (lt : p<r) :
    (machine p r).DecidesInTime (task p r) (fun _ => r+1) := by
  intro v
  obtain ⟨path,endAt,res⟩ := finish v lt
  refine ⟨_,r+1,le_rfl,path,endAt,?_,?_⟩
  · intro yes
    rw [res,show answer v p r=true from yes];rfl
  · intro no
    rw [res,Bool.eq_false_iff.mpr (show ¬answer v p r=true from no)];rfl

end Elevator.Third.Reader
#print axioms Elevator.Third.Reader.finish
#print axioms Elevator.Third.Reader.actual_time
