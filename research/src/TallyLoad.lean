import TallyMachine

/-! Simulate the preprocessor tick for tick. The working space of
the second machine remains blank, parked on cell one after the
first transition. The input head and the arbitrary work tapes of
the first machine remain part of the configuration. -/
namespace KnotRoundTrip.Next.Tally
open Complexity
open scoped Classical
noncomputable section
variable {r k : ℕ} (P : TM r) (N : TM k) (A : BooleanOracle)

def loading (x : Cfg r P.Q) (o : Tape) : Location P N :=
  place (State.load x.state) x.input o ⟨x.work,x.output,o,fun _ => o⟩ o

theorem guarded (a : Γ) (d : Dir3) (p : a=Γ.start → d=Dir3.right) : safe a d=d := by
  unfold safe
  split
  · rename_i v;exact (p v).symm
  rfl

theorem loading_step {x y : Cfg r P.Q} {o : Tape} (v : P.step x=some y) (u : reserve o) :
    (machine P N).step A (loading P N x o)=some (loading P N y bank) := by
  have s := TM.state_ne_qhalt_of_step v
  have h := P.δ_right_of_start x.state x.input.read (fun i => (x.work i).read) x.output.read
  rw [TM.step,ite_eq_right s] at v
  generalize e : P.δ x.state x.input.read (fun i => (x.work i).read) x.output.read=z at v h
  obtain ⟨q,a,b,i,w,d⟩ := z
  obtain ⟨inD,workD,outD⟩ := h
  cases v
  have W (j) : apply (x.work j) (a j,w j)=(x.work j).writeAndMove (a j).toΓ (w j) :=
    force (workD _)
  rw [loading,local_step P N A (by intro t;cases t) rfl]
  simp only [cmd,ite_eq_right s,firstCmd,reads,e,following,advance,loading,
    guarded _ _ inD,W,force (a:=b) outD,parked u]

theorem loading_run {x y : Cfg r P.Q} {m : ℕ} (p : P.reachesIn m x y) {o : Tape} (v : reserve o) :
    ∃ b, reserve b ∧ (machine P N).reachesIn A m (loading P N x o) (loading P N y b) := by
  induction p generalizing o with
  | zero => exact ⟨_,v,.zero⟩
  | step h _ ih =>
    obtain ⟨b,q,t⟩ := ih (o:=bank) (.inr rfl)
    exact ⟨_,q,.step (loading_step P N A h v) t⟩

theorem append_run {x y : OracleCfg (count r k) (machine P N).Q} {m n : ℕ} {d : Γ}
    (p : (machine P N).reachesIn A m x y) (v : done P N A y n d) :
    done P N A x (n+m) d := by
  induction p with
  | zero => exact v
  | step r _ ih => exact backstep _ _ _ r (ih v)

def drive (i : Tape) := i.move .right
def unused {r} (w : Fin r → Tape) := fun j => apply (w j) burn
theorem sendRight (a : Γ) : safe a Dir3.right=Dir3.right := guarded a _ (fun _ => rfl)
theorem blank_back : apply bank back=Tape.init [] := by
  have f := move (Tape.StartInvariant.init_nil.move .right) .left (by intro e;contradiction)
  exact f

end
end KnotRoundTrip.Next.Tally
