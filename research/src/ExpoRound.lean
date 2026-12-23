import ExpoMachine

/-! Exact costs and tape values of the three sweeps in one doubling.
The input head remains parked throughout the three loops. -/
namespace KnotRoundTrip.Next.Expo
open Complexity
open Complexity.TM (regCells regTape regCells_one regCells_blank)
open Tally (Act safe apply preserve)
open scoped Classical
noncomputable section
variable (f : Frame) (i : Tape) (h : i.read≠Γ.start)
include h

theorem seek (m j : ℕ) (p : j≤m) :
    machine.reachesIn (j+1) (cfg f .seek i (tape 0 1) (tape m j))
      (cfg f .read i (regTape 0) (regTape m)) := by
  induction j with
  | zero =>
    have g := local_step f (by decide : Mode.seek≠Mode.done) i (tape 0 1) (tape m 0)
      (u:=⟨.read,.stay,blank .stay,blank .right⟩) (by simp [action,left])
    dsimp only at g
    rw [safe,ite_eq_right h,Tape.move,parked 0,start] at g
    exact .step g .zero
  | succ j ih =>
    have g := local_step f (by decide : Mode.seek≠Mode.done) i (tape 0 1) (tape m (j+1))
      (u:=⟨.seek,.stay,blank .stay,reverse⟩) (by simp [action,ink (show j<m from p)])
    dsimp only at g
    rw [safe,ite_eq_right h,Tape.move,parked 0,reverse,go p] at g
    exact .step g (ih (by omega))

theorem add_back (n m : ℕ) :
    machine.reachesIn (n+1) (cfg f .add i (tape n n) (tape m (m+1)))
      (cfg f .seek i (tape 0 1) (tape (m+n) (m+n))) := by
  induction n generalizing m with
  | zero =>
    have g := local_step f (by decide : Mode.add≠Mode.done) i (tape 0 0) (tape m (m+1))
      (u:=⟨.seek,.stay,blank .right,blank .left⟩) (by simp [action,left])
    dsimp only at g
    rw [safe,ite_eq_right h,Tape.move,start,backBlank] at g
    exact .step g .zero
  | succ n ih =>
    have g := local_step f (by decide : Mode.add≠Mode.done) i (tape (n+1) (n+1)) (tape m (m+1))
      (u:=⟨.add,.stay,erase,ones⟩) (by simp [action,ink (Nat.lt_succ_self n)])
    dsimp only at g
    rw [safe,ite_eq_right h,Tape.move,pop,push] at g
    rw [show m+n.succ=m+1+n by omega]
    exact .step g (ih (m+1))

theorem transfer (m j n : ℕ) (p : j+n=m) :
    machine.reachesIn (n+1) (cfg f .copy i (tape j (j+1)) (tape m (j+1)))
      (cfg f .add i (tape m m) (tape m (m+1))) := by
  induction n generalizing j with
  | zero =>
    have e : j=m := p
    subst j
    have g := local_step f (by decide : Mode.copy≠Mode.done) i (tape m (m+1)) (tape m (m+1))
      (u:=⟨.add,.stay,blank .left,blank .stay⟩) (by simp [action,endOf])
    dsimp only at g
    rw [safe,ite_eq_right h,Tape.move,backBlank,parked] at g
    exact .step g .zero
  | succ n ih =>
    have v : j<m := by omega
    have g := local_step f (by decide : Mode.copy≠Mode.done) i (tape j (j+1)) (tape m (j+1))
      (u:=⟨.copy,.stay,ones,forward⟩) (by simp [action,ink v])
    dsimp only at g
    rw [safe,ite_eq_right h,Tape.move,push,forward,go v] at g
    exact .step g (ih (j+1) (by omega))

theorem double (m : ℕ) :
    machine.reachesIn (4*m+3) (cfg f .copy i (regTape 0) (regTape m))
      (cfg f .read i (regTape 0) (regTape (2*m))) := by
  have c := transfer f i h m 0 m (zero_add _)
  have d := add_back f i h m m
  have e := seek f i h (m+m) (m+m) le_rfl
  rw [show 4*m+3=m+1+(m+1)+(m+m+1) by omega,show 2*m=m+m by omega]
  exact machine.reachesIn_trans (machine.reachesIn_trans c d) e

end
end KnotRoundTrip.Next.Expo
