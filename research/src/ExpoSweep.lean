import ExpoRound

/-! Exact exponential clock construction on the live work tapes.
No extra credit for a precomputed time bound. -/
namespace KnotRoundTrip.Next.Expo
open Complexity
open Complexity.TM (regCells regTape regCells_one regCells_blank)
open Tally (Act safe apply preserve)
open scoped Classical
noncomputable section
abbrev W := List Bool
def input (x : W) (i : ℕ) : Tape := ⟨i,(Tape.init (x.map Γ.ofBool)).cells⟩
def line (f : Frame) (x : W) (s : Mode) (i m : ℕ) :=
  cfg f s (input x i) (regTape 0) (regTape m)

theorem clean (x : W) (n) : (input x (n+1)).read≠Γ.start :=
  Tape.init_ofBool_cells_ne_start _ _ (Nat.succ_pos n)
theorem hold_reg (m) : apply (regTape m) (hold (regTape m).read)=regTape m :=
  unchanged _ (TM.regCells_ne_start (by decide : 1≤(1:ℕ)))

variable (f : Frame) (x : W)
theorem initial :
    machine.step (line f x .seed 1 0)=some (line f x .read 1 1) := by
  have v := local_step f (by decide : Mode.seed≠Mode.done) (input x 1) (regTape 0) (regTape 0)
    (u:=⟨.read,.stay,hold (regTape 0).read,(.one,.stay)⟩) rfl
  have h : apply (regTape 0) (.one,.stay)=regTape 1 := by
    have e := congrArg Tape.cells (push 0)
    apply Tape.ext
    · rfl
    exact e
  dsimp only at v
  rw [safe,ite_eq_right (clean x 0),Tape.move,hold_reg,h] at v
  exact v

theorem start_round (m n : ℕ) (u : n < x.length) :
    machine.step (line f x .read (n+1) m)=some (line f x .copy (n+2) m) := by
  have h : (input x (n+1)).read≠Γ.blank := by
    have a : (input x (n+1)).read=Γ.ofBool x[n] := Tape.init_ofBool_cells_lt x n u
    rw [a];cases x[n] <;> decide
  have v := local_step f (by decide : Mode.read≠Mode.done) (input x (n+1)) (regTape 0) (regTape m)
    (u:=⟨.copy,.right,hold (regTape 0).read,hold (regTape m).read⟩)
    (by rw [action,ite_eq_right h])
  dsimp only at v
  rw [safe,ite_eq_right (clean x n),hold_reg,hold_reg] at v
  exact v

def rounds (n : ℕ) := 4*(2^n-1)+4*n
theorem stages (n : ℕ) (h : n≤x.length) :
    machine.reachesIn (rounds n) (line f x .read 1 1) (line f x .read (n+1) (2^n)) := by
  induction n with
  | zero => exact .zero
  | succ n ih =>
    have v := double f (input x (n+2)) (clean x (n+1)) (2^n)
    have e : 1≤(2:ℕ)^n := Nat.one_le_pow _ _ (by decide)
    have t : rounds (n+1)=rounds n+(4*2^n+3+1) := by
      rw [rounds,rounds,Nat.pow_succ];omega
    rw [t,Nat.pow_succ,Nat.mul_comm (2^n) 2]
    exact machine.reachesIn_trans (ih (by omega)) (.step (start_round f x _ _ h) v)

theorem input_back (m j : ℕ) :
    machine.reachesIn (j+1) (line f x .exit j m) (line f x .done 1 m) := by
  induction j with
  | zero =>
    have e : (input x 0).read=Γ.start := rfl
    have v := local_step f (by decide : Mode.exit≠Mode.done) (input x 0) (regTape 0) (regTape m)
      (u:=⟨.done,.right,hold (regTape 0).read,hold (regTape m).read⟩)
      (by rw [action,ite_eq_left e])
    dsimp only at v
    rw [safe,ite_eq_left e,hold_reg,hold_reg] at v
    exact .step v .zero
  | succ j ih =>
    have v := local_step f (by decide : Mode.exit≠Mode.done) (input x (j+1)) (regTape 0) (regTape m)
      (u:=⟨.exit,.left,hold (regTape 0).read,hold (regTape m).read⟩)
      (by rw [action,ite_eq_right (clean x j)])
    dsimp only at v
    rw [safe,ite_eq_right (clean x j),hold_reg,hold_reg] at v
    exact .step v ih

theorem end_input (m : ℕ) :
    machine.reachesIn (x.length+2) (line f x .read (x.length+1) m) (line f x .done 1 m) := by
  have h : (input x (x.length+1)).read=Γ.blank := Tape.init_ofBool_cells_ge _ _ le_rfl
  have v := local_step f (by decide : Mode.read≠Mode.done) (input x (x.length+1)) (regTape 0) (regTape m)
    (u:=⟨.exit,.left,hold (regTape 0).read,hold (regTape m).read⟩)
    (by rw [action,ite_eq_left h])
  dsimp only at v
  rw [safe,ite_eq_right (clean x x.length),hold_reg,hold_reg] at v
  exact .step v (input_back _ _ _ _)

def elapsed (n : ℕ) := rounds n+(n+2)+1
theorem count :
    machine.reachesIn (elapsed x.length) (line f x .seed 1 0)
      (line f x .done 1 (2^x.length)) :=
  .step (initial _ _) (machine.reachesIn_trans (stages _ _ _ le_rfl) (end_input _ _ _))

theorem bound (n) : elapsed n≤5*(2^n+n+1) := by
  have positive : 1≤(2:ℕ)^n := Nat.one_le_pow _ _ (by decide)
  unfold elapsed rounds;omega

end
end KnotRoundTrip.Next.Expo
