import CacheMachine

/-! Exact cells, including the vacant suffix and the physical
sentinel at zero. The intermediate copy is the entire scanned
prefix, not a statistical fit to it. -/
namespace KnotRoundTrip.Next.Cache
open Complexity
open scoped Classical
noncomputable section
variable {k : ℕ} (M : TM k)

open TM (idleDir readBackWrite moveLeftDir)
def atHead (x : W) (j : ℕ) : Tape := ⟨j,(Tape.init (x.map Γ.ofBool)).cells⟩
def blank := atHead [] 1
def line (k : ℕ) (u : Tape) (j : Fin (k+1)) := if j.val<k then blank else u

theorem read_zero (x : W) : (atHead x 0).read=Γ.start := rfl
theorem read_here (x : W) {i : ℕ} (l : i<x.length) :
    (atHead x (i+1)).read=Γ.ofBool x[i] := Tape.init_ofBool_cells_lt _ _ _
theorem read_end (x : W) : (atHead x (x.length+1)).read=Γ.blank :=
  Tape.init_ofBool_cells_ge _ _ le_rfl
theorem off (x : W) (i : ℕ) : (atHead x (i+1)).read≠Γ.start :=
  Tape.init_ofBool_cells_ne_start _ _ (Nat.succ_pos _)
theorem parked (x : W) :
    (atHead x (x.length+1)).move (idleDir (atHead x (x.length+1)).read)=atHead x (x.length+1) := by
  rw [read_end];rfl

theorem same (x : W) (i : ℕ) (d : Dir3) :
    (atHead x i).writeAndMove (readBackWrite (atHead x i).read).toΓ d=(atHead x i).move d := by
  cases i with
  | zero => rfl
  | succ i =>
    rw [TM.toΓ_readBackWrite_of_ne_start (off _ _)]
    simp [Tape.writeAndMove,Tape.write,Tape.read,atHead]
theorem wait : blank.writeAndMove Γ.blank (idleDir blank.read)=blank :=
  same [] 1 _
theorem retreat (x : W) (i : ℕ) :
    let v := atHead x (i+1)
    v.writeAndMove (readBackWrite v.read).toΓ (moveLeftDir v.read)=atHead x i := by
  dsimp only
  rw [same,moveLeftDir,ite_eq_right (off _ _)];rfl
theorem append (w : W) (b : Bool) :
    (atHead w (w.length+1)).writeAndMove (readBackWrite (Γ.ofBool b)).toΓ .right=
      atHead (w++[b]) (w.length+2) := by
  have t := Tape.init_move_right_hasBinaryString w
  have p : (atHead w (w.length+1)).HasBinaryPrefix w := ⟨rfl,t.2⟩
  have h := Tape.hasBinaryPrefix_write_bit b p
  have e : (readBackWrite (Γ.ofBool b)).toΓ=Γ.ofBool b := by cases b <;> rfl
  rw [e]
  apply Tape.ext
  · rfl
  apply h.cells_eq_init
  simp [atHead,Tape.writeAndMove,Tape.move,Tape.write]
theorem copy (x : W) {i : ℕ} (t : i<x.length) :
    (atHead (x.take i) (i+1)).writeAndMove (readBackWrite (Γ.ofBool x[i])).toΓ .right=
      atHead (x.take (i+1)) (i+2) := by
  have e := append (x.take i) x[i]
  rw [List.take_concat_get' x i t,List.length_take,Nat.min_eq_left t.le] at e
  exact e

theorem last (k : ℕ) (u : Tape) : line k u (Fin.last k)=u := ite_eq_right (lt_irrefl _)
end
end KnotRoundTrip.Next.Cache
