import OracleCursor

/-! Exact number of control steps after the preprocessor halts. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open Relative (W fast)
open scoped Classical
noncomputable section
variable {n : ℕ} (M : TM n) (A : BooleanOracle)

theorem scan {u : W} {q : Tape} (p : q.StartInvariant) (out : q.HasOutput u)
    (v : Rest n) (k : ℕ) (front : 1≤q.head) (size : q.head+k=u.length+1) :
    delivered M A (stage M .scan q bank v) (k+3) (A u) := by
  induction k generalizing q v with
  | zero =>
    have endPos : q.head=u.length+1 := size
    have blank : q.read=Γ.blank := by rw [Tape.read,endPos];exact out.2
    have step := later M A (s:=.scan) (t:=.ask) (d:=.stay) (by intro h;cases h) rfl p
      (o:=bank) (.inr rfl) (fun _ _ => by rw [instruction,forward,ite_eq_left blank]) v
    rw [ite_eq_right (p.read_ne_start front),Tape.move] at step
    refine precede M A step ?_
    have h := lookup M A q (spareNext v)
    rwa [query out endPos] at h
  | succ k ih =>
    have bound : q.head-1<u.length := by omega
    have letter := out.1 _ bound
    rw [Nat.sub_add_cancel front] at letter
    have active : q.read≠Γ.blank := by
      rw [Tape.read,letter]
      cases u[q.head-1] <;> decide
    have step := later M A (s:=.scan) (t:=.scan) (d:=.right) (by intro h;cases h) rfl p
      (o:=bank) (.inr rfl) (fun _ _ => by rw [instruction,forward,ite_eq_right active]) v
    rw [ite_eq_right (p.read_ne_start front)] at step
    have r : (q.move .right).HasOutput u :=
      (Tape.hasOutput_congr (Tape.move_cells q .right) u).mpr out
    rw [show k.succ+3=k+3+1 by omega]
    exact precede M A step (ih (p.move _) r _ (by simp [Tape.move]) (by simp [Tape.move];omega))

theorem backwards {u : W} {q o : Tape} (p : q.StartInvariant) (out : q.HasOutput u)
    (v : Rest n) (f : free o) {s : Phase M.Q} (stageOK : s=.wind ∨ s=.run M.qhalt) :
    delivered M A (stage M s q o v) (u.length+3+1+q.head) (A u) := by
  generalize h : q.head=k
  induction k generalizing q o s v with
  | _ =>
    have step := later M A (s:=s) (t:=if q.read=Γ.start then .scan else .wind) (d:=.left)
      (by rcases stageOK with rfl|rfl <;> intro e <;> cases e)
      (by rcases stageOK with rfl|rfl <;> rfl) p f
      (fun _ _ => by rcases stageOK with rfl|rfl <;> simp [instruction,rewind]) v
    first
    | (have e : q.read=Γ.start := by rw [Tape.read,h];exact p.1
       rw [ite_eq_left e,ite_eq_left e] at step
       have r := (Tape.hasOutput_congr (Tape.move_cells q .right) u).mpr out
       exact precede M A step (scan M A (p.move _) r _ u.length
         (by simp [Tape.move]) (by simp [Tape.move,h,add_comm])))
    | (rename_i k ih
       have e : q.read≠Γ.start := p.read_ne_start (by omega)
       rw [ite_eq_right e,ite_eq_right e] at step
       have r := (Tape.hasOutput_congr (Tape.move_cells q .left) u).mpr out
       rw [Nat.add_succ]
       exact precede M A step (ih (p.move _) r _ (.inr rfl) (.inl rfl)
         (by simp [Tape.move,h])))

theorem stopped {u : W} {x : Cfg n M.Q} {o : Tape}
    (p : x.output.StartInvariant) (out : x.output.HasOutput u) (f : free o) (j : M.halted x) :
    delivered M A (simulated M x o) (u.length+3+1+x.output.head) (A u) :=
  backwards M A p out (x.input,x.work) f (.inr (congrArg Phase.run j))

end
end KnotRoundTrip.Next.OracleControl
