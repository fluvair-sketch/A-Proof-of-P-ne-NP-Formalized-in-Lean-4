import TallyCopy
import Complexitylib.Models.TuringMachine.Internal
import Complexitylib.Models.TuringMachine.OutputBounds

/-! End-to-end timed implementation of an input-dependent tally
table. Neither a preloaded list of answers nor a second input tape
is present in the initial configuration. -/
namespace KnotRoundTrip.Next.Tally
open Complexity
open scoped Classical
noncomputable section
variable {r k : ℕ} (P : TM r) (N : TM k) (A : BooleanOracle)

def loader (s : Flag P N) (b : Other r) (t o : Tape) : Location P N :=
  place s b.1 o ⟨b.2,t,o,fun _ => o⟩ o

def winding (P : TM r) (N : TM k) (s : Flag P N) :=
  s=State.rewind ∨ s=State.load P.qhalt

theorem wind_step {s : Flag P N} (w : winding P N s) (b : Other r) (t o : Tape)
    (u : reserve o) (h : t.StartInvariant) :
    (machine P N).step A (loader P N s b t o)=
      some (loader P N (if t.read=Γ.start then .copy else .rewind)
        (nextJ b) (t.move (safe t.read .left)) bank) := by
  have z : apply t (preserve t.read .left)=t.move (safe t.read .left) := by
    rw [apply,preserve,Tape.writeAndMove];exact congrArg (fun a : Tape => a.move (safe t.read .left)) (kept h)
  have ne : s≠State.run N.qhalt := by rcases w with rfl|rfl <;> intro e <;> cases e
  have step := local_step P N A (i:=b.1) (q:=o)
    (w:=⟨b.2,t,o,fun _ => o⟩) (o:=o) ne (by rcases w with rfl|rfl <;> rfl)
  have act (x v) : cmd P N s x (reads ⟨b.2,t,o,fun _ => o⟩) v=wind t.read := by
    rcases w with rfl|rfl <;> simp [cmd,reads]
  rw [loader,step,act]
  simp only [wind,mid,following,advance,parked u,z,sendRight]
  rfl

theorem at_marker {v : W} {t : Tape} (p : t.StartInvariant) (q : t.HasOutput v) (h : t.head=0) :
    Spells (t.move .right) v := by
  refine ⟨p.move _,Nat.succ_pos _,fun i e => ?_,?_⟩
  · change t.cells (t.head+1+i)=_
    rw [h,show (0:ℕ)+1+i=i+1 by omega];exact q.1 _ e
  change t.cells (t.head+1+v.length)=_
  rw [h,show (0:ℕ)+1+v.length=v.length+1 by omega];exact q.2

theorem rewind_run {v : W} {m : ℕ} {y : Cfg k N.Q}
    (l : N.reachesIn m (N.initCfg (alternate A 0 v)) y) (a : N.halted y)
    {s : Flag P N} (w : winding P N s) (b : Other r) {t o : Tape}
    (u : reserve o) (p : t.StartInvariant) (q : t.HasOutput v) :
    done P N A (loader P N s b t o) (m+5*v.length+4+t.head) (y.output.cells 1) := by
  generalize k0 : t.head=j
  induction j generalizing t o s b with
  | zero =>
    have h : t.read=Γ.start := by rw [Tape.read,k0];exact p.1
    have step := wind_step P N A w b t o u p
    rw [ite_eq_left h,safe,ite_eq_left h] at step
    have f := copy_run P N A (v:=[]) (n:=0) (at_marker p q k0) (nextJ b) l a
    exact backstep P N A step f
  | succ j ih =>
    have h := p.read_ne_start (by omega : 1≤t.head)
    have step := wind_step P N A w b t o u p
    rw [ite_eq_right h,safe,ite_eq_right h] at step
    have r := (Tape.hasOutput_congr (Tape.move_cells t .left) v).mpr q
    exact backstep P N A step (ih (.inl rfl) _ (.inr rfl) (p.move _) r
      (by simp [Tape.move,k0]))

theorem total {x v : W} {m n : ℕ} {y : Cfg k N.Q} {c : Cfg r P.Q}
    (p : P.reachesIn n (P.initCfg x) c) (stop : P.halted c) (out : c.output.HasOutput v)
    (l : N.reachesIn m (N.initCfg (alternate A 0 v)) y) (a : N.halted y) :
    ∃ t, t≤m+7*n+4 ∧ done P N A ((machine P N).initCfg x) t (y.output.cells 1) := by
  have s : c.output.StartInvariant := ⟨TM.output_cells_zero_eq_start_of_reachesIn p rfl,
    TM.output_cells_ne_start_of_reachesIn p Tape.StartInvariant.init_nil.2⟩
  have moving : c.output.head≤0+n := P.output_head_reachesIn_bound p
  have len := TM.output_length_le_of_reachesIn p out
  obtain ⟨q,z,b⟩ := loading_run P N A p (o:=Tape.init []) (.inl rfl)
  have h := rewind_run P N A l a (s:=.load c.state) (.inr (congrArg State.load stop))
    (c.input,c.work) z s out
  have g := append_run P N A b h
  have initial : (machine P N).initCfg x=loading P N (P.initCfg x) (Tape.init []) := by
    have e : bundled (r:=r) (k:=k)
        ⟨fun _ => Tape.init [],Tape.init [],Tape.init [],fun _ => Tape.init []⟩=
          (fun _ => Tape.init []) := by
      funext i
      unfold bundled;cases (atPort r k).symm i <;> rfl
    simp only [loading,place,e]
  rw [initial]
  refine ⟨m+5*v.length+4+c.output.head+n,by omega,?_⟩
  exact g

end
end KnotRoundTrip.Next.Tally
