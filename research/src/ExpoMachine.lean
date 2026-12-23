import ExpoTape

/-! An 8-work-tape clock matching the upstream diagonalizer layout.
Tape 6 is doubled by copying the old unary digits to tape 5, then
consuming that copy backwards while appending to tape 6. Tapes
0–4 and 7 and the parked output retain their original contents. -/
namespace KnotRoundTrip.Next.Expo
open Complexity
open Complexity.TM (regCells regTape regCells_one regCells_blank)
open Tally (Act safe apply preserve)
open scoped Classical
noncomputable section

inductive Mode where
  | seed
  | read
  | copy
  | add
  | seek
  | exit
  | done
  deriving DecidableEq

instance : Fintype Mode where
  elems := {.seed,.read,.copy,.add,.seek,.exit,.done}
  complete := fun x => by cases x <;> simp

structure Cmd where
  state : Mode
  input : Dir3
  scratch : Act
  clock : Act

def action (s : Mode) (i a b : Γ) : Cmd :=
  match s with
  | .seed => ⟨.read,.stay,hold a,(.one,.stay)⟩
  | .read => if i=Γ.blank then ⟨.exit,.left,hold a,hold b⟩
    else ⟨.copy,.right,hold a,hold b⟩
  | .copy => if b=Γ.one then ⟨.copy,.stay,ones,forward⟩
    else ⟨.add,.stay,blank .left,blank .stay⟩
  | .add => if a=Γ.start then ⟨.seek,.stay,blank .right,blank .left⟩
    else ⟨.add,.stay,erase,ones⟩
  | .seek => if b=Γ.start then ⟨.read,.stay,blank .stay,blank .right⟩
    else ⟨.seek,.stay,blank .stay,reverse⟩
  | .exit => if i=Γ.start then ⟨.done,.right,hold a,hold b⟩
    else ⟨.exit,.left,hold a,hold b⟩
  | .done => ⟨.done,.stay,hold a,hold b⟩

def assign {X : Type} (f : Fin 8 → X) (a b : X) := fun j : Fin 8 =>
  if j=5 then a else if j=6 then b else f j
def ops (w : Fin 8 → Γ) (u : Cmd) := assign (fun j => hold (w j)) u.scratch u.clock

abbrev machine : TM 8 where
  Q := Mode
  qstart := .seed
  qhalt := .done
  δ := fun s i w o =>
    let u := action s i (w 5) (w 6)
    (u.state,fun j => (ops w u j).1,Tally.carry o,
      safe i u.input,fun j => safe (w j) (ops w u j).2,safe o .stay)
  δ_right_of_start := by
    intro s i w o;dsimp only
    refine ⟨fun h => ?_,fun j h => ?_,fun h => ?_⟩ <;> rw [safe,ite_eq_left h]

structure Frame where
  work : Fin 8 → Tape
  output : Tape
  other : ∀ i, (work i).read≠Γ.start
  out : output.read≠Γ.start

def cfg (f : Frame) (s : Mode) (i a b : Tape) : Cfg 8 machine.Q :=
  ⟨s,i,assign f.work a b,f.output⟩

theorem assigned (f : Frame) (a b : Tape) (u : Cmd) :
    (fun j => apply (assign f.work a b j) (ops (fun k => (assign f.work a b k).read) u j))
      =assign f.work (apply a u.scratch) (apply b u.clock) := by
  funext j
  by_cases h : j=5
  · subst j;simp [assign,ops]
  by_cases t : j=6
  · subst j;simp [assign,ops]
  simp only [ops,assign,ite_eq_right h,ite_eq_right t,unchanged _ (f.other j)]

theorem local_step (f : Frame) {s : Mode} (p : s≠Mode.done) (i a b : Tape) {u : Cmd}
    (v : action s i.read a.read b.read=u) :
    machine.step (cfg f s i a b) = some (cfg f u.state (i.move (safe i.read u.input))
      (apply a u.scratch) (apply b u.clock)) := by
  let W := assign f.work a b
  have k : W 5=a := by simp [W,assign]
  have l : W 6=b := by simp [W,assign]
  rw [TM.step,ite_eq_right (show (cfg f s i a b).state≠machine.qhalt from p)]
  change (let (s',r,o,d,g,t) := machine.δ s i.read (fun j => (W j).read) f.output.read
          some (Cfg.mk s' (i.move d) (fun j => (W j).writeAndMove (r j) (g j))
            (f.output.writeAndMove o t)))=_
  have h := unchanged f.output f.out
  have m := assigned f a b u
  simp only [machine,k,l,v,cfg]
  unfold apply at m
  unfold apply hold Tally.preserve at h
  dsimp only at h
  change (fun j => (W j).writeAndMove (ops (fun k => (W k).read) u j).1.toΓ
    (safe (W j).read (ops (fun k => (W k).read) u j).2))=_ at m
  rw [m,h];rfl

end
end KnotRoundTrip.Next.Expo
