import OwnExpandTape

/-! An explicit two-work-tape expander. The input is read forwards
to print the doubled prefix and backwards to count groups of c.
On reaching a full group, the two registers exchange roles. -/
namespace CoastlineQ.Own.Expand
open Complexity Complexity.TM
open Pace (raw ready parked)
open scoped Classical
noncomputable section

inductive Mode (c : ℕ)
  | boot | scan | again | sep | seed
  | count (b : Bool) (r : Fin (c+1))
  | take (b : Bool) | twice (b : Bool)
  | home | stop
  deriving DecidableEq, Fintype

def first (b : Bool) : Fin 2 := if b then 1 else 0
def duo {α : Type} (b : Bool) (a h : α) : Fin 2 → α :=
  fun r => if r=first b then a else h

theorem pick {α : Type} (b : Bool) (a h : α) : duo b a h (first b)=a :=
  ite_eq_left rfl

theorem swap {α : Type} (b : Bool) (a h : α) : duo b a h=duo (!b) h a := by
  funext i
  cases b <;> fin_cases i <;> rfl

variable {c : ℕ}
abbrev Row (c : ℕ) := Mode c × Dir3 × (Fin 2 → Op) × Op

def rule (s : Mode c) (i : Γ) (w : Fin 2 → Γ) (o : Γ) : Row c :=
  match s with
  | .boot => (.scan,.right,fun _ => hold,hold)
  | .scan =>
    if i=Γ.blank then (.sep,.stay,fun _ => hold,put false)
    else (.again,.stay,fun _ => hold,copy i)
  | .again => (.scan,.right,fun _ => hold,copy i)
  | .sep => (.seed,.stay,fun _ => hold,put true)
  | .seed => (.count false 0,.left,duo false mark hold,put false)
  | .count b r =>
    if i=Γ.start then (.home,.right,fun _ => hold,back)
    else if h : r.val+1<c then
      (.count b ⟨r.val+1,by omega⟩,.left,fun _ => hold,hold)
    else (.take b,.stay,duo b back hold,hold)
  | .take b =>
    if w (first b)=Γ.start then (.count (!b) 0,.left,fun _ => hold,hold)
    else (.twice b,.stay,duo b erase mark,put false)
  | .twice b => (.take b,.stay,duo b back mark,hold)
  | .home =>
    if o=Γ.start then (.stop,.stay,fun _ => hold,hold)
    else (.home,.stay,fun _ => hold,back)
  | .stop => (.stop,.stay,fun _ => hold,hold)

theorem right {s : Γ} {d : Dir3} (e : s=Γ.start) : guardDir s d=.right :=
  ite_eq_left e

def printer (c : ℕ) : TM 2 where
  Q := Mode c
  qstart := .boot
  qhalt := .stop
  δ q i w o :=
    let a := rule q i w o
    (a.1,fun r => write (a.2.2.1 r) (w r),write a.2.2.2 o,guardDir i a.2.1,
      fun r => guardDir (w r) (a.2.2.1 r).2,guardDir o a.2.2.2.2)
  δ_right_of_start := fun _ _ _ _ => ⟨right,fun _ => right,right⟩

def apply2 (ops : Fin 2 → Op) (w : Fin 2 → Tape) := fun r => use (ops r) (w r)
theorem both (b : Bool) (a d : Op) (t u : Tape) :
    apply2 (duo b a d) (duo b t u)=duo b (use a t) (use d u) := by
  funext i
  simp only [apply2,duo]
  split <;> rfl

theorem idle (b : Bool) (t u : Tape) :
    apply2 (fun _ => hold) (duo b t u)=duo b (use hold t) (use hold u) := by
  funext i
  simp only [apply2,duo]
  split <;> rfl

def cfg (q : Mode c) (i : Tape) (w : Fin 2 → Tape) (o : Tape) : Cfg 2 (printer c).Q :=
  ⟨q,i,w,o⟩
def effect (a : Row c) (i : Tape) (w : Fin 2 → Tape) (o : Tape) :=
  cfg a.1 (go a.2.1 i) (apply2 a.2.2.1 w) (use a.2.2.2 o)

theorem tick {q : Mode c} {i o : Tape} {w : Fin 2 → Tape} (live : q≠.stop) :
    (printer c).step (cfg q i w o)=
      some (effect (rule q i.read (fun r => (w r).read) o.read) i w o) := by
  rw [TM.step,ite_eq_right (show (cfg q i w o).state≠(printer c).qhalt from live)]
  rfl

def pairReg (b : Bool) (m : ℕ) := duo b (tall m) (tall 0)
theorem rest (b : Bool) (m : ℕ) : apply2 (fun _ => hold) (pairReg b m)=pairReg b m := by
  rw [pairReg,idle,tall_hold,tall_hold]

theorem nilReg : (fun _ : Fin 2 => parked)=pairReg false 0 := by
  funext r
  simp [pairReg,duo,tall_empty]

def front (x : List Bool) := x.flatMap fun b => [b,b]
def zeros (x : List Bool) (n : ℕ) := pair x (List.replicate n false)
theorem more (x : List Bool) (n : ℕ) : zeros x n++[false]=zeros x (n+1) := by
  simp only [zeros,pair,List.append_assoc,List.replicate_succ']
theorem width (x : List Bool) (n : ℕ) : (zeros x n).length=2*x.length+2+n := by
  simp [zeros]

end
end CoastlineQ.Own.Expand
#print axioms CoastlineQ.Own.Expand.tick
