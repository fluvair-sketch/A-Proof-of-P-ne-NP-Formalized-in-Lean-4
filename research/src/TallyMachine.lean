import TallyLayout

/-! Finite control for the two ordinary machines and the intervening
table read. A non-query transition always obeys the marker rule.
Every lookup has its own time step. -/
namespace KnotRoundTrip.Next.Tally
open Complexity
open scoped Classical
noncomputable section
variable {r k : ℕ} {Q R : Type}
abbrev ActAt (r k : ℕ) (Q R : Type) := Op r k (State Q R)

def mid (s : State Q R) (q src dst : Act) : ActAt r k Q R :=
  ⟨s,.right,q,⟨fun _ => burn,src,dst,fun _ => idle⟩,idle⟩
def wind (c : Γ) : ActAt r k Q R :=
  mid (if c=Γ.start then .copy else .rewind) idle (preserve c .left) idle
def copying (c d : Γ) : ActAt r k Q R :=
  if c=Γ.blank then mid .retreat burn burn (preserve d .left)
  else mid .ask idle burn (carry c,.right)
def got (c : Γ) (b : Bool) : ActAt r k Q R :=
  mid .copy (.one,.right) (preserve c .stay) (.ofBool b,.right)
def reverseLine (d : Γ) : ActAt r k Q R :=
  mid (if d=Γ.start then .prepare else .retreat) burn burn (preserve d .left)
def beginLine (s : R) (d : Γ) : ActAt r k Q R :=
  ⟨.run s,.right,burn,⟨fun _ => burn,burn,preserve d .left,fun _ => back⟩,back⟩

variable (P : TM r) (N : TM k)
abbrev Flag (P : TM r) (N : TM k) := State P.Q N.Q
abbrev Cmd (P : TM r) (N : TM k) := ActAt r k P.Q N.Q
abbrev Location (P : TM r) (N : TM k) := OracleCfg (count r k) (Flag P N)

def firstCmd (s : P.Q) (a : Γ) (w : Storage r k Γ) : Cmd P N :=
  let (m,v,o,i,x,j) := P.δ s a w.first w.buffer
  ⟨.load m,i,idle,⟨fun b => (v b,x b),(o,j),idle,fun _ => idle⟩,idle⟩
def lastCmd (s : N.Q) (w : Storage r k Γ) (b : Γ) : Cmd P N :=
  let (m,v,o,i,x,j) := N.δ s w.line w.last b
  ⟨.run m,.right,burn,⟨fun _ => burn,burn,preserve w.line i,fun h => (v h,x h)⟩,(o,j)⟩

def cmd (s : Flag P N) (i : Γ) (w : Storage r k Γ) (o : Γ) : Cmd P N :=
  match s with
  | .load z => if z=P.qhalt then wind w.buffer else firstCmd P N z i w
  | .rewind => wind w.buffer
  | .copy => copying w.buffer w.line
  | .ask => mid .prepare burn burn burn
  | .got b => got w.buffer b
  | .retreat => reverseLine w.line
  | .prepare => beginLine N.qstart w.line
  | .run z => lastCmd P N z w o

abbrev machine : OracleTM (count r k) where
  Q := Flag P N
  qstart := .load P.qstart
  qhalt := .run N.qhalt
  queryTransition := branch
  localTransition := fun s i q w o => assemble (cmd P N s i (slots w) o) i q w o
  localTransition_right_of_start := by
    intro s i q w o
    refine ⟨?_,?_,?_,?_⟩
    · intro h;rw [assemble];dsimp only;rw [safe,ite_eq_left h]
    · intro h;rw [assemble];dsimp only;rw [safe,ite_eq_left h]
    · intro j h;rw [assemble];dsimp only;rw [safe,ite_eq_left h]
    intro h;rw [assemble];dsimp only;rw [safe,ite_eq_left h]

variable (A : BooleanOracle)
def following (a : Cmd P N) (i q : Tape) (w : Storage r k Tape) (o : Tape) :
    Location P N :=
  place a.state (i.move (safe i.read a.input)) (apply q a.query)
    (advance w a.work) (apply o a.output)

theorem local_step {s : Flag P N} {i q o : Tape} {w : Storage r k Tape}
    (a : s≠State.run N.qhalt) (b : branch s=none) :
    (machine P N).step A (place s i q w o)=
      some (following P N (cmd P N s i.read (reads w) o.read) i q w o) := by
  simp only [OracleTM.step,machine,place,following,ite_eq_right a,b,slots_read,assemble,
    ←bundled_step,apply]

def done (x : Location P N) (m : ℕ) (d : Γ) :=
  ∃ y, (machine P N).reachesIn A m x y ∧ (machine P N).halted y ∧ y.output.cells 1=d

theorem backstep {x y : Location P N} {m : ℕ} {d : Γ}
    (p : (machine P N).step A x=some y) (h : done P N A y m d) :
    done P N A x (m+1) d := by
  obtain ⟨z,v,t⟩ := h
  exact ⟨z,.step p v,t⟩

end
end KnotRoundTrip.Next.Tally
