import TallyFinish

/-! A physical implementation of a nonadaptive list of arbitrary
binary queries. Instructions 0b append b to the query. Instructions
1b emit b, append the answer, and erase the query tape for reuse.
The buffer, the answer tape and both ordinary programs are charged. -/
namespace KnotRoundTrip.Next.BatchRead
open Complexity Tally
open scoped Classical
noncomputable section
inductive Phase (Q R : Type) where
  | old (s : State Q R)
  | token (b : Bool)
  | erase
  deriving DecidableEq, Fintype

variable {r k : ℕ} {Q R : Type}
abbrev Ctrl (P : TM r) (N : TM k) := Phase P.Q N.Q
abbrev Body (P : TM r) (N : TM k) := Op r k (Ctrl P N)
abbrev Loc (P : TM r) (N : TM k) := OracleCfg (count r k) (Ctrl P N)

def stage (s : Phase Q R) (q a b : Act) : Op r k (Phase Q R) :=
  ⟨s,.right,q,⟨fun _ => burn,a,b,fun _ => idle⟩,idle⟩

def embed (s : ActAt r k Q R) : Op r k (Phase Q R) :=
  ⟨.old s.state,s.input,s.query,s.work,s.output⟩

def route : Phase Q R → Option (Phase Q R × Phase Q R)
  | .old .ask => some (.old (.got true),.old (.got false))
  | _ => none

variable (P : TM r) (N : TM k)

def command (s : Ctrl P N) (i q : Γ) (w : Storage r k Γ) (o : Γ) : Body P N :=
  match s with
  | .old .copy =>
    if w.buffer=Γ.blank then embed (cmd P N .copy i w o)
    else stage (.token (decide (w.buffer=Γ.one))) idle burn idle
  | .token false => stage (.old .copy) (carry w.buffer,.right) burn idle
  | .token true => stage (.old .ask) idle burn (carry w.buffer,.right)
  | .old (.got b) => stage .erase back (preserve w.buffer .stay) (.ofBool b,.right)
  | .erase => stage (if q=Γ.start then .old .copy else .erase)
      back (preserve w.buffer .stay) idle
  | .old s => embed (cmd P N s i w o)

abbrev reader : OracleTM (count r k) where
  Q := Ctrl P N
  qstart := .old (.load P.qstart)
  qhalt := .old (.run N.qhalt)
  queryTransition := route
  localTransition := fun s i q w o => assemble (command P N s i q (slots w) o) i q w o
  localTransition_right_of_start := by
    intro s i q w o
    refine ⟨?_,?_,?_,?_⟩
    · intro h;rw [assemble];dsimp only;rw [safe,ite_eq_left h]
    · intro h;rw [assemble];dsimp only;rw [safe,ite_eq_left h]
    · intro j h;rw [assemble];dsimp only;rw [safe,ite_eq_left h]
    intro h;rw [assemble];dsimp only;rw [safe,ite_eq_left h]

variable (A : BooleanOracle)

def lifted (x : Location P N) : Loc P N := ⟨.old x.state,x.input,x.query,x.work,x.output⟩
def act (a : Body P N) (i q : Tape) (w : Storage r k Tape) (o : Tape) : Loc P N :=
  place a.state (i.move (safe i.read a.input)) (apply q a.query)
    (advance w a.work) (apply o a.output)

theorem localStep {s : Ctrl P N} {i q o : Tape} {w : Storage r k Tape}
    (a : s≠.old (.run N.qhalt)) (b : route s=none) :
    (reader P N).step A (place s i q w o)=
      some (act P N (command P N s i.read q.read (reads w) o.read) i q w o) := by
  simp only [OracleTM.step,reader,place,act,ite_eq_right a,b,slots_read,assemble,
    ←bundled_step,apply]

def complete (x : Loc P N) (n : ℕ) (d : Γ) :=
  ∃ y, (reader P N).reachesIn A n x y ∧ (reader P N).halted y ∧ y.output.cells 1=d
theorem previous {x y : Loc P N} {m : ℕ} {d : Γ}
    (p : (reader P N).step A x=some y) (h : complete P N A y m d) :
    complete P N A x (m+1) d := by
  obtain ⟨z,v,t⟩ := h;exact ⟨z,.step p v,t⟩

theorem ordinary {s : Flag P N} {i q o : Tape} {w : Storage r k Tape}
    {y : Location P N} (h : (machine P N).step A (place s i q w o)=some y)
    (a : s≠State.run N.qhalt) (b : branch s=none) (c : route (Phase.old s)=none)
    (g : command P N (.old s) i.read q.read (reads w) o.read=
      embed (cmd P N s i.read (reads w) o.read)) :
    (reader P N).step A (lifted P N (place s i q w o))=some (lifted P N y) := by
  rw [local_step P N A a b] at h
  cases h
  change (reader P N).step A (place (.old s) i q w o)=_
  rw [localStep P N A (by intro e;exact a (Phase.old.inj e)) c,g]
  rfl

end
end KnotRoundTrip.Next.BatchRead
