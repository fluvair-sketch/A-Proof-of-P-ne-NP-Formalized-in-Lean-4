import PivotPair

/-! The control state, position of the output head, and the two
possible address orders are fixed. All other header fields and
both read symbols remain independent indices. -/
namespace KnotRoundTrip.Next.Shore.Fork
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (prior prior_at heads_available Old heads letters)
open Verdict (pack rule)
open Pivot (targets olds)
open scoped Classical
noncomputable section
variable {k pad j t n : ℕ} {D : TM k} {P : Packet} {r c : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old} {C : RawCircuit}
  {F : Verdict.Rule P.D.toTM} {u : Ink} {A : BoolInv 2 P.D.toTM.Q}


structure Key where
  time : ℕ
  inputPos : ℕ
  workPos : ℕ
  work : Γ
  out : Γ

def key {Q : Type} (t : ℕ) (m : Meta Q) (w o : Γ) : Key :=
  ⟨t,m.inputHead,m.workHead,w,o⟩
def mark {Q : Type} (t : ℕ) (m : Meta Q) (v : Old) := key t m (v (.inr false)) (v (.inr true))

def site {M : TM 1} (F : Verdict.Rule M) (m : Meta M.Q) := m.state=F.hot ∧ m.outHead=1
def head {M : TM 1} (F : Verdict.Rule M) (i : Key) : Meta M.Q :=
  ⟨F.hot,i.inputPos,i.workPos,1⟩
def active (P : Packet) (i : Key) :=
  i.time<P.d ∧ i.inputPos<2^P.w ∧ i.workPos<2^P.w

def symbols (w o : Γ) (b : Bool) : Ink := if b then letters o w else letters w o
def address (P : Packet) (F : Verdict.Rule P.D.toTM) (i : Key) (b : Bool) :=
  query P.D P.w i.time (head F i) (targets (head F i) b) (symbols i.work i.out b)

abbrev Paint := Key → Bool → Prop
def compatible (R : Paint) := ∀ i, R i false → ¬R i true
def bonus (R : Paint) {M : TM 1} (F : Verdict.Rule M) (t : ℕ) (m : Meta M.Q)
    (a : Addr) (u : Ink) :=
  site F m ∧ ∃ b w o, a=targets m b ∧ u=symbols w o b ∧ R (key t m w o) b
def idea (P : Packet) (F : Verdict.Rule P.D.toTM) (R : Paint)
    (t : ℕ) (m : Meta P.D.toTM.Q) (a : Addr) (u : Ink) :=
  Cut.Known P t m a u ∨ bonus R F t m a u
def renders (P : Packet) (F : Verdict.Rule P.D.toTM) (R : Paint)
    (A : BoolInv 2 P.D.toTM.Q) :=
  ∀ t m a u, NativeFits P.w t m a → (A t m a u=true ↔ idea P F R t m a u)

variable {R : Paint} {w o : Γ} {b : Bool}

theorem site_not (neg : Negative P.D P.w P.d P.cfg) (au : Cut.Author F)
    (h : site F m) : m≠Cut.states P t := by
  intro eq
  exact Cut.not_here neg au t ((congrArg Meta.state eq.symm).trans h.1)
    ((congrArg Meta.outHead eq.symm).trans h.2)

theorem separate {Q : Type} (m : Meta Q) : Function.Injective (targets m) := by
  intro b d e
  cases b <;> cases d <;> first | rfl | exact (Pivot.diff _ e).elim | exact (Pivot.diff _ e.symm).elim
theorem fields {w' o' : Γ} (h : symbols w o b=symbols w' o' b) : w = w' ∧ o = o' := by
  cases b
  · exact ⟨congrFun h 0,congrFun h 1⟩
  exact ⟨congrFun h 1,congrFun h 0⟩

theorem target (neg : Negative P.D P.w P.d P.cfg) (au : Cut.Author F)
    (read : renders P F R A) (h : site F m) (l : NativeFits P.w t m (targets m b)) :
    A t m (targets m b) (symbols w o b)=true ↔ R (key t m w o) b := by
  rw [read _ _ _ _ l]
  constructor
  · rintro (q|⟨_,d,w',o',eq,y,z⟩)
    · exact (site_not neg au h q.1).elim
    obtain rfl := separate m eq
    obtain ⟨rfl,rfl⟩ := fields y
    exact z
  exact fun q => .inr ⟨h,b,w,o,rfl,rfl,q⟩

end
end KnotRoundTrip.Next.Shore.Fork
