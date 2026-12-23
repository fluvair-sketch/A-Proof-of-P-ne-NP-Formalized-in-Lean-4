import PNP.ClockBridge

/-! Crossing sequences for the project's original physical OneHead,
without imposing a clock or a head-return condition. The two runs can
take different numbers of steps on each side. -/
namespace KnotRoundTrip.Next.Tape
open PNP.ClockBridge PNP.TriangleSimulation

def west (k i : Int) := decide (i≤k)
def endPos (k : Int) (a : Bool) := if a then k+1 else k

variable {P : OneHead} {k : Int} {a : Bool} {x y z : P.Config}

def zone (P : OneHead) (k : Int) (a : Bool) (x y : P.Config) :=
  ∀ i, west k i=a → x.label i=y.label i ∧ x.tape i=y.tape i

structure Mix (P : OneHead) (k : Int) (a : Bool) (x y z : P.Config) : Prop where
  left : west k x.pos=a
  right : west k y.pos=a
  control : z.control=x.control
  pos : z.pos=x.pos
  active : zone P k a z x
  passive : zone P k (!a) z y

theorem chain (u : zone P k a x y) (v : zone P k a y z) : zone P k a x z :=
  fun i w => ⟨(u i w).1.trans (v i w).1,(u i w).2.trans (v i w).2⟩
theorem back (u : zone P k a x y) : zone P k a y x :=
  fun i w => ⟨(u i w).1.symm,(u i w).2.symm⟩
theorem fixed (on' : west k x.pos=a) : zone P k (!a) x (P.next x) := by
  intro i h
  have ne : i≠x.pos := by
    rintro rfl;rw [on'] at h;cases a <;> contradiction
  exact ⟨rfl,by simp [OneHead.next,ne]⟩

theorem move_bound (P : OneHead) (x : P.Config) :
    x.pos-1≤(P.next x).pos ∧ (P.next x).pos≤x.pos+1 := by
  change x.pos-1 ≤ OneHead.move x.pos _ ∧ OneHead.move x.pos _ ≤ x.pos+1
  cases (P.action x).2.2 <;> simp only [OneHead.move] <;> omega

theorem edge (was : west k x.pos=a) (leaves : west k (P.next x).pos≠a) :
    west k (P.next x).pos=(!a) ∧ (P.next x).pos=endPos k a := by
  have h := move_bound P x
  cases a <;> simp [west,endPos] at was leaves ⊢ <;> omega

theorem common (mix : Mix P k a x y z) :
    (P.next z).control=(P.next x).control ∧ (P.next z).pos=(P.next x).pos ∧
    zone P k a (P.next z) (P.next x) ∧ zone P k (!a) (P.next z) y := by
  have on' : west k z.pos=a := by rw [mix.pos,mix.left]
  have view := mix.active x.pos mix.left
  have e : P.action z=P.action x := by
    rw [OneHead.action,OneHead.action,mix.control,mix.pos,view.1,view.2]
  refine ⟨congrArg Prod.fst e,by simp [OneHead.next,mix.pos,e],?_,
    chain (back (fixed on')) mix.passive⟩
  intro i h
  have t := mix.active i h
  exact ⟨t.1,by simp [OneHead.next,e,mix.pos,t.2]⟩

/-- State is recorded immediately after traversing the cut. -/
def trail (P : OneHead) (k : Int) : Nat → P.Config → List (Fin P.states)
  | 0, _ => []
  | n+1,c =>
    if west k (P.next c).pos=west k c.pos then trail P k n (P.next c)
    else (P.next c).control::trail P k n (P.next c)

theorem seek {m : Nat} {q : Fin P.states} {u : List (Fin P.states)}
    (active : west k y.pos=a) (e : trail P k m y=q::u) :
    ∃ m' y', m'<m ∧ orbit P.next m' y'=orbit P.next m y ∧
      west k y'.pos=(!a) ∧ y'.pos=endPos k a ∧ y'.control=q ∧
      trail P k m' y'=u ∧ zone P k (!a) y y' := by
  induction m generalizing y with
  | zero => simp [trail] at e
  | succ m ih =>
    rw [trail,active] at e
    split at e
    · rename_i stay
      obtain ⟨l,z,w,v,h,p,j,r,t⟩ := ih stay e
      exact ⟨l,z,Nat.lt_succ_of_lt w,v,h,p,j,r,chain (fixed active) t⟩
    rename_i leaves
    obtain ⟨left,p⟩ := edge active leaves
    obtain ⟨c,r⟩ := List.cons.inj e
    exact ⟨m,P.next y,Nat.lt_succ_self _,rfl,left,p,c,r,fixed active⟩

def accepts (P : OneHead) (x : P.Config) (n : Nat) :=
  P.result (orbit P.next n x).control=some true

theorem splice {n m : Nat} (mix : Mix P k a x y z)
    (tx : accepts P x n) (ty : accepts P y m)
    (e : trail P k n x=trail P k m y) :
    ∃ r, accepts P z r := by
  suffices general : ∀ b, ∀ {n m : Nat} {x y z : P.Config} {a : Bool},
      n+m≤b → Mix P k a x y z → accepts P x n → accepts P y m →
      trail P k n x=trail P k m y → ∃ r, accepts P z r by
    exact general _ le_rfl mix tx ty e
  clear mix tx ty e
  intro b
  induction b with
  | zero =>
    intro n m x y z a limit mix tx _ _
    obtain rfl : n=0 := by omega
    exact ⟨0,by change P.result z.control=some true;rw [mix.control];exact tx⟩
  | succ b ih =>
    intro n m x y z a limit mix tx ty e
    cases n with
    | zero => exact ⟨0,by change P.result z.control=some true;rw [mix.control];exact tx⟩
    | succ n =>
      obtain ⟨c,p,l,r⟩ := common mix
      rw [trail,mix.left] at e
      split at e
      · rename_i stay
        obtain ⟨j,v⟩ := ih (n:=n) (m:=m) (x:=P.next x) (y:=y) (z:=P.next z)
          (a:=a) (by omega) ⟨stay,mix.right,c,p,l,r⟩ tx ty e
        exact ⟨j+1,v⟩
      rename_i exits
      obtain ⟨m',y',small,equal,west',pos',control',rest,kept⟩ := seek mix.right e.symm
      obtain ⟨on',at'⟩ := edge mix.left exits
      have ty' : accepts P y' m' := by rw [accepts,equal];exact ty
      have new : Mix P k (!a) y' (P.next x) (P.next z) :=
        ⟨west',on',c.trans control'.symm,p.trans (at'.trans pos'.symm),chain r kept,
          by rw [Bool.not_not];exact l⟩
      obtain ⟨j,v⟩ := ih (n:=m') (m:=n) (by omega) new ty' tx rest
      exact ⟨j+1,v⟩

end KnotRoundTrip.Next.Tape
