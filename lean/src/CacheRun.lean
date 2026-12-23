import CacheRead
import Complexitylib.Models.TuringMachine.SpaceTime.Internal.Reachability

/-! Every real input position is read exactly once. All copied
bits persist for the rest of the execution. A reboot is allowed
to consume time and erase scratch without destroying this tape. -/
namespace KnotRoundTrip.Next.Cache
open Complexity
open scoped Classical
noncomputable section
variable {k : ℕ} (M : TM k)

open TM (idleDir readBackWrite retargetInputStarted)
variable {x : W} {i t : ℕ} {c d : State M}
def saved (x : W) (c : State M) :=
  c.input=atHead x (x.length+1) ∧
  (c.work (Fin.last k)).cells=(Tape.init (x.map Γ.ofBool)).cells

theorem action (s : Q M) (w : Fin (k+1) → Γ) (o : Γ) :
    (act M s .blank w o).2.2.2.1=Dir3.stay ∧
    (act M s .blank w o).2.1 (Fin.last k)=readBackWrite (w (Fin.last k)) := by
  cases s with
  | inl b => simp [act,turn,idleDir]
  | inr a => simp [act,TM.retargetInputStarted,TM.retargetInput,idleDir];rfl

theorem retained (r : (machine M).step c=some d) (p : saved M x c) : saved M x d := by
  have h := TM.state_ne_qhalt_of_step r
  rw [TM.step,ite_eq_right h] at r
  cases Option.some.inj r
  let w := fun j => (c.work j).read
  let u := act M c.state c.input.read w c.output.read
  change c.input.move u.2.2.2.1=atHead x (x.length+1) ∧
    ((c.work (Fin.last k)).writeAndMove (u.2.1 (Fin.last k)).toΓ
      (u.2.2.2.2.1 (Fin.last k))).cells=_
  unfold u
  rw [p.1,read_end]
  rw [(action M _ _ _).1,(action M _ _ _).2]
  refine ⟨rfl,?_⟩
  have e : c.work (Fin.last k)=atHead x (c.work (Fin.last k)).head := Tape.ext rfl p.2
  generalize (act M _ _ _ _).2.2.2.2.1 (Fin.last k)=d
  unfold w
  rw [e,same];cases d <;> rfl

theorem invariant {a b : Cfg (k+1) (machine M).Q}
    (p : (machine M).reachesIn t a b) (u : saved M x a) : saved M x b := by
  induction p with
  | zero => exact u
  | step s _ ih => exact ih (retained M s u)

theorem after (r : (machine M).reachesIn t ((machine M).initCfg x) c)
    (h : x.length+1≤t) : saved M x c := by
  obtain ⟨v,k,p⟩ := TM.reachesIn_prefix_internal r h
  have eq := TM.reachesIn_right_unique k (copied M x)
  rw [eq] at p
  apply invariant M p
  exact ⟨rfl,by simp [stored,last,atHead]⟩

theorem head (r : (machine M).reachesIn t ((machine M).initCfg x) c) :
    c.input.head=min t (x.length+1) := by
  rcases le_total (x.length+1) t with h|h
  · rw [(after M r h).1,min_eq_right h];rfl
  rw [min_eq_left h]
  cases t with
  | zero =>
    have e : c=(machine M).initCfg x := TM.reachesIn_right_unique r .zero
    rw [e];rfl
  | succ t =>
    rw [TM.reachesIn_right_unique r (upto M x (Nat.le_of_succ_le_succ h))];rfl

theorem once (x : W) (h : i<x.length) :
    ∃! t, ∃ c, (machine M).reachesIn t ((machine M).initCfg x) c ∧ c.input.head=i+1 := by
  refine ⟨i+1,⟨_,upto M x h.le,rfl⟩,?_⟩
  rintro t ⟨c,r,p⟩
  rw [head M r] at p
  omega

def clock (T : ℕ → ℕ) (n : ℕ) := 2*n+3+T n

theorem decides {L : Language} {T : ℕ → ℕ} (h : M.DecidesInTime L T) :
    (machine M).DecidesInTime L (clock T) := by
  intro x
  obtain ⟨c,t,p,r,e,a,b⟩ :=
    TM.retargetInputStarted_decidesVirtual M h x (atHead x (x.length+1))
  exact ⟨embed M c,2*x.length+3+t,Nat.add_le_add_left p _,
    (machine M).reachesIn_trans (setup M x) (lift M r),congrArg Sum.inr e,a,b⟩
end
end KnotRoundTrip.Next.Cache
