import FoldFast

/-! Use the projected first N variables and S as the observation.
The only fiber in which both X and Y can be positive has its
public variables forced to the same specified upper word.
An open square is excluded by the cold header in the whole space. -/
namespace KnotRoundTrip.Next.Overall.Fold
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Expand (emit form inside join valid)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Flags (co corner_of)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j : ℕ} {d : Bool} {p q : Space}
open Flags (clamp)
open Spot.Ordered.Screen (advance angular xy xy_c slide)
open Square (Pair)

def localAt (z : W) (p : Space) : Space := fun i => p (i+N z)
def display (z : W) (p : Space) : Space :=
  fun i => if i<N z then p i else if i=N z then p (3+N z) else 0
def target (z : W) : Space :=
  fun i => if i<N z then draw (Overall.best z) i else if i=N z then 1 else 0
def fiber (d : Bool) (z : W) (q : Space) := {p | p∈cube (form d z) ∧ display z p=q}
def chamber (d : Bool) (z : W) := fiber d z (target z)
def pairAt (d : Bool) (z : W) (p : Pair) :=
  p.1∈chamber d z ∧ p.2∈chamber d z ∧ p.1≠p.2
def cross (z : W) (p : Space) := localAt z p 2≠0 ∧ localAt z p 1≠0

theorem c_local (z : W) : Continuous (localAt z) := continuous_pi fun _ => continuous_apply _
theorem c_display (z : W) : Continuous (display z) := by
  apply continuous_pi
  intro i;unfold display
  split_ifs <;> first | exact continuous_apply _ | exact continuous_const

theorem corner_data (t : p∈cube (form d z)) (v : corner p a) :
    Expand.solution d z a := ((exactly _ _ _).mp (t.2 _ v)).2
theorem phase (t : p∈cube (form d z)) :
    Square.permitted d (localAt z p 2) (localAt z p 1) (localAt z p 0) := by
  have r (m) := (corner_data t (corner_of p m)).2.1.1
  unfold Square.permitted localAt
  constructor
  · intro x y
    have k := r (fun i => i=N z)
    simp only [inside,TapeCuts.skip,co] at k
    have u := k.1 (by simp [x]) (by simp [y])
    simpa using u
  intro x y
  cases d
  · have k := r (fun _ => True)
    simp only [inside,TapeCuts.skip,co] at k
    have u := k.2 (by simp [x]) (by simp [y])
    simpa using u
  have k := r (fun i => i≠N z)
  simp only [inside,TapeCuts.skip,co] at k
  have u := k.2 (by simp [x]) (by simp [y])
  simpa using u

theorem border (t : p∈cube (form true z)) : Square.border (localAt z p) := by
  have h := phase t
  by_contra! n
  unfold Square.border at n
  push Not at n
  exact zero_ne_one ((h.1 n.2.2.2 n.2.1).symm.trans (h.2 n.2.2.1 n.1))

theorem records (h : p∈cube (form d z)) (a : TotalAssignment)
    (c : corner p a) (w : a (2+N z)=true) (y : a (1+N z)=true) :
    trigger z ∧ a (3+N z)=true ∧ ∀ i<N z, a i= Overall.best z i := by
  have t := corner_data h c
  have s := t.2.1.2.1 y
  exact ⟨⟨possible t.1,(Expand.problem z).mp (Expand.honest t.2.1.2.2.2 s w)⟩,s,t.2.2 w s⟩

theorem unique (t : p∈cube (form d z)) (r : cross z p) :
    trigger z ∧ display z p=target z := by
  have x : p (2+N z)≠0 := r.1
  have y : p (1+N z)≠0 := r.2
  have pick (m : ℕ → Prop) (s : m (2+N z)) (u : m (1+N z)) :=
    records t _ (corner_of p m) (by simp [co,s,x]) (by simp [co,u,y])
  have a := pick (fun _ => True) trivial trivial
  have h := pick (fun i => i=2+N z ∨ i=1+N z) (.inl rfl) (.inr rfl)
  refine ⟨a.1,?_⟩
  funext i
  rw [display,target]
  split
  · rename_i b
    have e := h.2.2 i b
    have f := a.2.2 i b
    have n : i≠2+N z := by omega
    have k : i≠1+N z := by omega
    cases q : Overall.best z i
    · simpa [co,q,draw] using f
    simpa [co,q,draw,n,k] using e
  split
  · have e := h.2.1
    simpa [co,show 3+N z≠2+N z by omega,show 3+N z≠1+N z by omega] using e
  rfl
end
end KnotRoundTrip.Next.Overall.Fold
