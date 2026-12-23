import UCompute

/-! Global wire names. Lists follow the group-word convention:
the rightmost instruction acts first. Both controls may name the
same wire but neither may be the target. -/
namespace KnotRoundTrip.Next.Universal.Net
open scoped Classical
noncomputable section
variable {I J : Type}

structure Gate (I : Type) where
  a : I
  b : I
  t : I
  ha : a≠t
  hb : b≠t

abbrev State (I : Type) := I → Bool
def turn (g : Gate I) (s : State I) : State I :=
  fun i => if i=g.t then s i ^^ (s g.a && s g.b) else s i
def run (w : List (Gate I)) (s : State I) := w.foldr turn s

theorem single (g : Gate I) (s : State I) : turn g (turn g s)=s := by
  funext i
  by_cases h : i=g.t <;> simp [turn,h,g.ha,g.hb]

@[simp] theorem cons (g : Gate I) (w : List (Gate I)) (s : State I) :
    run (g::w) s=turn g (run w s) := rfl
theorem cat (u v : List (Gate I)) (s : State I) :
    run (u++v) s=run u (run v s) := List.foldr_append
theorem undo (w : List (Gate I)) (s : State I) :
    run w.reverse (run w s)=s := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [List.reverse_cons,cat,cons,cons]
    exact (congrArg (run w.reverse) (single g _)).trans ih

def send (f : I → J) (inj : Function.Injective f) (g : Gate I) : Gate J :=
  ⟨f g.a,f g.b,f g.t,inj.ne g.ha,inj.ne g.hb⟩
theorem project (f : I → J) (inj : Function.Injective f) (w : List (Gate I)) (s : State J) :
    (run (w.map (send f inj)) s) ∘ f=run w (s ∘ f) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [List.map_cons,cons,cons,← ih]
    funext i
    simp only [Function.comp_apply,turn,send]
    by_cases e : i=g.t
    · rw [e,ite_eq_left rfl,ite_eq_left rfl]
    rw [ite_eq_right (inj.ne e),ite_eq_right e]
theorem outside (f : I → J) (inj : Function.Injective f) (w : List (Gate I)) (s : State J)
    (j : J) (off : ∀ i, j≠f i) : run (w.map (send f inj)) s j=s j := by
  induction w with
  | nil => rfl
  | cons g w ih => rw [List.map_cons,cons,turn,send,ite_eq_right (off g.t)];exact ih

abbrev output (I : Type) := Option I
def pad (s : State I) (z : Bool) : State (output I) := fun j => j.elim z s
def lift (w : List (Gate I)) : List (Gate (output I)) := w.map (send some (Option.some_injective _))

theorem keep (w : List (Gate I)) (s : State I) (z : Bool) :
    run (lift w) (pad s z)=pad (run w s) z := by
  funext j
  cases j with
  | none => exact outside _ _ _ _ none (fun _ => by simp)
  | some i => exact congrFun (project some (Option.some_injective _) w (pad s z)) i

def copy (i : I) : Gate (output I) := ⟨some i,some i,none,by simp,by simp⟩
theorem copied (i : I) (s : State I) (z : Bool) :
    turn (copy i) (pad s z)=pad s (z ^^ s i) := by
  funext j
  cases j <;> simp [turn,copy,pad]
def clean (w : List (Gate I)) (i : I) := lift w.reverse ++ (copy i :: lift w)
theorem cleaned (w : List (Gate I)) (s : State I) (z : Bool) (i : I) :
    run (clean w i) (pad s z)=pad s (z ^^ run w s i) := by
  rw [clean,cat,cons,keep,copied,keep,undo]

theorem length (w : List (Gate I)) (i : I) :
    (clean w i).length=2*w.length+1 := by
  simp [clean,lift];omega
end
end KnotRoundTrip.Next.Universal.Net
