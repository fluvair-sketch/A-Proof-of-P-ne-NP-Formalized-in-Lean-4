import Antagonist

/-! # Restore arbitrary initial work flags while multiplying exclusions

Only two movable repair cursors are needed besides the input checks.
`sense` uses the same yes/no test pooled on two labelled sources. The
second cursor is never initialized to a known bit. This recursion is a
semantics proof, not an argument against simplifying the circuit.
-/
namespace BatchLoom
open TrueFlag

abbrev State := Bool × Bool
inductive Gate where
  | plain : Bool → Gate
  | sense : Bool → Gate
  | flipPlain : Bool → Gate
  | flipSense : Bool → Gate

def rev : Gate → Gate
  | .plain b => .flipPlain b
  | .sense b => .flipSense b
  | .flipPlain b => .plain b
  | .flipSense b => .sense b

def step (x : State) : Gate → State
  | .plain b => (x.1 ^^ b,x.2)
  | .sense b => (x.1 ^^ (x.2 || b),x.2)
  | .flipPlain b => (x.1,x.2 ^^ b)
  | .flipSense b => (x.1,x.2 ^^ (x.1 || b))

def run (x : State) (u : List Gate) : State := u.foldl step x

theorem undo (x : State) (g : Gate) : step (step x g) g=x := by cases g <;> simp [step]

theorem split (x : State) (u v : List Gate) : run x (u++v) = run (run x u) v := List.foldl_append

theorem reverse (x : State) (u : List Gate) : run (run x u) u.reverse = x := by
  induction u generalizing x with
  | nil => rfl
  | cons g u ih =>
    rw [List.reverse_cons,split]
    change step (run (run (step x g) u) u.reverse) g = x
    rw [ih,undo]

theorem swap (x : State) (u : List Gate) : run x (u.map rev) = (run x.swap u).swap := by
  induction u generalizing x with
  | nil => rfl
  | cons g u ih =>
    have act : (step x (rev g)).swap = step x.swap g := by cases g <;> rfl
    rw [List.map_cons]
    change run (step x (rev g)) (u.map rev) = _
    rw [ih,act];rfl

def test (l : Bool) : List Bool → List Gate
  | [] => [.plain l]
  | k::ks =>
    let v := (test l ks).map rev
    [.sense k] ++ v ++ [.sense k] ++ v

def idle (l k : Bool) (ks : List Bool) : List Gate :=
  let v := (test l ks).map rev
  [.sense k,.sense k] ++ v ++ v

def gain (l : Bool) (ks : List Bool) := l && !(ks.any id)

theorem balanced (l k : Bool) (ks : List Bool) : (test l (k::ks)).Perm (idle l k ks) := by
  let v := (test l ks).map rev
  let g := Gate.sense k
  have a : (v++[g]).Perm ([g]++v) := List.perm_append_comm
  simpa only [test,idle,List.append_assoc,List.cons_append,List.nil_append,v,g] using
    List.Perm.cons g (a.append_right v)

theorem computes (l : Bool) (ks : List Bool) (x : State) :
    run x (test l ks) = (x.1 ^^ gain l ks,x.2) := by
  induction ks generalizing x with
  | nil => simp [run,test,gain,step]
  | cons k ks ih =>
    have one (y : State) : run y [Gate.sense k]=(y.1 ^^ (y.2 || k),y.2) := rfl
    simp only [test,split,swap,ih,one,Prod.swap]
    have law : ∀ a j k l b : Bool,
      (((a ^^ (j || k)) ^^ ((j ^^ (l && !b)) || k)), (j ^^ (l && !b)) ^^ (l && !b)) =
      ((a ^^ (l && !(k || b))),j) := by decide
    exact law _ _ _ _ _

theorem idle_id (l k : Bool) (ks : List Bool) (x : State) : run x (idle l k ks) = x := by
  have pair : run x [.sense k,.sense k] = x := undo x (.sense k)
  simp only [idle,split,pair,swap,computes,Prod.swap]
  simp

theorem length (l : Bool) (ks : List Bool) : (test l ks).length + 2 = 3*2^ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [test,List.length_append,List.length_map,List.length_cons,
      List.length_nil,Nat.pow_succ];omega

/-- This mixed difference is 1 at every order: the function depends on
all of the old checks jointly. It also admits a direct OR implementation. -/
theorem difference (l : Bool) (ks : List Bool) :
    (gain l (false::ks) ^^ gain l (true::ks)) = gain l ks := by simp [gain]

theorem base (ks : List Bool) : (gain false ks ^^ gain true ks) = !(ks.any id) := by simp [gain]

open scoped Classical
noncomputable section

theorem same_relation {W : Type} (R : W → Prop) (old : List W) (new : W) (x : State) :
    let ks := old.map (fun w => decide (R w))
    let l := decide (R new)
    (run x (test l ks)).2=x.2 ∧ ((run x (test l ks)).1 ≠ x.1 ↔ R new ∧ ∀ w ∈ old, ¬R w) := by
  dsimp only
  rw [computes]
  have ne : ∀ v b : Bool, ((v ^^ b) ≠ v ↔ b=true) := by decide
  refine ⟨rfl, (ne _ _).trans ?_⟩
  simp [gain,List.any_map]
end
end BatchLoom
