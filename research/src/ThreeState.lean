import Continuations

/-! # A moving old reference is not yet a reference-free system

The three relative-controlled targets preserve the majority, but reach
all four relative classes with the same schedule counts. A common final
probe of R separates the cases where the old bit alone ties.
-/
namespace ThreeState
open Calibrate
abbrev I := Fin 3
abbrev G := Gate I
abbrev V := Calibrate.Vector I

def R : G := ⟨0,1,2,by decide,by decide,by decide⟩
def P : G := ⟨1,0,2,by decide,by decide,by decide⟩
def S : G := ⟨2,0,1,by decide,by decide,by decide⟩

def zero : V := fun _ => false
def x (q : V) := Calibrate.read q 0 1
def y (q : V) := Calibrate.read q 1 2
def label (q : V) := (x q,x (step q R))
def maj (q : V) := (q 0 && q 1) || (q 0 && q 2) || (q 1 && q 2)

theorem write_R (q : V) : x (step q R) = (x q ^^ !y q) ∧ y (step q R) = y q := by
  have f : ∀ a b c : Bool,
    ((a ^^ !(b ^^ c)) ^^ b) = ((a ^^ b) ^^ !(b ^^ c)) := by decide
  exact ⟨f _ _ _,rfl⟩

theorem write_S (q : V) : x (step q S) = x q ∧ y (step q S) = (y q ^^ !x q) := by
  exact ⟨rfl,(by decide : ∀ a b c : Bool, (b ^^ (c ^^ !(a ^^ b))) = ((b ^^ c) ^^ !(a ^^ b))) _ _ _⟩

theorem invariant (q : V) (g : G) (hg : g=R ∨ g=P ∨ g=S) : maj (step q g) = maj q := by
  let build (a b c : Bool) : V := fun i => if i=0 then a else if i=1 then b else c
  have reconstruct : build (q 0) (q 1) (q 2) = q := by
    funext i
    rcases (by decide : ∀ i : I, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl <;> rfl
  have all : ∀ a b c : Bool,
      maj (step (build a b c) R)=maj (build a b c) ∧
      maj (step (build a b c) P)=maj (build a b c) ∧
      maj (step (build a b c) S)=maj (build a b c) := by unfold build;decide
  have k := all (q 0) (q 1) (q 2)
  rw [reconstruct] at k
  rcases hg with rfl|rfl|rfl
  · exact k.1
  · exact k.2.1
  · exact k.2.2

theorem fixed_majority (q : V) (w : List G) (ok : ∀ g ∈ w, g=R ∨ g=P ∨ g=S) :
    maj (play q w) = maj q := by
  induction w generalizing q with
  | nil => rfl
  | cons g w ih =>
    exact (ih (step q g) (fun t h => ok _ (List.mem_cons_of_mem _ h))).trans
      (invariant q g (ok _ List.mem_cons_self))

def test : Bool × Bool → List G
  | (false,true) => [R,R,P,P,S,S]
  | (true,false) => [P,R,P,R,S,S]
  | (true,true) => [R,P,R,P,S,S]
  | (false,false) => [R,S,R,S,P,P]

theorem coverage (a : Bool × Bool) : label (play zero (test a)) = a := by
  rcases a with ⟨a,b⟩;cases a <;> cases b <;> rfl

theorem common (a : Bool × Bool) : (test a).Perm [R,R,P,P,S,S] := by
  have sw (a b : G) (t : List G) : List.Perm ([a,b,a,b]++t) ([a,a,b,b]++t) :=
    List.Perm.cons a (List.Perm.swap _ _ _)
  rcases a with ⟨a,b⟩;cases a <;> cases b
  · exact (sw R S [P,P]).trans (List.Perm.cons R (List.Perm.cons R
      (List.perm_append_comm (l₁:=[S,S]) (l₂:=[P,P]))))
  · exact List.Perm.refl _
  · exact (sw P R [S,S]).trans (List.Perm.append_right [S,S]
      (List.perm_append_comm (l₁:=[P,P]) (l₂:=[R,R])))
  · exact sw R P [S,S]

theorem lower {M : Type} [Fintype M] (summary : (Bool × Bool) → M)
    (recover : M → Bool × Bool) (valid : ∀ a, recover (summary a) = label (play zero (test a))) :
    4 ≤ Fintype.card M := by
  have one : Function.LeftInverse recover summary := fun a => (valid a).trans (coverage a)
  simpa using Fintype.card_le_of_injective summary one.injective
end ThreeState
