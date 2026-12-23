import Boundary

/-! # Strong contextuality can disappear without all events becoming extendible

Only support is discussed here. A locally legal outcome at C3 consists of
three PM bits t and two outgoing bits l,r. Exactly those with l ≠ r extend
to a total infinite solution. The finite-tail operator model selects the
OTHER half. There is no probability distribution over infinite solutions
realizing even one positive weight on the rejected half.
-/
namespace RootGap
open DoubleRail MagicGrid

def localOK (t : Triple) (l r : Bool) := (parity t ^^ (l ^^ r)) = true

def ports (X : Board) := ∀ j, X.link 0 true j = false

def record (t : Triple) (l r : Bool) : DoubleRail.Reading := ⟨t,false,false,l,r⟩

def extendsStar (t : Triple) (l r : Bool) := ∃ X : Board,
  ports X ∧ (∀ v, okAt X v) ∧ DoubleRail.read X (.base hub) = record t l r

theorem demands (X : Board) (p : ports X) (all : ∀ v, okAt X v) :
    X.link 0 false false ≠ X.link 0 false true := by
  have c := Boundary.leak X p all 0
  unfold ports at p
  simp only [Boundary.cut,p,Bool.xor_false] at c
  intro eq
  simp [eq] at c

/-- An even C3 triple is realized by duplicating it at C1. -/
def lift (t : Triple) (l : Bool) : Board :=
  ⟨fun i j => if j = 1 then false else t i,edge (fun _ => !l)⟩

theorem lift_read (t : Triple) (l : Bool) :
    DoubleRail.read (lift t l) (.base hub) = record t l (!l) := by
  have e : see (lift t l).core hub = t := by funext i;simp [see,lift,hub]
  rw [DoubleRail.read,e];cases l <;> rfl

theorem lift_all (t : Triple) (l : Bool) (even : parity t = false) :
    ∀ v, okAt (lift t l) v := by
  intro v
  cases v with
  | level i a => exact ray_all (fun _ => !l) (.level i a)
  | base c =>
    rcases c with ⟨b,j⟩
    cases b
    · change parityOf (DoubleRail.read (lift t l) (.base (false,j))) = false
      have e : see (lift t l).core (false,j) = fun k => if k=1 then false else t j := rfl
      rw [DoubleRail.read,e]
      simp [hub,parityOf,parity]
    · have cases3 : j = 0 ∨ j = 1 ∨ j = 2 := (by decide : ∀ i : Idx, i=0 ∨ i=1 ∨ i=2) j
      rcases cases3 with e|e|e <;> subst j
      · have e : see (lift t l).core (true,0) = t := by funext i;rfl
        rw [okAt,DoubleRail.read,e,parityOf,even];rfl
      · rfl
      · change parityOf (DoubleRail.read (lift t l) (.base hub)) = true
        rw [lift_read,parityOf,record,even];cases l <;> rfl

theorem classify (t : Triple) (l r : Bool) :
    extendsStar t l r ↔ localOK t l r ∧ l ≠ r := by
  constructor
  · rintro ⟨X,p,all,e⟩
    have ok := all (.base hub)
    rw [okAt,e] at ok
    have e0 : X.link 0 false false = l := congrArg DoubleRail.Reading.r0 e
    have e1 : X.link 0 false true = r := congrArg DoubleRail.Reading.r1 e
    have loc : localOK t l r := by
      simpa [parityOf,record,localOK,want,hub,target] using ok
    exact ⟨loc,fun same => demands X p all (e0.trans (same.trans e1.symm))⟩
  · rintro ⟨ok,ne⟩
    have e : r = !l := (by decide : ∀ a b : Bool, a ≠ b → b = !a) l r ne
    have even : parity t = false :=
      (by decide : ∀ a b c : Bool, (a ^^ (b ^^ c)) = true → b ≠ c → a=false) _ _ _ ok ne
    subst r
    exact ⟨lift t l,by intro j;simp [lift,edge,source],lift_all _ _ even,lift_read _ _⟩

/-- A concrete local event that never extends, and a global assignment. -/
theorem logical :
    (∃ X, ports X ∧ ∀ v, okAt X v) ∧
    ∃ t l r, localOK t l r ∧ ¬ extendsStar t l r := by
  refine ⟨⟨ray (fun _ => false),by intro j; rfl,ray_all _⟩,?_⟩
  exact ⟨fun _ => true,false,false,rfl,fun h => ((classify _ _ _).mp h).2 rfl⟩
end RootGap
