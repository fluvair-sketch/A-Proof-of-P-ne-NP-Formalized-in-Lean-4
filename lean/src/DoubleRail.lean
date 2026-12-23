import ContextEndpoint

/-! # A two-lane extension of the six parity contexts

Level i of the ladder is the (i+1)-st layer after the last original
column. The pair of levels 2r, 2r+1 is published BEFORE request r. Each
level has two vertices and adjacent levels form complete bipartite links.
At k=0 only the false incoming port is present, from the old column C3.
-/
namespace DoubleRail
open MagicGrid

inductive Vertex where
  | base (c : Context)
  | level (i : ℕ) (a : Bool)
  deriving DecidableEq

abbrev Block := Bool → Bool → Bool
abbrev Route := ℕ → Bool
structure Board where
  core : Grid
  link : ℕ → Block

/-- Padded readout slots are fixed across all stages. -/
structure Reading where
  triple : Triple
  l0 : Bool
  l1 : Bool
  r0 : Bool
  r1 : Bool

def empty : Triple := fun _ => false

def hub : Context := (true,2)

def read (X : Board) : Vertex → Reading
  | .base c => ⟨see X.core c,false,false,
      if c=hub then X.link 0 false false else false,
      if c=hub then X.link 0 false true else false⟩
  | .level i a => ⟨empty,X.link i false a,X.link i true a,
      X.link (i+1) a false,X.link (i+1) a true⟩

def parityOf (r : Reading) := parity r.triple ^^ ((r.l0 ^^ r.l1) ^^ (r.r0 ^^ r.r1))

def want : Vertex → Bool
  | .base c => target c
  | .level _ _ => false

def arm : Vertex → Bool
  | .base c => c.1
  | .level i _ => decide (i%2=1)

def okAt (X : Board) (v : Vertex) := parityOf (read X v) = want v

def legal (b : Bool) (X : Board) := ∀ v, arm v = b → okAt X v

def bounded (N : ℕ) (X : Board) :=
  (∀ j, X.link 0 true j = false) ∧ (∀ k ≥ N, ∀ a b, X.link k a b = false)

def spanOK (r : ℕ) : Vertex → Prop
  | .base _ => True
  | .level i _ => i < 2*r+2

def source (u : Route) : ℕ → Bool
  | 0 => false
  | i+1 => u i

def edge (u : Route) (i : ℕ) : Block :=
  fun a b => decide (a = source u i ∧ b = u i)

def path (u : Route) (t : ℕ) : Board :=
  ⟨fun _ => empty, fun i a b => decide (i < t) && edge u i a b⟩

def ray (u : Route) : Board := ⟨fun _ => empty,edge u⟩

theorem fits (u : Route) {t N : ℕ} (le : t ≤ N) : bounded N (path u t) := by
  constructor
  · intro j;simp [path,edge,source]
  · intro i h a b;simp [path,show ¬ i < t by omega]

theorem on_edge (u : Route) {t i : ℕ} (h : i < t) (a b : Bool) :
    (path u t).link i a b = edge u i a b := by simp [path,h]

theorem hub_iff (c : Context) : target c = decide (c=hub) := by
  rcases c with ⟨a,i⟩
  cases a <;> simp [target,hub]

theorem base_ray (u : Route) (c : Context) : okAt (ray u) (.base c) := by
  by_cases h : c=hub
  · subst c
    cases e : u 0 <;> simp [okAt,parityOf,read,ray,edge,source,e,want,target,hub,parity,see,empty]
  · simp [okAt,parityOf,read,ray,h,want,hub_iff,parity,see,empty]
    cases c.1 <;> rfl

theorem read_base (u : Route) {t : ℕ} (h : 0 < t) (c : Context) :
    read (path u t) (.base c) = read (ray u) (.base c) := by
  simp only [read,ray,on_edge _ h]; rfl

private theorem enter (u : Route) (i : ℕ) (a : Bool) :
    (edge u i false a ^^ edge u i true a) = decide (a = u i) := by
  unfold edge
  cases source u i <;> simp

private theorem leave (u : Route) (i : ℕ) (a : Bool) :
    (edge u (i+1) a false ^^ edge u (i+1) a true) = decide (a=u i) := by
  unfold edge
  rw [source]
  cases u (i+1) <;> simp

theorem ray_all (u : Route) (v : Vertex) : okAt (ray u) v := by
  cases v with
  | base c => exact base_ray _ _
  | level i a =>
    simp only [okAt,parityOf,read,want,ray,enter,leave]
    cases (decide (a = u i)) <;> rfl

/-- The only defective vertex is the last vertex of a nonempty finite path. -/
theorem fault (u : Route) (t i : ℕ) (a : Bool) :
    ¬ okAt (path u t) (.level i a) ↔ i+1 = t ∧ a = u i := by
  by_cases early : i+1 < t
  · have eq : read (path u t) (.level i a) = read (ray u) (.level i a) := by
      simp only [read,ray,on_edge _ early,on_edge _ (show i<t by omega)]
    have yes : okAt (path u t) (.level i a) := by
      unfold okAt;rw [eq];exact ray_all _ _
    exact iff_of_false (fun bad => bad yes) (fun h => early.ne h.1)
  · by_cases inside : i < t
    · have endAt : t=i+1 := by omega
      have bit (b : Bool) : (path u t).link (i+1) a b = false := (fits u (le_refl t)).2 _ (by omega) _ _
      simp only [okAt,read,parityOf,on_edge _ inside,bit,want,enter]
      rw [endAt]
      by_cases h : a = u i <;> simp [h,empty,parity]
    · have gone := (fits u (le_refl t)).2
      have y : okAt (path u t) (.level i a) := by
        simp only [okAt,read,parityOf,gone i (by omega),gone (i+1) (by omega),want];rfl
      exact iff_of_false (fun no => no y) (by omega)

/-- The two trajectories always respect their own half of the cover. -/
def reach (r : ℕ) (b : Bool) := if b then 2*r+1 else 2*r+2

def half (u : Route) (r : ℕ) (b : Bool) := path u (reach r b)

theorem valid (u : Route) (r : ℕ) (b : Bool) :
    bounded (2*r+2) (half u r b) ∧ legal b (half u r b) := by
  have hp : 0 < reach r b := by unfold reach;split <;> omega
  refine ⟨fits u (by unfold reach;split <;> omega),?_⟩
  intro v fam
  cases v with
  | base c => unfold okAt half;rw [read_base u hp];exact base_ray _ _
  | level i a =>
    by_contra bad
    have e := ((fault u _ i a).mp bad).1
    simp only [arm] at fam
    cases b <;> simp [reach] at e fam <;> omega
end DoubleRail
