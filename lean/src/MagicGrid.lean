import HistoryEndpoint

/-! # A six-context, nine-variable parity experiment
Rows are indexed by `false`, columns by `true`. Outcome false denotes +1
and true denotes -1. No physical law is assumed of classical P algorithms.
-/
namespace MagicGrid
abbrev Idx := Fin 3
abbrev Context := Bool × Idx
abbrev Triple := Idx → Bool
abbrev Grid := Idx → Triple

def parity (t : Triple) := (t 0 ^^ t 1) ^^ t 2
def target (c : Context) : Bool := c.1 && decide (c.2 = 2)
def see (X : Grid) (c : Context) : Triple := if c.1 then fun j => X j c.2 else X c.2
abbrev ok (X : Grid) (c : Context) := parity (see X c) = target c
def tests (b : Bool) (X : Grid) := ∀ i, ok X (b,i)

def pm (c : Context) (t : Triple) := parity t = target c

def template (b : Bool) : Grid := fun i j => b && decide (i=2) && decide (j=2)

theorem fits (b : Bool) : tests b (template b) := by
  exact (by decide : ∀ x : Bool, ∀ i : Idx, ok (template x) (x,i)) b

private theorem regroup (a b c d e f g h i : Bool) :
    ((((a ^^ b) ^^ c) ^^ ((d ^^ e) ^^ f)) ^^ ((g ^^ h) ^^ i)) =
    ((((a ^^ d) ^^ g) ^^ ((b ^^ e) ^^ h)) ^^ ((c ^^ f) ^^ i)) := by
  revert a b c d e f g h i
  decide

theorem same_total (X : Grid) :
    parity (fun i => parity (see X (false,i))) = parity (fun i => parity (see X (true,i))) :=
  regroup (X 0 0) (X 0 1) (X 0 2) (X 1 0) (X 1 1) (X 1 2) (X 2 0) (X 2 1) (X 2 2)

theorem total {X : Grid} {b : Bool} (pass : tests b X) :
    parity (fun i => parity (see X (b,i))) = b := by
  have eq : (fun i => parity (see X (b,i))) = fun i => target (b,i) := funext pass
  rw [eq];cases b <;> rfl

theorem incompatible {X : Grid} (l : tests false X) (r : tests true X) : False :=
  Bool.false_ne_true ((total l).symm.trans ((same_total X).trans (total r)))

theorem no_table (X : Grid) : ¬ ∀ c, ok X c :=
  fun h => incompatible (fun i => h (false,i)) (fun i => h (true,i))

/-- The total parity of the nine responses decodes the only possible arm. -/
def move (X : Grid) := parity (fun i => parity (see X (false,i)))

theorem reads {b : Bool} {X : Grid} (h : tests b X) : move X = b := by
  cases b with
  | false => exact total h
  | true => exact (same_total X).trans (total h)

/-- There is a table with precisely the indicated equation broken. -/
def puncture (c : Context) : Grid := fun i j =>
  if c.1 then decide (i=0) && (decide (j=c.2) ^^ decide (j=2))
  else decide (i=c.2) && decide (j=2)

theorem one_fault (c d : Context) : ok (puncture c) d ↔ d ≠ c := by
  obtain ⟨a,i⟩ := c
  obtain ⟨b,j⟩ := d
  exact (by decide : ∀ x : Bool, ∀ k : Idx, ∀ y : Bool, ∀ h : Idx,
    ok (puncture (x,k)) (y,h) ↔ (y,h) ≠ (x,k)) a i b j

theorem proper (S : Set Context) (missing : ∃ c, c ∉ S) :
    ∃ X, ∀ d ∈ S, ok X d := by
  obtain ⟨c,hc⟩ := missing
  exact ⟨puncture c,fun d hd => (one_fault c d).mpr (fun e => hc (e ▸ hd))⟩

/-- Make one line of any parity with any chosen value at a specified site. -/
def fill (j : Idx) (v p : Bool) : Triple := fun i =>
  if i = j then v else if i = (if j = 0 then 1 else 0) then (v ^^ p) else false

theorem fill_parity (j : Idx) (v p : Bool) : parity (fill j v p) = p :=
  (by decide : ∀ i : Idx, ∀ x y, parity (fill i x y) = y) j v p

theorem fill_at (j : Idx) (v p : Bool) : fill j v p j = v := by simp [fill]

/-- Every single shared event takes both values in both bases. -/
theorem full_marginal (c : Context) (i : Idx) (v : Bool) :
    ∃ t, pm c t ∧ t i = v := ⟨_,fill_parity i v (target c),fill_at i v (target c)⟩

def gridOf (b : Bool) (f : Idx → Triple) : Grid :=
  if b then fun i j => f j i else f

theorem parallel (b : Bool) (f : Idx → Triple) (i : Idx) :
    see (gridOf b f) (b,i) = f i := by cases b <;> rfl

theorem across (b : Bool) (f : Idx → Triple) (i : Idx) :
    see (gridOf b f) (!b,i) = fun j => f j i := by cases b <;> rfl

/-- Each side separately has ordinary full histories. A parallel context
has exactly its four allowed results, while a transverse line is free. -/
theorem project (b : Bool) (c : Context) (t : Triple) :
    (∃ X, tests b X ∧ see X c = t) ↔ (c.1 = b → pm c t) := by
  obtain ⟨a,i⟩ := c
  constructor
  · rintro ⟨X,h,rfl⟩ e
    change a=b at e
    subst a
    exact h _
  · intro h
    by_cases e : a=b
    · subst a
      let f : Idx → Triple := fun j => if j=i then t else see (template b) (b,j)
      refine ⟨gridOf b f,?_,?_⟩
      · intro j
        rw [ok,parallel]
        unfold f
        split
        next e => subst j;exact h rfl
        next => exact fits b j
      · rw [parallel];simp [f]
    · have flip : a = !b := by cases a <;> cases b <;> simp_all
      subst a
      let f : Idx → Triple := fun j => fill i (t j) (target (b,j))
      refine ⟨gridOf b f,?_,?_⟩
      · intro j
        rw [ok,parallel]
        exact fill_parity _ _ _
      · rw [across]
        exact funext fun j => fill_at _ _ _
end MagicGrid
