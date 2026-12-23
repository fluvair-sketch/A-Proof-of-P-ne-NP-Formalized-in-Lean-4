import RepairQuantifier

/-! # Time spent outside a complete observation fiber

There is no common finite level. `same` compares EVERY P predicate on
one packed public word. Even an arbitrary function of the entire exterior
profile cannot distinguish two lifts of a single point. This does not
give a witness that the desired semantic bit differs between the lifts.
-/
namespace FullExterior
open LivePairs CheckedMenu FixedTests Filter
open scoped Classical
noncomputable section
abbrev Lift := Ultrafilter Query
abbrev Test := ↥Complexity.P
abbrev Profile := Test → Bool

def project (u : Lift) : Profile := fun t => decide ({q | packed q ∈ t.val} ∈ u)
def same (u v : Lift) := project u = project v

theorem test {u v : Lift} (eq : same u v) (L : Complexity.Language) (p : L ∈ Complexity.P) :
    {q | packed q ∈ L} ∈ u ↔ {q | packed q ∈ L} ∈ v :=
  decide_eq_decide.mp (congrFun eq ⟨L,p⟩)

theorem receipt {u v : Lift} (eq : same u v) (f : Program) :
    NoRepair.win f ∈ u ↔ NoRepair.win f ∈ v := by
  have ex : NoRepair.win f = {q | packed q ∈ domain f} :=
    Set.ext fun _ => (agrees _ _).symm
  rw [ex];exact test eq _ (poly f)

def seen (u : Lift) (f : Program) := decide (NoRepair.win f ∈ u)

theorem all_receipts {u v : Lift} (h : same u v) : seen u = seen v :=
  funext fun f => decide_eq_decide.mpr (receipt h f)

/-- Unlimited adaptive computation on the *full* exterior, with any
additional state initially shared. Times may ask unrelated tests. -/
def drive {S : Type} (start : Profile → S) (step : ℕ → Profile → S → S) (u : Lift) : ℕ → S
  | 0 => start (project u)
  | n+1 => step n (project u) (drive start step u n)

theorem history {S : Type} (start : Profile → S) (step : ℕ → Profile → S → S)
    {u v : Lift} (eq : same u v) : drive start step u = drive start step v := by
  funext n;induction n with
  | zero => exact congrArg start eq
  | succ n ih => rw [drive,drive,ih,show project u=project v from eq]

/-- Old descent law, now with an arbitrary index set, not a finite
alphabet. This includes the whole stream and any postprocessing. -/
theorem descend {I Y : Type} (read : I → Profile → Y) :
    DescentLaw.Descends Set.univ project (fun u i => read i (project u)) := by
  intro u _ v _ eq
  exact congrArg (fun p i => read i p) eq

theorem no_time {I Y Z : Type} (read : I → Profile → Y) (aggregate : (I → Y) → Z)
    {u v : Lift} (h : same u v) :
    aggregate (fun i => read i (project u)) = aggregate (fun i => read i (project v)) :=
  congrArg aggregate (descend read u trivial v trivial h)

def positive (u : Lift) := OnePoint.pos ∈ u

def opposed (u v : Lift) := same u v ∧ positive u ∧ ¬positive v

theorem obstruction {u v : Lift} (h : opposed u v) (dec : Profile → Bool) :
    ¬ ((dec (project u)=true ↔ positive u) ∧ (dec (project v)=true ↔ positive v)) := by
  rintro ⟨a,b⟩
  exact h.2.2 (b.mp ((congrArg dec h.1).symm.trans (a.mpr h.2.1)))

/-- No old solver can succeed, including any fixed program with its own
history, clock and verified restarts, no matter its individual exponent. -/
theorem lost {u v : Lift} (h : opposed u v) (f : Program) : NoRepair.win f ∉ u := by
  intro hit
  have ev : ∀ᶠ q in (v : Filter Query), good f q := (receipt h.1 f).mp hit
  exact h.2.2 (ev.mono fun q ok => sound _ _ ok)
end
end FullExterior
