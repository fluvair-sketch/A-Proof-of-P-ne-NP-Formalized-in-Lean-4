import PoolFP
import PoolSound
import Slots

/-! One common public report, then all choices of the sole surviving slot.
The finite theorem has no asymptotic lower bound in its premises. -/
namespace SecondExchange
open CheckedMenu FixedTests LivePairs PNP.TriangleSimulation
open scoped Classical
noncomputable section

variable {m : ℕ}
abbrev Panel (m : ℕ) := Slot m → Board m
def Realizes (q : Query) (A : Panel m) :=
  ∀ i, Legal q (A i) ∧ sole q (A i) i
def Together (k : ℕ) (q : Query) (A : Panel m) :=
  ∀ i j, obs k (packed q) (A i) = obs k (packed q) (A j)
def cell (q : Query) (A : Panel m) (i j : Slot m) : Query := (q.1, A i j)
def Square (k : ℕ) (q : Query) (A : Panel m) :=
  Realizes q A ∧ Together k q A ∧ (∀ i, Function.Injective (A i)) ∧
    ∀ i j t, view k (cell q A i t) = view k (cell q A j t)

/-- The policy can depend on the full pre-deletion report. It never
receives the index of the live slot. This equivalence holds at a fixed q. -/
theorem swap (m k : ℕ) (q : Query) :
    (∀ d : Policy m, ¬Safe k d q) ↔ ∃ A : Panel m, Realizes q A ∧ Together k q A := by
  constructor
  · intro lose
    have all : ∃ c, ∀ i : Slot m, ∃ a : Board m,
        Legal q a ∧ sole q a i ∧ obs k (packed q) a = c := by
      by_contra! avoid
      choose d hd using avoid
      apply lose d
      intro a legal unique
      exact hd _ a legal unique rfl
    obtain ⟨c,h⟩ := all
    choose A legal unique seen using h
    exact ⟨A, fun i => ⟨legal i,unique i⟩, fun i j => (seen i).trans (seen j).symm⟩
  · rintro ⟨A,real,constant⟩ d safe
    let i := d (obs k (packed q) (A none))
    apply safe (A i) (real i).1
    rw [constant i none]
    exact (real i).2

private abbrev Table (m k : ℕ) := ↥(Palette.pool k) → Slot m
private def policy (k : ℕ) (t : Table m k) : Policy m :=
  fun s => if h : s ∈ Palette.pool k then t ⟨s,h⟩ else none

private def attempt (k : ℕ) (p : Table m k × Fin m) : Program :=
  ⟨fun x => result k (policy k p.1) x p.2, result_fp _ _ _⟩

def suite (m k : ℕ) : Finset Program :=
  Finset.univ.image (fun p : Table m k × Fin m => attempt k p)

theorem finite (hm : 0 < m) (k : ℕ) (q : Query) (live : yes q)
    (missed : miss (suite m k) q) : ∃ A : Panel m, Realizes q A ∧ Together k q A := by
  apply (swap m k q).mp
  intro d safe
  let t : Table m k := fun s => d s.val
  have works : Safe k (policy k t) q := by
    intro a legal
    have mem : obs k (packed q) a ∈ Palette.pool k := Palette.reported k _
    simpa only [policy, dif_pos mem, t] using safe a legal
  obtain ⟨i,h⟩ := solve hm k _ q live works
  exact missed (attempt k (t,i)) (Finset.mem_image.mpr ⟨(t,i),Finset.mem_univ _,rfl⟩) h

theorem lower_obs {k l : ℕ} (le : k ≤ l) {q : Query} {A : Panel m}
    (h : Together l q A) : Together k q A := by
  obtain ⟨drop,r⟩ := signature_refines le
  intro i j
  exact (r _).symm.trans ((congrArg drop (h i j)).trans (r _))

/-- In a sufficiently fine joint report, even equality between any two
slots is visible. Hence there can be no duplicated prefixes within a row. -/
theorem finite_square (hm : 0 < m) (k : ℕ) :
    ∃ f : Program, ∀ q : Query, yes q → ¬good f q → ∃ A : Panel m, Square k q A := by
  obtain ⟨l,ge,read⟩ := slot_level m k
  obtain ⟨f,cover⟩ := dominate (suite m l)
  refine ⟨f, fun q live bad => ?_⟩
  obtain ⟨A,real,same⟩ := finite hm l q live (cover q bad)
  refine ⟨A, real, lower_obs ge same, ?_, fun i j => (read q _ _ (same i j)).1⟩
  intro i a b e
  have eq := ((read q _ _ (same i a)).2 a b).mp e
  have ok := ((real a).2 a).mpr rfl
  rw [eq] at ok
  exact (((real a).2 b).mp ok).symm

end
end SecondExchange
