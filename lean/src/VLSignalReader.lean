import VLSignalPeriod

/-!
The one-argument version of the original 20/19 price test can use
one queried aperture. Every geometric parameter is now a constant:
dimension 64, exponent 6, precision 24, and the input (1,3,2,0,...).
Only the local row changes. Failure on arbitrary fixed readers is
still the unproved universal statement.
-/
namespace VerifierLift.Signal
noncomputable section
open scoped Classical
open PNP Replay Complexity BarrierRoundTrip
open PNP.TriangleSimulation (Probe)
open LivePairs (Query yes)
variable {q : ℕ}

def check (f : Query → ℕ) (x : Query) : Unit → Prop := fun _ => ¬Single.law f x
def pay (f : Query → ℕ) (x : Query) := costs false true 24 (run (check f x))
def positive (f : Query → ℕ) (x : Query) := IsLeast (pay f x) 1537
def ordinary (f : Query → ℕ) (x : Query) := IsLeast (pay f x) 1536

theorem outcome (f : Query → ℕ) (x : Query) :
    let T := VerifierLift.tensor (check f x)
    (Single.law f x → IsLeast {r | Width T r} 19 ∧ IsLeast {p | Pay T 24 p} 456 ∧
      ordinary f x ∧ IsLeast (costs true true 24 (run (check f x))) 1536) ∧
    (¬Single.law f x → IsLeast {r | Width T r} 20 ∧ IsLeast {p | Pay T 24 p} 480 ∧
      positive f x ∧ IsLeast (costs true true 24 (run (check f x))) 1538) := by
  have h := cost (check f x) (q:=24) (by decide) (by simp)
  have t := And.intro h.1 (And.intro h.2.1 (And.intro (h.2.2.1 true) (h.2.2.2 true)))
  have e : (∃ a, check f x a) ↔ ¬Single.law f x := ⟨fun ⟨_,r⟩ => r,fun n => ⟨(),n⟩⟩
  constructor
  · intro a
    simp only [ite_eq_right (mt e.mp (not_not.mpr a))] at t
    exact t
  · intro a
    simp only [ite_eq_left (e.mpr a)] at t
    exact t

theorem step (f : Query → ℕ) (x : Query) :
    (positive f x ↔ ¬Single.law f x) ∧ (ordinary f x ↔ Single.law f x) := by
  obtain ⟨a,b⟩ := outcome f x
  constructor
  · exact ⟨fun h same => (by decide : 1537≠1536)
      (IsLeast.unique h (a same).2.2.1),fun z => (b z).2.2.1⟩
  · refine ⟨fun h => Classical.byContradiction fun n => ?_,fun z => (a z).2.2.1⟩
    exact (by decide : 1536≠1537) (IsLeast.unique h (b n).2.2.1)

def answer (r : Transfer.Reader) (x : Query) := Single.digit (r.answers x.1 x.2)

theorem reader (r : Transfer.Reader) :
    (∀ x, ordinary (answer r) x) ↔ Transfer.Correct r := by
  simp only [(step _ _).2,Single.everywhere]
  have iffEq (x : Query) : answer r x=Single.bit x ↔ (r.answers x.1 x.2=true ↔ yes x) := by
    by_cases a : yes x <;> cases b : r.answers x.1 x.2 <;> simp [answer,Single.bit,Single.digit,a,b]
  simp only [iffEq]
  exact ⟨fun h x p => h (x,p),fun h x => h _ _⟩

theorem criterion :
    (ArithmeticTransfer.SourceTransfer ↔
      ∀ r : Transfer.Reader, ∃ x, positive (answer r) x) ∧
    (P≠NP ↔ ∀ c : Probe, 0<c.degree → ∃ x, positive (Single.read c) x) ∧
    (P=NP ↔ ∃ r : Transfer.Reader, ∀ x, ordinary (answer r) x) := by
  have e : Nonempty Weaving.Supply ↔ ∃ r : Transfer.Reader, ∀ x, ordinary (answer r) x := by
    simp only [reader]
    exact Weaving.supply_iff_reader
  have a : P≠NP ↔ ¬Nonempty Weaving.Supply :=
    Positive.Lap.r1_strength.symm.trans ArithmeticTransfer.source_iff_no_supply
  constructor
  · rw [ArithmeticTransfer.source_iff_no_supply,e]
    simp only [not_exists,not_forall,(step _ _).1,(step _ _).2]
  constructor
  · simp only [(step _ _).1]
    exact Single.scalar.2.1
  · rw [← e]
    exact not_iff_not.mp a

def original (s : Weaving.Supply) (x : Query) :=
  {a | ∃ u : ArithmeticTransfer.Joint s 2, u.run=run (check (answer s.reader) x) ∧
    u.precise 24 ∧ holds 24 u.toBook ∧ u.charge 24=a}

theorem honest (s : Weaving.Supply) (x : Query) :
    IsLeast (original s x) 1536 ∧
    (∀ u : ArithmeticTransfer.Joint s 2, u.precise 24 → 1536≤u.charge 24) := by
  have h := (reader s.reader).mpr s.correct x
  obtain ⟨b,⟨a,p,y,_⟩,bill⟩ := h.1
  have no (u : ArithmeticTransfer.Joint s 2) (d : u.precise 24) : 1536≤u.charge 24 :=
    ArithmeticTransfer.joint_lower u (by decide) (by decide) d
  refine ⟨⟨⟨LapPrice.joint s b,a,p,y,bill⟩,?_⟩,no⟩
  rintro _ ⟨u,_,d,_,rfl⟩
  exact no u d

end
end VerifierLift.Signal
