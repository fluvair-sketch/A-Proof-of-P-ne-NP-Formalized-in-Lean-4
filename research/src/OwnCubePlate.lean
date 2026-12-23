import OwnCubeEndpoint

/-! Read the same eight original checks on the same eight retained
archive codes before and after one common pointwise operation.
All off-diagonal entries stay true. Its effect on each diagonal
entry is determined by the physical failure clock. This also
handles multiple changing entries without a parity cancellation
argument. -/
namespace CoastlineQ.Own.Cube.Plate
open Complexity Complexity.CircuitCode
open KnotRoundTrip.Next Feedback.Native
open Port PNP.Replay
open Bundle Context
open Saturation.Drop (Contract)
open FinalWeave.Kernel (Panel)
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {j E l : ℕ} {m : Machines} {q : Process m} {A : TM j} {b : Board E}
    (s : Record q A l b) (e : Corner ↪ Slot E) {ρ : Polynomial ℕ} {f : Rule s.Early}

local notation "o" => Weave.OddCube.origin

def original : Panel := fun i k =>
  decide (demand (Shore.page A l) (s.code (e i)).encode (b.row (e k)))

def result (s : Record q A l b) (e : Corner ↪ Slot E) (f : Rule s.Early) : Panel :=
  let P := Select.packet A l
  fun i k => decide (Pinned.GoodAt P (diagonal P f (s.code (e i))) (b.row (e k)))

theorem before : original s e=Fold.stored b e := by
  have valid : Shore.page A l∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own A l
  funext i k
  apply Bool.eq_iff_iff.mpr
  rw [original,decide_eq_true_iff,(s.correct _).pass valid,Fold.old,ne_eq,b.distinct.eq_iff,e.injective.eq_iff]
  exact ⟨Ne.symm,Ne.symm⟩

theorem event (i : Slot E) : Level.Event A l (s.clock i) (b.row i) (s.code i) :=
  ⟨s.step i,s.correct i,s.wf i⟩

theorem reading (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (i k : Corner) :
    result s e f i k=true ↔ i≠k ∨ Passes (Select.packet A l) f (s.code (e i)) := by
  rw [result,decide_eq_true_iff]
  by_cases yes : Passes (Select.packet A l) f (s.code (e i))
  · exact iff_of_true (yes _) (Or.inr yes)
  have valid : Shore.page A l∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own A l
  rw [or_iff_left yes,←(unaltered law (s.correct (e i)) (s.wf (e i))).mpr yes,
    (s.correct (e i)).pass valid,ne_eq,b.distinct.eq_iff,e.injective.eq_iff]
  exact ⟨Ne.symm,Ne.symm⟩

theorem calendar (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    {h : ℕ} (cut : Level.Cut A l f h) (i k : Corner) :
    result s e f i k=true ↔ i≠k ∨ h≤s.clock (e i)+1 := by
  rw [reading s e law,cut _ _ _ (event s (e i))]

theorem clear (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (none : ∀ i, ¬Passes (Select.packet A l) f (s.code (e i))) :
    result s e f=Fold.stored b e := by
  funext i k
  apply Bool.eq_iff_iff.mpr
  rw [reading s e law,or_iff_left (none i),Fold.old]

theorem column (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    {i : Corner} (on : Passes (Select.packet A l) f (s.code (e i))) :
    (∀ k, result s e f k i=true) ∧ SecondExchange.total K15Code.f (result s e f)≠1 := by
  have all (k) : result s e f k i=true := by
    rw [reading s e law]
    by_cases eq : k=i
    · subst k;exact Or.inr on
    exact Or.inl eq
  refine ⟨all,fun one => ?_⟩
  rw [←BarrierRoundTrip.ThreeBarriers.same_fold,
    LocalNatural.accept_iff SecondExchange.odd_k15] at one
  have test := one i
  rw [show (fun k => result s e f k i)=(fun _ => true) from funext all] at test
  exact Bool.false_ne_true (show false=true from test)

theorem kept_iff (big : 4096≤(Shore.page A l).length)
    (atLast : e o=s.last) (law : Reliable (Select.packet A l) (Shore.page A l).length f) :
    result s e f=Fold.stored b e ↔ ¬Passes (Select.packet A l) f s.finalCode := by
  constructor
  · intro same success
    have atO : Passes (Select.packet A l) f (s.code (e o)) := by rw [atLast];exact success
    exact (column s e law atO).2 (same ▸ Fold.initial b e)
  intro notLast
  apply clear s e law
  intro i hit
  have le : s.clock (e i)≤s.clock s.last := by
    by_cases last : e i=s.last
    · rw [last]
    exact (s.latest _ last).le
  exact notLast (Level.rises big law (event s _) (event s s.last) le hit)

theorem exit_iff (own : Shore.real A l) (big : 4096≤(Shore.page A l).length)
    (atLast : e o=s.last) (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (contract : Contract ρ) :
    (SecondExchange.total K15Code.f (result s e f)=1 ↔ result s e f = original s e) ∧
    (result s e f = original s e ↔
      SameWord (Shore.page A l) ρ (Select.packet A l) f s.finalCode) := by
  have value := before s e
  rw [value]
  have stable := kept_iff s e big atLast law
  refine ⟨⟨fun unit => stable.mpr ?_,fun eq => eq ▸ Fold.initial b e⟩,
    stable.trans (word_iff own contract (s.correct s.last)).symm⟩
  intro all
  have hit : Passes (Select.packet A l) f (s.code (e o)) := by rw [atLast];exact all
  exact (column s e law hit).2 unit

end
end CoastlineQ.Own.Cube.Plate
#print axioms CoastlineQ.Own.Cube.Plate.before
#print axioms CoastlineQ.Own.Cube.Plate.reading
#print axioms CoastlineQ.Own.Cube.Plate.exit_iff
