import OracleCommon

/-! A relative limitation of solver-based arguments. The old
alphabet of questions is given the strongest possible treatment:
a common program for every ordinary NP language can be selected
even before the varying oracle is chosen. No oracle here is
assumed to be an ordinary polynomial-time language. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open BarrierRoundTrip.Relative (W fast)
open scoped Classical
noncomputable section
open Spot.Ordered (obstruction shrinks)
open Spot.Ordered.Screen (prescribed)

def entire (U : BooleanOracle) := ∀ L∈NP, ∃ f, publicProgram U L f

theorem common_all (U : BooleanOracle) : entire (build U) :=
  fun _ h => availability U (plain _ h)

/-- No continuous convergence test even where all these records
and the whole initial window are fixed. -/
theorem cannot_decide {U T : BooleanOracle} (m : ℕ) (p : exposes U T)
    (F : ℕ → BooleanOracle → Bool) (c : ∀ n, ContinuousOn (F n) (extendsAt U T m)) :
    ¬learns (extendsAt U T m) Classes F ∧
    ¬learns (extendsAt U T m) (fun A => probe A∈det A) F := by
  let s := seed m p
  have mem (a) : limit s a∈extendsAt U T m := limit_in m p a
  exact ⟨finite_obstruction ⟨_,limit_cont s,mem,fun a => (classification s a).1⟩ F c,
    finite_obstruction ⟨_,limit_cont s,mem,fun a => (classification s a).2.1⟩ F c⟩

def middle (C : BooleanOracle) (f g : W → W) :=
  SameTask C f g ∧ ∀ A, exposes C A →
    generate A f=Elevator.Middle.compress ∧ obstruction∈det A ∧
    ∀ w : W, 8≤w.length →
      let z := Spot.Free.board w
      A (g z)=true ∧ ¬shrinks false z ∧ shrinks true z ∧
      prescribed w (Spot.Ordered.site z 0)

theorem integrated (U : BooleanOracle) :
    ∃ C f g, exposes U C ∧ entire C ∧ middle C f g ∧
      ∀ m : ℕ, ∀ T, exposes C T → ∃ Q : Stream → BooleanOracle,
        Continuous Q ∧ causal Q ∧
        (∀ a, Q a∈extendsAt C T m) ∧
        (∀ a b, BoardAgreement (Q a) (Q b) f g) ∧
        (∀ a, Classes (Q a) ↔ finiteOn a) ∧
        (∀ a, probe (Q a)∈det (Q a) ↔ finiteOn a) ∧
        (∀ a, ¬finiteOn a → ∀ j r, ∃ n>r, misses j n (Q a)) ∧
        (∀ F, (∀ n, localRead (extendsAt C T m) (F n)) →
          ¬learns (extendsAt C T m) Classes F) := by
  let C := build U
  obtain ⟨f,g,h⟩ := source U
  have r : middle C f g := by
    refine ⟨h,fun A p => ?_⟩
    have t := obstruction_contrast (h.copy A A p p)
    refine ⟨h.board A p,t.1,fun w l => ?_⟩
    obtain ⟨k,_,v,y⟩ := t.2.2.2 w
    obtain ⟨a,b,_,e,_⟩ := Spot.Ordered.Screen.listed_axes (w:=w) (by omega)
    exact ⟨k,v,y,(Spot.Ordered.Screen.exhibit a b e).1⟩
  refine ⟨C,f,g,public_read _,common_all U,r,fun m T p => ?_⟩
  let s := seed m p
  refine ⟨limit s,limit_cont _,fun _ _ _ => control s,limit_in m p,
    fun a b => h.copy _ _ (inherits s a) (inherits s b),
    fun a => (classification s a).1,fun a => (classification s a).2.1,
    errors s,fun F c => (local_failure m p F c).1⟩

theorem relative_only (U : BooleanOracle) :
    (∃ C A B, Worlds U C A B) ∧
    (Elevator.Middle.compress∈FP ↔ P=NP) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ obstruction∉P) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ P≠NP) :=
  ⟨worlds _,Elevator.Middle.exact_cost,Spot.Ordered.complete_problem.2.2,
    Positive.Lap.r1_strength⟩

end
end KnotRoundTrip.Next.OracleControl
