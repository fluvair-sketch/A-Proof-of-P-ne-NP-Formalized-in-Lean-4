import MeetResidual
import CaseIV

/-! # Back to the actual prefix solver

A single old attempt is still a program on the packed public query only.
The two-stage check is performed on its actual output by the proof, not
promised as a task that the solver must itself execute. The two sides of
a marked public comparison may use any reports; the only requirement for
forcing one actual miss is absorption of its verified success bit there.
-/
namespace OriginalReturn
open LivePairs CheckedMenu FullExterior Filter MeetResidual FixedTests
open scoped Classical
noncomputable section

/-- The verifier of the pre-existing query. -/
def check (q : Query) (z : Word) : Bool := decide (Follow.Ext q z)

def compatible (q : Query) (z : Word) := ready check q z

theorem exactly (q : Query) (z : Word) : compatible q z ↔ Follow.Ext q z := by
  rw [compatible,per_candidate,check,decide_eq_true_eq]

theorem actual (f : Program) (q : Query) (z : Word) :
    compatible q z ∧ ¬ compatible q (f.val (packed q)) ↔ CaseIV.counter f q z := by
  rw [exactly,exactly];rfl

theorem meter (f : Program) (q : Query) (z : Word) (x : SelfClock.Four) :
    compatible q z ∧ ¬ compatible q (f.val (packed q)) ↔ EightWitness.mark {f} q z x := by
  rw [actual,CaseIV.reverse_bit]

def signedTruth (q : Query) := signed (decide (yes q))
def signedHit (f : Program) (q : Query) := signed (decide (good f q))

theorem signed_iff (f : Program) (q : Query) :
    signedHit f q - signedTruth q = 1 ↔ ∃ z, CaseIV.counter f q z := by
  have safe : decide (good f q)=true → decide (yes q)=true := by
    intro t;exact decide_eq_true (sound f q (of_decide_eq_true t))
  rw [signedHit,signedTruth,MeetResidual.gap _ _ safe,← CaseIV.singleton]
  by_cases l : yes q <;> by_cases a : good f q <;> simp [CaseIV.residual,miss,bit,l,a]

/-- The negative end kills a particular success flag *only if* that
flag agrees across the two actual endpoints. A true witness remains. -/
theorem absorbed {p n : Query} {w : Word} (f : Program) (live : Follow.Ext p w)
    (dead : ¬yes n) (agreesAt : good f p ↔ good f n) :
    CaseIV.counter f p w ∧ ∀ x, EightWitness.mark {f} p w x := by
  have lost : CaseIV.counter f p w := ⟨live,fun e => dead (sound f n (agreesAt.mp e))⟩
  exact ⟨lost,fun x => (CaseIV.reverse_bit _ _ _ x).mp lost⟩

/-- For every finite menu, if the old menu fails at the positive root,
then any other verified program solving all of its residuals can be merged
with the menu. The endpoint below is the *same* as Case IV, not a new
claim of the existence of an opposed pair. -/
theorem endpoint : (∃ u v, opposed u v) ↔
    ∀ f : Program, ∃ q, signedHit f q - signedTruth q = 1 := by
  rw [← DefectStream.opposite,CaseIV.missing]
  simp_rw [signed_iff]
end
end OriginalReturn
#check OriginalReturn.meter
#check OriginalReturn.absorbed
#check OriginalReturn.endpoint
#print axioms OriginalReturn.exactly
#print axioms OriginalReturn.actual
#print axioms OriginalReturn.meter
#print axioms OriginalReturn.absorbed
#print axioms OriginalReturn.signed_iff
#print axioms OriginalReturn.endpoint
