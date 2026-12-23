import CubeKStack
import OwnCubeKernel

/-! Compare the two K15 folds on the same native row and the same
candidate. The reference column is the existing 001 of KernelNormal.
The fixed XOR offset comes from the two predicates at that cell. -/
namespace KnotRoundTrip.Next.Saturation.Drop.Ports
open Complexity Weave.OddCube BarrierRoundTrip
open FinalWeave.Kernel Feedback.Native CoastlineQ.Own.Port PNP.Replay
open scoped Classical
noncomputable section
abbrev pivot := KernelNormal.extra
abbrev prior {E : ℕ} (b : Board E) := CoastlineQ.Own.Cube.Fold.stored b

variable {E : ℕ} (b : Board E) (e : Corner ↪ Slot E)
variable {q : Polynomial ℕ} {c y : W} {R : W → W}

def mixed (z : W) (i : Corner) := if i=pivot then z else (b.codes (e i)).encode
def test (u : W) (j : Corner) := if j=pivot then u else b.row (e j)
def native (z u : W) : Panel := fun i j => decide (demand b.page (mixed b e z i) (test b e u j))

def anchored (z : W) := ∀ j : Corner, j≠pivot → demand b.page z (b.row (e j))
def separate (u : W) := ∀ i : Corner, i≠pivot → u≠b.row (e i)

def standard (on : Bool) : Panel := fun i j =>
  decide (i≠j ∨ (i=pivot ∧ on=true))

theorem actual (left : anchored b e c) (right : separate b e y) :
    native b e c y=standard (decide (demand b.page c y)) := by
  funext i j
  rw [Bool.eq_iff_iff,native,standard,decide_eq_true_iff,decide_eq_true_iff]
  by_cases a : i=pivot
  · subst i
    by_cases d : j=pivot
    · subst j
      simp only [mixed,test,ite_true,ne_eq,not_true_eq_false,true_and,false_or,decide_eq_true_iff]
    rw [mixed,test,ite_eq_left rfl,ite_eq_right d]
    exact iff_of_true (left j d) (Or.inl (Ne.symm d))
  rw [mixed,ite_eq_right a,FinalWeave.Cube.cell,test]
  by_cases d : j=pivot
  · subst j
    rw [ite_eq_left rfl]
    exact iff_of_true (right i a) (Or.inl a)
  rw [ite_eq_right d]
  simp only [ne_eq,b.distinct.eq_iff,e.injective.eq_iff,a,false_and,or_false]
  exact ⟨Ne.symm,Ne.symm⟩

theorem original_words : output (standard false)=1 ∧ output (standard true)=0xd93 := by
  constructor <;> rfl

theorem separate_bad (left : anchored b e c) (bad : ¬demand b.page c y) : separate b e y :=
  fun i hi eq => bad (eq.symm ▸ left i hi)

theorem contrast (left : anchored b e c) (right : separate b e y) :
    (output (native b e c y)=1 ↔ ¬demand b.page c y) ∧
    (output (physical b.page c y)=1 ↔ demand b.page c y) ∧
    (output (native b e c y) ^^^ output (physical b.page c y))=0xd92 := by
  rw [actual b e left right,physical]
  by_cases t : demand b.page c y
  · rw [decide_eq_true t,decide_eq_false (not_not.mpr t),original_words.2,words.1]
    simp only [t,not_true_eq_false]
    decide
  rw [decide_eq_false t,decide_eq_true t,original_words.1,words.2]
  simp only [t,not_false_eq_true]
  decide

theorem complementary (h : Contract q) (a : Crossing.contest R)
    (no : b.page∉Shore.Q) (l : c.length≤b.page.length^3)
    (left : anchored b e c) :
    let r := defend R b.page c
    native b e c r=prior b e ∧ output (native b e c r)=1 ∧
    folded q b.page c=physical b.page c r ∧ output (folded q b.page c)=0xd93 ∧
    native b e c r≠folded q b.page c := by
  let r := defend R b.page c
  have bad : ¬demand b.page c r :=
    ((a b.page b.valid c).mp (fun g => no ((Shore.original _).mpr ⟨b.valid,c,l,g⟩))).2
  have g : native b e c r=standard false := by
    rw [actual b e left (separate_bad b e left bad),decide_eq_false bad]
  have eq : standard false=prior b e := by
    funext i j
    rw [Bool.eq_iff_iff,standard,decide_eq_true_iff,prior,CoastlineQ.Own.Cube.Fold.old]
    simp
  have hit := (congrArg output g).trans original_words.1
  have neg := on_bad h no l
  exact ⟨g.trans eq,hit,project_row h a _ _,(congrArg output neg).trans words.2,
    fun ne => nonunit (ne.trans neg ▸ hit)⟩

end
end KnotRoundTrip.Next.Saturation.Drop.Ports
