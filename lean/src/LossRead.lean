import CommonSource

/-! # An actual first loss supplies the eight new records

Observation of the old receipt is part of the pre-action color. The
late receipt at a marked sole slot has that slot's label. No relation
between the private witnesses of *different* rows is assumed.
-/
namespace LossRead
open Weave.OddCube Weave.Cauchy Weave.SharedFaces LossPalette FreshKernel
open scoped Classical
noncomputable section
variable {C X : Type}

theorem change_all (R : Run C Corner X) (fails : ∀ d, ¬ R.wins d)
    (old newR : X → Option Corner) (decoder : C → Option Corner)
    (visible : ∀ a, old a=decoder (R.showNode a).color)
    (lock : ∀ a v, old a=some v → newR a=some v)
    (finalAt : ∀ a v, sole (R.showNode a) v → newR a=some v) :
    ∃ (c : C) (a : Corner → X), Function.Injective a ∧
      (∀ i, (R.showNode (a i)).color=c ∧ sole (R.showNode (a i)) i ∧
        old (a i)=none ∧ newR (a i)=some i) ∧
      ∀ f, Odd f → receipt f old newR (all8.map a)=1 := by
  obtain ⟨c,all⟩ := spectrum R fails
  choose d t hit using all
  let a := fun i => R.trace (d i) (t i)
  have name (i) : (R.showNode (a i)).color=c := (hit i).2.1
  have soleAt (i) : sole (R.showNode (a i)) i := (hit i).2.2.2
  have late (i) : newR (a i)=some i := finalAt _ _ (soleAt i)
  have inj : Function.Injective a := by
    intro i j e;exact Option.some.inj ((late i).symm.trans ((congrArg newR e).trans (late j)))
  have absent : decoder c=none := by
    cases e : decoder c with
    | none => rfl
    | some v =>
      have eq (i) : i=v := Option.some.inj ((late i).symm.trans
        (lock (a i) v (by rw [visible,name,e])))
      have no : (false,false,false)≠(true,false,false) := by decide
      exact (no ((eq _).trans (eq _).symm)).elim
  have early (i) : old (a i)=none := by rw [visible,name,absent]
  refine ⟨c,a,inj,fun i => ⟨name i,soleAt i,early i,late i⟩,?_⟩
  intro f odd
  have rows (l : List Corner) : (l.map a).filterMap (newLabel old newR)=l := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      have h : newLabel old newR (a i)=some i := by simp [newLabel,early,late]
      rw [List.map_cons,List.filterMap_cons,h];simp [ih]
  unfold receipt;rw [rows]
  exact (scan_eq_one_iff_perm odd rfl).mpr (List.Perm.refl _)
end
end LossRead
