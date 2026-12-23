import FWWeftBack

/-! Exact quantifier test after imposing *all* earlier checks.
    Is there one answer for all individually feasible extra requirements?
    If not, the distinction has witnesses with the same earlier tests
    and two one-row continuations of the same width. -/
namespace FinalWeave.WeftOutside
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own.Cube (forcedSet)
open CoastlineQ.Own.Cube.Bundle (Trail)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open Feedback.Native (agrees demand)
open scoped Classical
noncomputable section
variable {p c r : Bits} {F H : Bits → Bits} {t : ℕ} {T : Finset Bits} {A : List Bits}

def outside (p : Bits) (T : Finset Bits) (j : Bits) := j.length=Shore.width p ∧ j∉T

def fits (p : Bits) (A : List Bits) (D : Finset Bits) (c : Bits) :=
  agrees p c A ∧ ∀ j∈D, demand p c j

def possible (p : Bits) (A : List Bits) (r : Bits) :=
  ∃ c, agrees p c A ∧ demand p c r

def common (p : Bits) (A : List Bits) (T : Finset Bits) :=
  ∃ c, agrees p c A ∧ ∀ r, outside p T r → possible p A r → demand p c r

def fork (p : Bits) (A : List Bits) (T : Finset Bits) :=
  ∃ (D : Finset Bits), (∀ u∈D, outside p T u) ∧ ∃ i, outside p T i ∧ ∃ j, outside p T j ∧
    i≠j ∧ i∉D ∧ j∉D ∧ (∃ c, fits p A D c ∧ demand p c i) ∧
    (∃ c, fits p A D c ∧ demand p c j) ∧
    ¬∃ c, fits p A D c ∧ demand p c i ∧ demand p c j

theorem distinct (split : fork p A T) : ¬common p A T := by
  obtain ⟨D,sub,i,hi,j,hj,_,_,_,⟨x,hx,u⟩,⟨y,hy,v⟩,conflict⟩ := split
  rintro ⟨c,ok,all⟩
  exact conflict ⟨c,⟨ok,fun r h => all r (sub r h) ⟨x,hx.1,hx.2 _ h⟩⟩,
    all _ hi ⟨x,hx.1,u⟩,all _ hj ⟨y,hy.1,v⟩⟩

/-- The first branch can use the prescribed maximal code itself. -/
theorem at_row (a : Trail.Final F H p (t+1) T)
    (top : LastStep.maximal p c) (keep : agrees p c (log F H p t).tests)
    (hr : outside p T r) (ok : possible p (log F H p t).tests r)
    (miss : ¬demand p c r) :
    let A := (log F H p t).tests
    ∃ (D : Finset Bits), (∀ u∈D, outside p T u) ∧ ∃ i, outside p T i ∧ i≠r ∧ i∉D ∧ r∉D ∧ fits p A D c ∧ demand p c i ∧
      (∃ d, fits p A D d ∧ demand p d r) ∧
      ¬∃ d, fits p A D d ∧ demand p d i ∧ demand p d r := by
  intro A
  obtain ⟨U,mark⟩ := FinalWeave.Cube.pool (Shore.width p)
  let B := U.filter (fun j => j∉T ∧ demand p c j)
  have belongs (j) (m : j∈B) : outside p T j ∧ demand p c j := by
    obtain ⟨inU,no,yes⟩ := Finset.mem_filter.mp m
    exact ⟨⟨(mark j).mp inU,no⟩,yes⟩
  let conflict (D : Finset Bits) := ¬∃ d, fits p A D d ∧ demand p d r
  have whole : conflict B := by
    rintro ⟨d,good,pass⟩
    have all (j : Bits) (w : j.length=Shore.width p) (yes : demand p c j) : demand p d j := by
      by_cases onT : j∈T
      · by_contra bad
        exact ((LastStep.held a keep).2.2 _ onT).mpr
          (((LastStep.held a good.1).2.2 _ onT).mp bad) yes
      exact good.2 j (Finset.mem_filter.mpr ⟨(mark j).mpr w,onT,yes⟩)
    exact miss (top.2 d good.1.1 all r hr.1 pass)
  obtain ⟨S,h,best⟩ := Finset.exists_min_image (B.powerset.filter conflict) Finset.card
    ⟨B,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _),whole⟩⟩
  obtain ⟨le,blocked⟩ := Finset.mem_filter.mp h
  have sub := Finset.mem_powerset.mp le
  have live : S.Nonempty := by
    by_contra empty
    obtain ⟨d,yes,v⟩ := ok
    exact blocked ⟨d,⟨yes,fun j hj => (empty ⟨j,hj⟩).elim⟩,v⟩
  obtain ⟨i,hi⟩ := live
  let D := S.erase i
  have inc : D ⊆ B := (Finset.erase_subset _ _).trans sub
  have can : ∃ d, fits p A D d ∧ demand p d r := by
    by_contra no
    exact (Finset.card_erase_lt_of_mem hi).not_ge
      (best D (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr inc,no⟩))
  have onB (j) (m : j∈B) : demand p c j := (belongs _ m).2
  have off : r∉B := fun m => miss (onB _ m)
  refine ⟨D,fun _ m => (belongs _ (inc m)).1,i,(belongs _ (sub hi)).1,
    fun e => off (e ▸ sub hi),fun hm => (Finset.mem_erase.mp hm).1 rfl,fun m => off (inc m),
    ⟨keep,fun j h => onB _ (inc h)⟩,onB _ (sub hi),can,?_⟩
  rintro ⟨d,good,pi,pr⟩
  refine blocked ⟨d,⟨good.1,fun j h => ?_⟩,pr⟩
  by_cases e : j=i
  · exact e.symm ▸ pi
  exact good.2 _ (Finset.mem_erase.mpr ⟨e,h⟩)

theorem exact (a : Trail.Final F H p (t+1) T)
    (top : LastStep.maximal p c) (keep : agrees p c (log F H p t).tests) :
    let A := (log F H p t).tests
    (fork p A T ↔ ¬common p A T) ∧
    (fork p A T ↔ ∃ r, outside p T r ∧ possible p A r ∧ ¬demand p c r) := by
  intro A
  have miss (no : ¬common p A T) : ∃ r, outside p T r ∧ possible p A r ∧ ¬demand p c r := by
    by_contra! all
    exact no ⟨c,keep,all⟩
  have make : (∃ r, outside p T r ∧ possible p A r ∧ ¬demand p c r) → fork p A T := by
    rintro ⟨r,hr,ok,bad⟩
    obtain ⟨D,sub,i,hi,ne,ni,nr,yes,hit,other,never⟩ := at_row a top keep hr ok bad
    exact ⟨D,sub,i,hi,r,hr,ne,ni,nr,⟨c,yes,hit⟩,other,never⟩
  exact ⟨⟨distinct,make ∘ miss⟩,⟨miss ∘ distinct,make⟩⟩

theorem terminal (a : Trail.Final F H p (t+1) T)
    (free : failure F H p t∉forcedSet p) :
    let A := (log F H p t).tests
    (fork p A T ↔ ¬common p A T) ∧
    (¬fork p A T → ∃ r, outside p T r ∧ ∀ c, agrees p c A → ¬demand p c r) := by
  intro A
  obtain ⟨c,top,keep,_⟩ := LastStep.no_escape a
  obtain ⟨eq,change⟩ := exact a top keep
  refine ⟨eq,fun no => ?_⟩
  obtain ⟨_,_,U,core,_,r,inside,off,miss⟩ := LastStep.two_faults a free keep
  have hr : outside p T r := ⟨core.typed _ inside,off⟩
  exact ⟨r,hr,fun d h hit => no (change.mpr ⟨r,hr,⟨d,h,hit⟩,miss⟩)⟩

end
end FinalWeave.WeftOutside
#print axioms FinalWeave.WeftOutside.at_row
#print axioms FinalWeave.WeftOutside.exact
#print axioms FinalWeave.WeftOutside.terminal
