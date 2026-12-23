import JointRenewal

/-! # The second loom: finite joint reports on moving real boards

The integral dual suffices for Boolean truth. A direction invisible to
all decoders must contain a mixed cell in its own board, and a difference
of two rows suffices. No fixed finite board survives all P tests.
-/
namespace ObservationAxis
open LivePairs CheckedMenu FixedTests Filter
open scoped Classical
noncomputable section

def truth (q : Query) : Int := if yes q then 1 else 0

def mixed {I : Type} (B : Set Query) (r : Query → I) :=
  ∃ x ∈ B, ∃ y ∈ B, yes x ∧ ¬yes y ∧ r x=r y

def direction {I : Type} (B : Set Query) (r : Query → I) :=
  ∃ (s : Finset Query) (w : Query → Int), (∀ q ∈ s, q ∈ B) ∧
  (∀ d : I → Int, ∑ q ∈ s, w q * d (r q) = 0) ∧
  ∑ q ∈ s, w q * truth q = 1

theorem dual {I : Type} (B : Set Query) (r : Query → I) : direction B r ↔ mixed B r := by
  constructor
  · rintro ⟨s,w,inside,zero,unit⟩
    by_contra none
    let d := fun i : I => if ∃ q ∈ B, yes q ∧ r q=i then (1:Int) else 0
    have eq (q) (hq : q ∈ s) : d (r q)=truth q := by
      have key : (∃ a ∈ B, yes a ∧ r a=r q) ↔ yes q := by
        constructor
        · rintro ⟨a,inA,ok,e⟩;by_contra bad;exact none ⟨a,inA,q,inside _ hq,ok,bad,e⟩
        · exact fun h => ⟨q,inside _ hq,h,rfl⟩
      simp only [d,key,truth]
    have clash : (0:Int)=1 := (zero d).symm.trans ((Finset.sum_congr rfl
      (fun q hq => congrArg (fun a : Int => w q*a) (eq q hq))).trans unit)
    contradiction
  · rintro ⟨x,hx,y,hy,a,b,e⟩
    have ne : x≠y := fun z => b (z ▸ a)
    refine ⟨{x,y},fun q => if q=x then 1 else -1,?_,?_,?_⟩
    · intro q h;rcases (by simpa using h : q=x ∨ q=y) with rfl|rfl <;> assumption
    · intro d;simp [ne,Ne.symm ne,e]
    · simp [truth,ne,a,b]

theorem refine_only {I J : Type} {B : Set Query} {r : Query → I} {t : Query → J}
    (fine : ∀ x ∈ B, ∀ y ∈ B, t x=t y → r x=r y) : direction B t → direction B r := by
  rw [dual,dual];rintro ⟨x,hx,y,hy,a,b,e⟩;exact ⟨x,hx,y,hy,a,b,fine x hx y hy e⟩

theorem every_old_board (B : Finset Query) : ∃ n, ∀ k ≥ n, ¬ direction (↑B) (view k) := by
  obtain ⟨n,iso⟩ := FiniteSplit.isolate_finset B
  refine ⟨n,fun k le d => ?_⟩
  obtain ⟨x,hx,y,_,a,b,e⟩ := (dual _ _).mp d
  exact b ((iso x hx y (lower le e.symm)).symm ▸ a)

/-- This is *not* the intersection of the finite-board kernels. -/
theorem exchange : (∀ k, direction Set.univ (view k)) ↔ ∃ u v, FullExterior.opposed u v := by
  rw [← DefectStream.opposite,LivePairs.levels]
  apply forall_congr';intro k;rw [dual]
  constructor
  · rintro ⟨x,_,y,_,a,b,e⟩;exact ⟨(x,y),⟨a,b⟩,e⟩
  · rintro ⟨p,⟨a,b⟩,e⟩;exact ⟨p.1,trivial,p.2,trivial,a,b,e⟩

/-- Each delivered repair family supplies a new observable. -/
theorem receipt (S : Finset Program) : ∃ l, ∀ k ≥ l, ∀ p : LivePairs.Pair,
    opp p → LivePairs.same k p → miss S p.1 := by
  choose m test using CheckedMenu.level
  refine ⟨S.sup m,fun k ge p pair eq f hf solved => pair.2 (sound f p.2 ?_)⟩
  have le : m f ≤ k := (Finset.le_sup (f:=m) hf).trans ge
  exact (test f _ _ ((OnePoint.entry_eq _ _ _).mpr (lower le eq))).mp solved

theorem no_fixed_finite_winner :
    ¬ ∃ B : Finset Query, ∀ k, direction (↑B) (view k) := by
  rintro ⟨B,all⟩;obtain ⟨n,stop⟩ := every_old_board B;exact stop _ le_rfl (all n)
end
end ObservationAxis
