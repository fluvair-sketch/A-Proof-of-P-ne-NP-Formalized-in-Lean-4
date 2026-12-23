import WholeFiber
import CarryRoot

/-! # Local passage from a search obstruction to a decision conflict

The `same` tests are computed after packing the complete starting query
with the current prefix. Both forks come from the same finite source, and
the distinguishers may read the root jointly with the new prefix.
-/
namespace AnchoredFork
open CheckedMenu CarryRoot NoRepair LivePairs OnePoint LiveFork FixedTests
open scoped Classical
noncomputable section
abbrev Prefix := List Bool

def arm (q : Query) (p : Prefix) (b : Bool) :=
  q.2 <+: p ∧ Forced (q.1,p) b

def conflict (q : Query) (k : ℕ) := ∃ u v,
    arm q u false ∧ arm q v true ∧ view k (node q u) = view k (node q v)

def suite (k : ℕ) : Finset Program :=
  (Palette.menu k).attach.toFinset.image (fun a => CarryRoot.solver a.1 (Palette.legal k _ a.2))

theorem includes (k : ℕ) (d : Palette.Table) :
    CarryRoot.solver (Palette.test k d) (Palette.testP k d) ∈ suite k := by
  let t : {H // H ∈ Palette.menu k} := ⟨_,Palette.covers k d⟩
  exact Finset.mem_image.mpr ⟨t,List.mem_toFinset.mpr (List.mem_attach _ _),rfl⟩

/-- If a single level separates the arms *below this root*, one table
from the fixed finite suite solves the root. The argument does not compute
that table from the root for free. -/
theorem create (q : Query) (k : ℕ) (h : yes q) (no : miss (suite k) q) : conflict q k := by
  by_contra apart
  let d : Palette.Table := fun c => decide (∃ p, arm q p true ∧ view k (node q p)=c)
  apply no _ (includes k d)
  apply CarryRoot.wins _ _ q h
  intro p pre b required
  change decide (∃ u, arm q u true ∧ view k (node q u)=view k (node q p))=true ↔ b=true
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨u,forced,e⟩
    cases b
    · exact (apart ⟨p,u,⟨pre,required⟩,forced,e.symm⟩).elim
    · rfl
  · rintro rfl;exact ⟨p,⟨pre,required⟩,rfl⟩

/-- One full, finite observation of the *repacked* record suffices for
the ordinary trial at either child. This is not a marginal inference. -/
theorem down (b : Bool) (k : ℕ) : ∃ m, ∀ q r : Query, ∀ p v : Prefix,
    view m (node q p) = view m (node r v) →
    view k (child (q.1,p) b) = view k (child (r.1,v) b) := by
  let f := fun z => direct z ++ [b]
  have fp : f ∈ Complexity.FP := Complexity.Cobham.appendFn_mem_FP direct_fp (Complexity.constFn_mem_FP [b])
  obtain ⟨m,use⟩ := FixedTests.modulus fp k
  refine ⟨m,fun q r p v same => ?_⟩
  have e (x : Query) (y : Prefix) : packed (child (x.1,y) b) = f (packed (node x y)) := by
    unfold f;rw [recover];exact (List.append_assoc _ _ _).symm
  change PNP.TriangleSimulation.signature k (packed (child (q.1,p) b)) =
    PNP.TriangleSimulation.signature k (packed (child (r.1,v) b))
  rw [e,e];exact use _ _ same

theorem nearby {D : Set Query} {z : Point} (hardZ : hard D z)
    (s : Finset Program) (k j : ℕ) : ∃ q ∈ D,
    yes q ∧ miss s q ∧ Orbit.Close j q z ∧ conflict q k := by
  obtain ⟨q,inD,ok,bad,near⟩ := NoRepair.nearby hardZ (s ∪ suite k) j
  exact ⟨q,inD,ok,fun a h => bad a (Finset.mem_union_left _ h),near,
    create q k ok (fun a h => bad a (Finset.mem_union_right _ h))⟩
end
end AnchoredFork
