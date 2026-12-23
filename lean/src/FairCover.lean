import OneStream

/-! # The finite level hypotheses of OneStream can actually be met

There need not be an effective bound on the first occupied order of a
window. We prove existence of finite menus and row sets here. The paper
and stream.py give a different effective enumeration of clocked codes,
where empty windows are deliberately not waited on.
-/
namespace FairCover
open CheckedMenu NoRepair WholeFiber OnePoint LivePairs OneStream
open scoped Classical
noncomputable section

def represent (A : Complexity.Language) :=
  if e : ∃ f : Program, domain f=A then e.choose else fallback

def menus (k : ℕ) := (Palette.menu k).toFinset.image represent

theorem cofinality : cofinal menus := by
  have atLevel (f : Program) : ∃ k, ∀ m ≥ k, ∃ b ∈ menus m, domain b=domain f := by
    obtain ⟨k,can⟩ := (FixedTests.test_iff _).mp (poly f)
    refine ⟨k,fun m le => ?_⟩
    obtain ⟨d,ok⟩ := can.mono le
    have eq : domain f=Palette.test m d := by
      ext w
      change w ∈ domain f ↔ d (PNP.TriangleSimulation.signature m w)=true
      rw [ok,decide_eq_true_eq]
    have h : ∃ b, domain b=domain f := ⟨f,rfl⟩
    refine ⟨represent (domain f),Finset.mem_image.mpr ⟨domain f,
      List.mem_toFinset.mpr (eq.symm ▸ Palette.covers m d),rfl⟩,?_⟩
    rw [represent,dite_eq_left h];exact h.choose_spec
  choose k found using atLevel
  intro s
  refine ⟨s.sup k,fun m le q none f hf => ?_⟩
  obtain ⟨b,mem,eq⟩ := found f m ((Finset.le_sup (f:=k) hf).trans le)
  intro goodF
  apply none _ mem
  rw [← agrees,eq,agrees];exact goodF

def eligible (D : Set Query) (n : ℕ) (a : Fin (n+1) × Fin (n+1) × Fin (n+1)) (r : Row) :=
  r ∈ marks D (menus n) ∧ window r a.1.val a.2.1.val a.2.2.val

def pick (D : Set Query) (n : ℕ) (a : Fin (n+1) × Fin (n+1) × Fin (n+1)) : Row :=
  if e : ∃ r, eligible D n a r then e.choose else (([],[]),[])

def events (D : Set Query) (n : ℕ) := Set.range (pick D n) ∩ marks D (menus n)

theorem small (D : Set Query) (n : ℕ) : (events D n).Finite :=
  (Set.finite_range (pick D n)).subset Set.inter_subset_left

theorem exists_fair (D : Set Query) : Fair D menus (events D) := by
  refine ⟨cofinality,fun _ => Set.inter_subset_right,?_⟩
  intro n k i j le a b h
  let idx : Fin (n+1) × Fin (n+1) × Fin (n+1) :=
    (⟨k,by omega⟩,⟨i,by omega⟩,⟨j,by omega⟩)
  have live : ∃ r, eligible D n idx r := h
  have yesRow : eligible D n idx (pick D n idx) := by rw [pick,dite_eq_left live];exact live.choose_spec
  exact ⟨_,⟨⟨idx,rfl⟩,yesRow.1⟩,yesRow.2⟩

theorem exact_set (D : Set Query) (z y : Point) :
    accum (events D) z y ↔ hard D z ∧ y ∈ fiber D z :=
  all_at_once (exists_fair D) _ _

theorem amounts (D : Set Query) :
    (∀ n, (tailSet (events D) n).Nonempty) ↔ ∀ f, ∃ q ∈ D, yes q ∧ ¬good f q :=
  unbounded (exists_fair D)
end
end FairCover
