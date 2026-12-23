import OwnCubeOriginClasses

/-! One square of WORK/WORK pairs, plus the actual WORK/OUT
head pair at time zero. The latter is visibly different at its
second tape tag. All codes are on the same original page. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

variable {k t : ℕ} (A : TM k) (x : Qualified A)
abbrev Family (t : ℕ) := Option (Index t)

def first : Addr := Slice.heads (viewMeta (packet A x).cfg)

def location (a : Family t) : Addr := Option.elim a (first A x) cell

theorem first_distinct : distinctB (first A x)=true := by
  rw [distinctB_correct]
  intro i j same
  fin_cases i <;> fin_cases j <;> first | rfl | cases same

theorem different (t : ℕ) : Function.Injective (location A x (t:=t)) := by
  rintro (_|a) (_|b) eq
  · rfl
  · have e := congrFun eq 1
    cases e
  · have e := congrFun eq 1
    cases e
  exact congrArg some (cell_injective t eq)

theorem well (a : Family t) : distinctB (location A x a)=true := by
  cases a with
  | none => exact first_distinct A x
  | some h => exact injective h.1.val (t+h.2.val) (by omega)

theorem count (t : ℕ) : Fintype.card (Family t)=t^2+1 := by
  rw [Fintype.card_option,slots]

theorem combined (active : A.qstart≠A.qhalt) :
    ∃ K N, 0<K ∧ ∀ x : Qualified A, N≤length A x →
    ∃ (t : ℕ) (C : Family t → RawCircuit), 2≤t ∧ (length A x)^3≤K*t^2 ∧
      (∀ i, Class A x (location A x i) (C i)) ∧
      Classes (Shore.page A x.val) (fun i => (C i).encode) := by
  obtain ⟨K,N,pos,world⟩ := available A active
  refine ⟨K,N,pos,fun x wide => ?_⟩
  obtain ⟨t,big,cap,⟨f,path⟩,paid⟩ := world x wide
  have get (i : Family t) : ∃ C, Class A x (location A x i) C := by
    cases i with
    | none => exact to_start A x (paid 0 (Nat.zero_le _)) .zero
    | some a => exact square A x big path paid a
  choose C all using get
  exact ⟨t,C,big,cap,all,assemble (different A x t) (well A x) all⟩

variable {I : Type} [Fintype I] {g : I → Bits} {p : Bits} {T : Finset Bits}

def Selected (p : Bits) (g : I → Bits) (T : Finset Bits) (label : I → Bits) :=
  Function.Injective label ∧ ∀ i, (T∩misses p (g i))={label i}

omit [Fintype I] in
theorem Classes.select (h : Classes p g) (core : Core p T) : ∃ label, Selected p g T label := by
  choose name inside using fun i => (h.point core i).exists
  refine ⟨name,fun i j eq => Classical.byContradiction fun ne =>
    Finset.disjoint_left.mp (h.apart i j ne) (inside i).2 (eq.symm ▸ (inside j).2),?_⟩
  intro i
  ext r
  rw [Finset.mem_inter,Finset.mem_singleton]
  exact ⟨fun m => (h.point core i).unique m (inside i),fun eq => eq.symm ▸ (inside i)⟩

theorem Classes.size_bound (h : Classes p g) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (core : Core p T) :
    (forcedSet p).card+Fintype.card I≤T.card := by
  obtain ⟨label,one,hit⟩ := h.select core
  have inside (i) : label i∈T ∧ label i∈misses p (g i) := by
    rw [←Finset.mem_inter,hit]
    exact Finset.mem_singleton_self _
  have room : Finset.univ.image label ⊆ T \ forcedSet p := by
    intro r m
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp m
    exact Finset.mem_sdiff.mpr ⟨(inside i).1,
      Finset.disjoint_left.mp (h.outside valid no i) (inside i).2⟩
  have le := Finset.card_le_card room
  rw [Finset.card_image_of_injective _ one,Finset.card_univ] at le
  have sz := Finset.card_sdiff_add_card_eq_card (all_cores core)
  omega

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.combined
#print axioms CoastlineQ.Own.Cube.OriginCut.Classes.select
#print axioms CoastlineQ.Own.Cube.OriginCut.Classes.size_bound
