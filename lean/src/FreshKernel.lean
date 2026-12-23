import CauchyDrop

/-! # Port 1: a checksum of new receipts only

One input supplies at most one interval label. An absent receipt is
omitted, not encoded by a distinguished corner. In an eight-position
packet, none can be absent if the external word is one.
-/
namespace FreshKernel
open Weave.OddCube Weave.Cauchy Weave.SharedFaces
open LivePairs CheckedMenu
open scoped Classical
noncomputable section

/-- A scan of at most eight entries is already exact. -/
theorem short {f : Filling} (odd : Odd f) {xs : List Corner} (le : xs.length ≤ 8) :
    scan f xs=1 ↔ xs.Perm all8 := by
  constructor
  · intro passed
    have counts := (scan_eq_one_iff_odd_counts odd xs).mp passed
    have inc : all8 ⊆ xs := by
      intro v _;by_contra no
      have p : hits xs v=true := congrFun counts v
      simp [hits,List.count_eq_zero_of_not_mem no] at p
    have nd : all8.Nodup := by decide
    have len : 8 ≤ xs.length := List.Nodup.length_le_of_subset nd inc
    exact (scan_eq_one_iff_perm odd (le.antisymm len)).mp passed
  · intro p;exact (scan_eq_one_iff_perm odd p.length_eq).mpr p

variable {X : Type}

def newLabel (early late : X → Option Corner) (x : X) :=
  if early x = none then late x else none

def receipt (f : Filling) (early late : X → Option Corner) (xs : List X) :=
  scan f (xs.filterMap (newLabel early late))

theorem full {xs : List X} {g : X → Option Corner}
    (len : (xs.filterMap g).length=xs.length) : ∀ x ∈ xs, ∃ v, g x=some v := by
  simp at len
  intro x mem
  have ok := len x mem
  cases e : g x with
  | none => simp [e] at ok
  | some v => exact ⟨v,rfl⟩

theorem exact_scan {xs : List X} (len : xs.length=8) {f : Filling} (odd : Odd f)
    {early late : X → Option Corner} (pass : receipt f early late xs=1) :
    (xs.filterMap (newLabel early late)).Perm all8 ∧
    ∀ x ∈ xs, early x=none ∧ ∃ v, late x=some v := by
  have le : (xs.filterMap (newLabel early late)).length ≤ 8 :=
    le_trans (List.length_filterMap_le (f:=newLabel early late) (l:=xs)) len.le
  have perm := (short odd le).mp pass
  refine ⟨perm,fun x mem => ?_⟩
  have size : (xs.filterMap (newLabel early late)).length=xs.length := perm.length_eq.trans len.symm
  obtain ⟨v,e⟩ := full size x mem
  unfold newLabel at e;split at e
  · exact ⟨by assumption,v,e⟩
  · contradiction

/-- No negative SAT row occurs in this test. -/
theorem all_miss {xs : List Query} (len : xs.length=8) {f : Filling} (odd : Odd f)
    {early late : Query → Option Corner} (pass : receipt f early late xs=1)
    (S : Finset Program) (covers : ∀ q, early q=none → miss S q)
    (honest : ∀ q v, late q=some v → yes q) :
    ∀ q ∈ xs, yes q ∧ miss S q := by
  intro q mem
  obtain ⟨no,v,ok⟩ := (exact_scan len odd pass).2 q mem
  exact ⟨honest q v ok,covers q no⟩

/-- Meaning of an unbounded supply of checked plates. No assertion that
there is one. Menus are quantified before the witnesses are chosen. -/
theorem sufficient (available : ∀ S : Finset Program,
    ∃ (xs : List Query) (f : Filling) (early late : Query → Option Corner),
    xs.length=8 ∧ Odd f ∧ receipt f early late xs=1 ∧
    (∀ q, early q=none → miss S q) ∧ (∀ q v, late q=some v → yes q)) :
    ∃ u v, FullExterior.opposed u v := by
  apply DefectStream.opposite.mp;apply CheckedMenu.r1.mpr
  intro x
  obtain ⟨l,f,e,t,len,odd,pass,covers,honest⟩ := available {x}
  have present : l ≠ [] := by intro eq;rw [eq] at len;contradiction
  obtain ⟨q,m⟩ := List.exists_mem_of_ne_nil l present
  obtain ⟨a,b⟩ := all_miss len odd pass _ covers honest q m
  exact ⟨q,a,b x (Finset.mem_singleton_self _)⟩
end
end FreshKernel
