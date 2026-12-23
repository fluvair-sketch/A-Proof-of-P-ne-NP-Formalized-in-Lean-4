import OwnCubeOriginMemory

/-! The original full K15 block plus every globally mandatory
literal test is constant on this family. Every correct refuter,
on the very same paid codes, must distinguish all family members.
Reading the identity of the failed class is a further observation. -/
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

open Feedback.Native (defend)
open FinalWeave.Kernel (Panel)
variable {p : Bits} {T : Finset Bits} {I Y : Type} {g : I → Bits}
    {R : Bits → Bits} {q : Polynomial ℕ}

def screen (q : Polynomial ℕ) (p c : Bits) : Panel × (↥(forcedSet p) → Bool) :=
  (Drop.folded q p c,fun r => decide (demand p c r.val))

def CanReport (p : Bits) (g : I → Bits) (view : I → Y) :=
  ∃ read : Y → Bits, ∀ i, read (view i)∈misses p (g i)

theorem Classes.report_iff (h : Classes p g) (core : Core p T) (view : I → Y) :
    CanReport p g view ↔ Function.Injective view := by
  constructor
  · rintro ⟨read,valid⟩ i j eq
    have before := valid i
    rw [eq] at before
    exact Classical.byContradiction fun ne =>
      Finset.disjoint_left.mp (h.apart _ _ ne) before (valid j)
  intro one
  choose r hit using fun i => (h.point core i).exists
  exact ⟨Function.extend view r (fun _ => []),fun i => by
    rw [one.extend_apply];exact (hit i).2⟩

theorem Classes.report (h : Classes p g) (valid : p∈Shore.dom)
    (no : p∉Shore.Q) (audit : Crossing.contest R) (i : I) :
    defend R p (g i)∈misses p (g i) :=
  missed.mpr ((audit p valid _).mp (fun all =>
    no ((Shore.original _).mpr ⟨valid,g i,h.fee i,all⟩)))

theorem Classes.kernel (h : Classes p g) (valid : p∈Shore.dom)
    (no : p∉Shore.Q) (test : Drop.Contract q) (i : I) :
    screen q p (g i)=(Drop.normal true,fun _ => true) ∧
    Drop.output (Drop.folded q p (g i))=0xd93 ∧
    (∀ K, Core p K → Drop.restrictTo p (g i) K=Drop.normal true) ∧
    (∀ V⊆forcedSet p, Drop.restrictTo p (g i) V=Drop.normal false) := by
  have cost := h.fee i
  have all := (clear_rows (forced_checks p) cost).mpr (h.outside valid no i)
  have raw := Drop.on_bad test no cost
  refine ⟨Prod.ext raw ?_,(congrArg Drop.output raw).trans Drop.words.2,
    fun _ core => Drop.whole core cost,fun _ sub =>
      Drop.from_code (covers.mp (Observation.restriction sub all))⟩
  funext r
  exact decide_eq_true (all.2 _ r.property)

theorem Classes.loss (h : Classes p g) (valid : p∈Shore.dom)
    (no : p∉Shore.Q) (test : Drop.Contract q) (audit : Crossing.contest R)
    {a b : I} (ne : a≠b) :
    ¬CanReport p g (fun i => screen q p (g i)) ∧
    Function.Injective (fun i => defend R p (g i)) ∧
    ∀ view : I → Y, CanReport p g (fun i => (screen q p (g i),view i)) ↔
      Function.Injective view := by
  obtain ⟨T,core⟩ := core_exists valid no
  have fixed (i j) : screen q p (g i)=screen q p (g j) :=
    (h.kernel valid no test i).1.trans (h.kernel valid no test j).1.symm
  refine ⟨fun can => ne ((h.report_iff core _).mp can (fixed a b)),?_,?_⟩
  · exact (h.report_iff core _).mp ⟨id,h.report valid no audit⟩
  intro view
  rw [h.report_iff core]
  exact ⟨fun inj i j eq => inj (Prod.ext (fixed i j) eq),
    fun inj _ _ eq => inj (congrArg Prod.snd eq)⟩

theorem rows_iff (h : Classes p g) (v : Variants p g T)
    (x : Choices p I) (i j : I) :
    Drop.output (Drop.restrictTo p (g i) (face v x j))=1 ↔ i=j := by
  constructor
  · intro unit
    by_contra ne
    have keep : v.names x i∈face v x j :=
      Finset.mem_erase.mpr ⟨fun e => ne ((v.selected x).1 e),(slot_at v x i).1⟩
    rw [Drop.retained (missed.mp (slot_at v x i).2).2 keep] at unit
    exact Drop.nonunit unit
  intro eq
  rw [←eq]
  exact (congrArg Drop.output (Drop.from_code (covers.mp (common v h x i)))).trans Drop.words.1

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.Classes.kernel
#print axioms CoastlineQ.Own.Cube.OriginCut.Classes.loss
#print axioms CoastlineQ.Own.Cube.OriginCut.rows_iff
