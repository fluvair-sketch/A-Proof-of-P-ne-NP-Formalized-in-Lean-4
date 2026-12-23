import InformationCut
import CutTwenty

/-!
The weighted dual bound has an intrinsic ceiling: one full scan
covers every same-length rival changing the truth. It is sharp
on the two-column test with 2n independent coordinates. We also
locate all 2n first contacts on actual library machine times.
-/
namespace Elevator.Information
open Complexity Finset KnotRoundTrip.Next
open PNP.ClockBridge PNP.TriangleSimulation
open scoped Classical
noncomputable section
variable {A : Type} {x : Bits} {y : A → Bits}

theorem scan {L : Language} (h : conflicts L x y) (same : ∀ a, (y a).length=x.length) (a : A) :
    exposure x y (fun i => Int.ofNat (i+1)) a x.length := by
  by_contra none
  have eq : x=y a := by
    apply List.ext_getElem (same a).symm
    intro i lx ly
    have e : symbolAt x (Int.ofNat (i+1))=symbolAt (y a) (Int.ofNat (i+1)) :=
      Classical.byContradiction fun d => none ⟨i,lx,d⟩
    rw [symbolAt,symbolAt,List.getElem?_eq_getElem lx,List.getElem?_eq_getElem ly] at e
    cases p : x[i] <;> cases q : (y a)[i] <;> first | rfl | (rw [p,q] at e; contradiction)
  have r := h a
  rw [eq] at r
  tauto

theorem ceiling [Fintype A] {L : Language} (h : conflicts L x y)
    (same : ∀ a, (y a).length=x.length) (w : A → ℕ) {cap : ℕ}
    (width : ∀ p, load x y w p≤cap) :
    ∑ a, w a ≤ x.length*cap :=
  bound _ _ _ width (scan h same)

end
end Elevator.Information

namespace Elevator.Horizontal
open Complexity Finset KnotRoundTrip.Next
open PNP.ClockBridge PNP.TriangleSimulation
open scoped Classical
noncomputable section
variable {n k : ℕ} {M : TM k} {h : Bits} {T S : ℕ → ℕ} {L : Language}
def alternative (h : Bits) (u : Data n) (p : Coord n) := rawWord h (twin (uniform u) p)
def anchor (h : Bits) (u : Data n) := print h u u

theorem unique_label (h : Bits) (u : Data n) (i : ℤ) {p q : Coord n}
    (a : Information.different (anchor h u) (alternative h u) i p)
    (b : Information.different (anchor h u) (alternative h u) i q) : p=q := by
  have one (s : Coord n) (j : ℕ)
      (p : Information.different (anchor h u) (alternative h u) (Int.ofNat (j+1)) s) :
      owner h n j=some s := by
    apply (altered h (uniform u) s _).mp
    intro e
    apply p
    change symbolAt (rawWord h (uniform u)) (Int.ofNat (j+1))=
      symbolAt (rawWord h (twin (uniform u) s)) (Int.ofNat (j+1))
    rw [symbolAt,symbolAt,e]
  cases i with
  | negSucc _ => exact (a rfl).elim
  | ofNat m =>
    cases m with
    | zero => exact (a rfl).elim
    | succ j => exact Option.some.inj ((one _ _ a).symm.trans (one _ _ b))

theorem unit_load (h : Bits) (u : Data n) (i : ℤ) :
    Information.load (anchor h u) (alternative h u) (fun _ => 1) i ≤ 1 := by
  unfold Information.load
  by_cases diff : ∃ a, Information.different (anchor h u) (alternative h u) i a
  · obtain ⟨a,p⟩ := diff
    rw [sum_eq_single_of_mem a (mem_univ _),ite_eq_left p]
    exact fun b _ ne => ite_eq_right fun d => ne (unique_label h u i d p)
  · push Not at diff;simp [diff]

theorem rivals (law : family h L n) (u : Data n) :
    Information.conflicts L (anchor h u) (alternative h u) :=
  fun p => iff_of_true ((law _ _).mpr rfl) (mt (law _ _).mp (opposite u p))

theorem any_path (law : family h L n) (run : M.DecidesInTimeSpace L T S)
    (u : Data n) (t : ℕ) (stop : stopped M (anchor h u) t) :
    let P := Multiple.single M (S (N h n))
    let step := Information.reads P (anchor h u)
    2*n≤t ∧
    (∀ p, ∃! j, j<t ∧ Information.frontier (anchor h u) (alternative h u) step p j) ∧
    (∀ p q j, Information.frontier (anchor h u) (alternative h u) step p j →
      Information.frontier (anchor h u) (alternative h u) step q j → p=q) := by
  intro P step
  obtain ⟨time,ok,timing,_⟩ := physical law run
  have eq := (timing u t).mp stop
  have base : Information.correctAt P L (anchor h u) t := by
    unfold Information.correctAt
    rw [decide_eq_false (not_not.mpr (show anchor h u∈L from (law _ _).mpr rfl)),eq]
    exact ok.diag u
  have other (a) : ∃ j, Information.correctAt P L (alternative h u a) j := by
    obtain ⟨j,_,e⟩ := Multiple.local_step run (N h n) (alternative h u a) (length _ _ _)
    exact ⟨_,e⟩
  have d := rivals law u
  refine ⟨?_,Information.must d base other,
    fun _ _ _ a b => unique_label h u _ a.2 b.2⟩
  have b := Information.physical d base other (fun _ => 1) (unit_load h u)
  simpa [Coord] using b

end
end Elevator.Horizontal
#print axioms Elevator.Information.ceiling
#print axioms Elevator.Horizontal.unit_load
#print axioms Elevator.Horizontal.any_path
