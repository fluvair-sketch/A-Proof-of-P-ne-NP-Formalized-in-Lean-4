import OutsideWall
import FiberLex
import ReturnSearch

/-! A canonical representative for any equivalence on public words.
The order compares lengths first, then the library's lexicographic
order. This part does not assume a fast algorithm. -/
namespace Elevator.Paper.Representative
open Complexity BarrierRoundTrip Finset
open scoped Classical
noncomputable section

abbrev Bits := List Bool
def earlier (x y : Bits) := x.length<y.length ∨ (x.length=y.length ∧ x<y)

theorem smaller {x y : Bits} (h : earlier x y) : x.length≤y.length :=
  h.elim Nat.le_of_lt (fun p => p.1.le)

theorem compare {x y : Bits} (a : ¬earlier x y) (b : ¬earlier y x) : x=y := by
  have len := le_antisymm (Nat.le_of_not_lt fun e => b (.inl e))
    (Nat.le_of_not_lt fun e => a (.inl e))
  exact le_antisymm (le_of_not_gt fun e => b (.inr ⟨len.symm,e⟩))
    (le_of_not_gt fun e => a (.inr ⟨len,e⟩))

variable (E : Bits → Bits → Prop)
def Least (x y : Bits) := E x y ∧ ∀ z, E x z → ¬earlier z y

theorem existence (refl : ∀ x, E x x) (x : Bits) : ∃ y, Least E x y := by
  have existsAt : ∃ n, ∃ z : Bits, E x z ∧ z.length=n := ⟨_,x,refl x,rfl⟩
  let n := Nat.find existsAt
  let family := (Outside.short n).filter (E x)
  have full : family.Nonempty := by
    obtain ⟨z,p,q⟩ := Nat.find_spec existsAt
    exact ⟨z,mem_filter.mpr ⟨(Outside.small _ _).mpr q.le,p⟩⟩
  let y := family.min' full
  have chosen : y∈family := min'_mem _ _
  obtain ⟨short,ok⟩ := mem_filter.mp chosen
  have sy := (Outside.small y n).mp short
  refine ⟨y,ok,fun z related less => ?_⟩
  have lo : n≤z.length := Nat.find_min' existsAt ⟨z,related,rfl⟩
  rcases less with l|⟨same,l⟩
  · omega
  · have mem : z∈family := mem_filter.mpr ⟨(Outside.small _ _).mpr (same.trans_le sy),related⟩
    exact (not_lt.mpr (show y≤z from min'_le family z mem)) l

variable (law : Equivalence E)
def choose (law : Equivalence E) (x : Bits) := (existence E law.refl x).choose
theorem chosen (x : Bits) : Least E x (choose E law x) := (existence E law.refl x).choose_spec

theorem min_size (x y : Bits) (h : E x y) : (choose E law x).length≤y.length :=
  Nat.le_of_not_lt fun le => (chosen _ _ _).2 y h (.inl le)

theorem unique {x y z : Bits} (a : Least E x y) (b : Least E x z) : y=z :=
  compare (b.2 y a.1) (a.2 z b.1)

theorem canonical (x y : Bits) : choose E law x=choose E law y ↔ E x y := by
  have a := chosen E law x
  have b := chosen E law y
  constructor
  · intro eq
    exact law.trans (eq ▸ a.1 : E x (choose E law y)) (law.symm b.1)
  · intro e
    exact compare (b.2 _ (law.trans (law.symm e) a.1)) (a.2 _ (law.trans e b.1))

theorem fixed (x : Bits) : choose E law (choose E law x)=choose E law x :=
  (canonical E law _ _).mpr (law.symm (chosen E law x).1)

theorem before_fp {f g : Bits → Bits} (x : f∈FP) (y : g∈FP) :
    FPPred (fun z => earlier (f z) (g z)) := by
  apply ((FPPred.lt (UnaryFn.length x) (UnaryFn.length y)).or (Thread.leading_fp x y)).of_iff
  intro z
  unfold earlier
  apply or_congr_right
  by_cases h : (f z).length=(g z).length
  · rw [Thread.leading_iff _ _ h,and_iff_right h]
  · simp [Thread.leading,h]

end
end Elevator.Paper.Representative
#print axioms Elevator.Paper.Representative.canonical
#print axioms Elevator.Paper.Representative.min_size
