import ApexHome

/-! Number of positive slots, counting each with at least one
extension once. This is neither the number of ordinary SAT witnesses
nor the running time of the selector. -/
namespace KnotRoundTrip.Next.Shore.Apex.Gate
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (challenge core family start inside join read_all)
open TapeCuts (skip)
open scoped Classical
noncomputable section
variable {p q s t h x y l b : Bool} {a v u : TotalAssignment} {i j : ℕ} {z w : Bits}

abbrev Profile := Bool → Bool → Bool → Bool → Bool → Bool
def sum2 (f : Bool → ℕ) := f false + f true
def count (B : Profile) :=
  sum2 fun t => sum2 fun h => sum2 fun x => sum2 fun y => sum2 fun l => (B t h x y l).toNat
def mask (m s : Bool) : Profile := fun t h x y l =>
  ((!h || (!x && !y)) && !(m && s && t && h && l))

theorem simple (m s t h x y l : Bool) :
    occupied m s t h x y l ↔ mask m s t h x y l=true := by
  rw [actual]
  simp only [face,mask,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff]
  grind
theorem count_mask (m s : Bool) : count (mask m s)=if m && s then 19 else 20 := by
  cases m <;> cases s <;> decide

theorem counts (g : Overall.clean z) (p q s : Bool) :
    count (occupiedBit p q z s)=if p=s ∨ q=s ∨ Tandem.test z then 20 else 19 := by
  have e : occupiedBit p q z s=mask (mode z) (selected p q s) := by
    funext t h x y l
    apply Bool.eq_iff_iff.mpr
    rw [occupiedBit,decide_eq_true_iff,original_slots g,simple]
  rw [e,count_mask]
  simp only [mode,selected,Bool.and_eq_true,decide_eq_true_iff]
  split_ifs <;> grind

theorem detects (g : Overall.clean z) :
    count (occupiedBit p q z s)=20 ↔ canFill p q z s := by
  rw [counts g,point g]
  split_ifs <;> grind
theorem difference (g : Overall.clean z) :
    count (occupiedBit p q z false)≠count (occupiedBit p q z true) ↔
      parity p q z true false false true=true := by
  rw [counts g,counts g,raw_parity g]
  cases p <;> cases q <;> split_ifs <;> grind
theorem invariant (g : Overall.clean z) :
    count (occupiedBit p q z false)≠count (occupiedBit p q z true) ↔
      ¬based (projected p q z false) (projected p q z true) :=
  (difference g).trans (geometric g)

end
end KnotRoundTrip.Next.Shore.Apex.Gate
