import CarryHigh

/-! Pin the geometric endpoints to slots 1 and 2 of the same
10-ticket experiment. No new auxiliary letters are introduced. -/
namespace KnotRoundTrip.Next.Coherence.High
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Spot (wire forget k15 cut spare)
open Spot.Ordered (code site sample after validAt)
open Spot.Ordered.Screen (axis block Z sheet)
open Chambers.Geo (Space draw)
open unitInterval
open scoped Classical
noncomputable section
open Spot.Ordered (single ticket base peakPoint)
open Spot.Ordered.Screen (sheet_switch base_sheet peak_sheet)

def seat (w : W) (i : Bool) := draw (Assignment.get (selected (Z w) i))

theorem sample_value (z : W) (i k : ℕ) :
    draw (Assignment.get (sample z (i+1))) k =
      (if k<3 then 1 else if k=site z i then 1 else 0) := by
  have p := Spot.Ordered.position z i
  by_cases r : k<3
  · rw [ite_eq_left r]
    interval_cases k <;> rfl
  rw [ite_eq_right r]
  by_cases m : k=site z i
  · subst k
    rw [ite_eq_left rfl,draw,(Spot.Ordered.bit_at z (i+1) i).mpr rfl]
    rfl
  rw [ite_eq_right m,draw]
  suffices v : Assignment.get (sample z (i+1)) k=false by rw [v];rfl
  by_cases l : site z i<k
  · exact Assignment.get_of_length_le (by rw [sample,Spot.Ordered.length_single];omega)
  rw [sample,single,Assignment.get,List.getElem?_append_right (by
    change 3≤k;omega),List.getElem?_append_left (by
      simp only [ticket,List.length_cons,List.length_nil,List.length_replicate];omega)]
  simp only [List.getElem?_replicate,ticket,List.length_cons,List.length_nil,
    ite_eq_left (by omega : k-3<site z i-3)]
  rfl

theorem pinned (w : W) : put w (base true)=seat w false ∧ put w peakPoint=seat w true := by
  have m := a_hi w
  have n := b_hi w
  have d := (distinct_sites w).1
  rw [←base_sheet 0,←peak_sheet 0]
  constructor
  · funext k
    change put w _ k=draw (Assignment.get (sample (Z w) (0+1))) k
    rw [sample_value,put,sheet_switch]
    change _=(if k<3 then 1 else if k=a w then 1 else 0)
    by_cases l : k<3
    · interval_cases k <;> simp [sheet] <;> omega
    simp only [sheet]
    split_ifs <;> first | omega | norm_num
  funext k
  change put w _ k=draw (Assignment.get (sample (Z w) (1+1))) k
  rw [sample_value,put,sheet_switch]
  change _=(if k<3 then 1 else if k=b w then 1 else 0)
  by_cases l : k<3
  · interval_cases k <;> simp [sheet] <;> omega
  simp only [sheet]
  split_ifs <;> first | omega | norm_num

theorem apart (w : W) : seat w false≠seat w true := by
  rw [←(pinned w).1,←(pinned w).2]
  intro e
  have x := congrFun e (b w)
  rw [(measured _ _).2.2.1,(measured _ _).2.2.1] at x
  exact zero_ne_one (α:=ℝ) x

def positions (w : W) (s : Bool) : Spot.Ordered.Pair :=
  (seat w s,seat w (!s))
def lift (w : W) (p : Spot.Ordered.Pair) : Spot.Ordered.Pair :=
  (put w p.1,put w p.2)

theorem lift_c (w : W) : Continuous (lift w) :=
  ((put_c w).comp continuous_fst).prodMk ((put_c w).comp continuous_snd)
theorem lift_at (w : W) (s : Bool) :
    lift w (Spot.Ordered.pairAt s)=positions w s := by
  cases s <;> simp [lift,Spot.Ordered.pairAt,positions,(pinned w).1,(pinned w).2]

theorem position_inj (w : W) : Function.Injective (positions w) := by
  intro s t h
  have m : seat w s=seat w t := congrArg Prod.fst h
  cases s <;> cases t
  · rfl
  · exact (apart _ m).elim
  · exact (apart _ m.symm).elim
  rfl

end
end KnotRoundTrip.Next.Coherence.High
