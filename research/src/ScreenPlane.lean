import ScreenBox

/-! Realize the two-coordinate motion on a chosen printed height
coordinate as well as on the original spare coordinate. -/
namespace KnotRoundTrip.Next.Spot.Ordered.Screen
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width zero)
open Chambers.Geo (Space cube draw)
open unitInterval
open scoped Classical
noncomputable section

abbrev in01 (x : ℝ) := x∈Set.Icc (0:ℝ) 1

def sheet (i : ℕ) (x y : ℝ) : Space := fun k =>
  if k<2 then 1 else if k=2 then x else if k=i then y else 0

variable {w : W} {i j : ℕ} {x y : ℝ}

theorem spare_axis (w : W) : axis w (spare (Z w)) :=
  ⟨(larger w).trans_le (Nat.le_add_right _ _),.inr rfl⟩

theorem sheet_ok (m : axis w i) (a : in01 x) (b : in01 y) :
    block w (sheet i x y) := by
  have l := m.1
  have c := larger w
  refine ⟨?_,rfl,rfl,?_,?_⟩
  · intro k
    rw [sheet];split
    · exact ⟨zero_le_one,le_rfl⟩
    split
    · exact a
    split
    · exact b
    exact ⟨le_rfl,zero_le_one⟩
  · simp [sheet,l.ne]
  intro k h d
  have ne : k≠i := by rcases m.2 with p|p <;> omega
  rw [sheet,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right ne]

theorem sheet_switch (i : ℕ) (x y : ℝ) : sheet i x y 2=x := rfl
theorem sheet_axis (m : 3 < i) (x y : ℝ) : sheet i x y i=y := by
  rw [sheet,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left rfl]

theorem sheet_zero (m : 3 < j) (d : i≠j) (x y : ℝ) : sheet i x y j=0 := by
  rw [sheet,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right d.symm]

theorem sheet_cont {T : Type*} [TopologicalSpace T] {a b : T → ℝ}
    (k : ℕ) (h : Continuous a) (l : Continuous b) :
    Continuous (fun t => sheet k (a t) (b t)) := by
  refine continuous_pi fun r => ?_
  by_cases f : r<2
  · simp only [sheet,ite_eq_left f];exact continuous_const
  by_cases s : r=2
  · simp only [sheet,ite_eq_right f,ite_eq_left s];exact h
  by_cases e : r=k
  · simp only [sheet,ite_eq_right f,ite_eq_right s,ite_eq_left e];exact l
  simp only [sheet,ite_eq_right f,ite_eq_right s,ite_eq_right e]
  exact continuous_const

theorem base_sheet (i : ℕ) : sheet i 0 0=base true := by
  funext k
  rcases k with _|_|_|k
  · rfl
  · rfl
  · rfl
  simp [sheet,base,draw,Assignment.get]

theorem peak_sheet (i : ℕ) : sheet i 1 0=peakPoint := by
  funext k
  rcases k with _|_|_|k
  · rfl
  · rfl
  · rfl
  simp [sheet,peakPoint,draw,ticket,Assignment.get]

theorem original (w : W) (q : ℝ × ℝ) :
    drawAt w q=sheet (spare (Z w)) q.1 q.2 := by
  have a := (space (Z w)).1
  have n : 0≠spare (Z w) := by omega
  have m : 1≠spare (Z w) := by omega
  funext k
  change motion true (tile (Z w) plainPoint q) k=_
  rcases k with _|_|_|k
  · simp [sheet,motion,tile,n,flipAt,plainPoint,toggle,idx,aux,Free.ticket,draw,Assignment.get]
  · simp [sheet,motion,tile,m,flipAt,plainPoint,toggle,idx,aux,Free.ticket,draw,Assignment.get]
  · rw [fixed_coordinate _ _ (by omega)]
    rfl
  have h : plainPoint (k+1+1+1)=false :=
    Spot.above true aux (by omega : 2 ≤ k+1+1+1)
  rw [fixed_coordinate _ _ (by omega)]
  simp [sheet,tile,draw,h]

def swapHeight (w : W) (i : ℕ) (p : Space) := sheet i (p 2) (p (spare (Z w)))
def record (w : W) (i : ℕ) (p : Pair) : Pair := (swapHeight w i p.1,swapHeight w i p.2)
def walk (w : W) (i : ℕ) (s : Bool) (l : B2.Diagram) : I → Pair :=
  record w i ∘ follow w s l

theorem record_cont (w : W) (i : ℕ) : Continuous (record w i) :=
  (sheet_cont i ((continuous_apply _).comp continuous_fst)
    ((continuous_apply _).comp continuous_fst)).prodMk
    (sheet_cont i ((continuous_apply _).comp continuous_snd)
      ((continuous_apply _).comp continuous_snd))

theorem walk_cont (w : W) (i : ℕ) (s : Bool) (l : B2.Diagram) :
    Continuous (walk w i s l) := (record_cont w i).comp (follow w s l).continuous

theorem stationary (w : W) (i : ℕ) (s : Bool) :
    record w i (pairAt s)=pairAt s := by
  have l : swapHeight w i (base true)=base true := by
    rw [←base_sheet (spare (Z w)),swapHeight,sheet_switch,sheet_axis (spare_axis w).1,
      base_sheet,base_sheet]
  have h : swapHeight w i peakPoint=peakPoint := by
    rw [←peak_sheet (spare (Z w)),swapHeight,sheet_switch,sheet_axis (spare_axis w).1,
      peak_sheet,peak_sheet]
  cases s <;> simp [pairAt,record,l,h]

theorem ends (w : W) (i : ℕ) (s : Bool) (l : B2.Diagram) :
    walk w i s l 0=pairAt s ∧ walk w i s l 1=pairAt (finish s l) := by
  simp [walk,stationary]

end
end KnotRoundTrip.Next.Spot.Ordered.Screen
