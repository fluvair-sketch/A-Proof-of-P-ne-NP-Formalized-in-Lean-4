import FlagHeader

/-! Write back the real graph and auxiliary fields while preserving
the whole projected base point. This is defined without a choice of
a satisfying assignment. -/
namespace KnotRoundTrip.Next.Flags
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Chambers (width vertex)
open Chambers.Geo (Space cube corner)
open Spot (spare proj cut)
open Spot.Ordered (code)
open unitInterval
open scoped Classical
noncomputable section
variable {G : Graph} {z w : W} {d : Bool} {x y p : Space} {i j : ℕ} {a : TotalAssignment}
open TapeCuts (skip)
open Spot (project rest data)
open Spot.Free (board)

variable {v : Space×Space}

def twist (i : ℕ) (r : ℝ) := if i=0 then 1-r else r
theorem twice (i : ℕ) (r : ℝ) : twist i (twist i r)=r := by unfold twist;split <;> ring
theorem twist_ok (i : ℕ) {r : ℝ} (h : unit r) : unit (twist i r) := by
  unfold twist;split
  · exact ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩
  exact h

def insertAt (G : Graph) (d : Bool) (z : W) (y : Space) (v : Space×Space) : Space := fun k =>
  if k=0 then (if d then 1 else v.2 0) else
  if k=1 then 1 else if k=2 then v.2 0 else
  if k<startAt z then Spot.put z y k else
  if k<startAt z+G.size then twist (k-startAt z) (v.1 (k-startAt z))
  else v.2 (k-(startAt z+G.size)+1)

theorem c_insert {T : Type*} [TopologicalSpace T] {v : T → Space×Space} {y : T → Space}
    (G : Graph) (d : Bool) (z : W) (c : Continuous v) (k : Continuous y) :
    Continuous (fun x => insertAt G d z (y x) (v x)) := by
  refine continuous_pi fun i => ?_
  have a (j) := (continuous_apply j).comp (continuous_fst.comp c)
  have b (j) := (continuous_apply j).comp (continuous_snd.comp c)
  have e := (continuous_apply i).comp ((Spot.continuous_maps z).2.comp k)
  unfold insertAt twist
  split_ifs <;> first | exact continuous_const | exact e | exact a _ | exact b _ |
    exact continuous_const.sub (a _)

theorem front (G : Graph) (d : Bool) (z : W) (y : Space) (v : Space×Space) :
    insertAt G d z y v 0=(if d then 1 else v.2 0) ∧
    insertAt G d z y v 1=1 ∧ insertAt G d z y v 2=v.2 0 :=
  ⟨rfl,rfl,rfl⟩
theorem bit_at (l : i<G.size) :
    insertAt G d z y v (site z i)=twist i (v.1 i) := by
  have p := (row_index z i).1
  have c : ¬site z i<startAt z := by unfold site;omega
  have e : site z i<startAt z+G.size := by unfold site;omega
  simp only [insertAt,ite_eq_right (by omega : site z i≠0),
    ite_eq_right (by omega : site z i≠1),ite_eq_right (by omega : site z i≠2),
    ite_eq_right c,ite_eq_left e]
  rw [site,Nat.add_sub_cancel_left]

theorem wire_at (G : Graph) (d : Bool) (z : W) (y : Space) (v : Space×Space) (i : ℕ) :
    insertAt G d z y v (wire G z i)=v.2 i := by
  cases i with
  | zero => rfl
  | succ i =>
    have h := (before G z).1
    have e : wire G z (i+1)=startAt z+G.size+i := by simp [wire]
    rw [e]
    unfold insertAt
    split_ifs <;> first | omega | rw [Nat.add_sub_cancel_left]

theorem scanned (h : v∈model G) (d : Bool) (z : W) (y : Space) :
    read G z (insertAt G d z y v)=v := by
  refine Prod.ext ?_ ?_
  · funext i
    change values _ _ _ i=_
    rw [values]
    split
    · rename_i l
      rw [bit_at l];exact twice _ _
    exact (h.1.1.2 _ (by omega)).symm
  funext i
  change slackAt _ _ _ i=_
  rw [slackAt,wire_at]
  split
  · rfl
  exact (h.2.1.2 _ (by omega)).symm

theorem prefix_at (G : Graph) (d : Bool) (z : W) (y : Space) (v : Space×Space)
    (i : ℕ) (l : 2 < i) (t : i<startAt z) :
    insertAt G d z y v i=Spot.put z y i := by
  simp only [insertAt,ite_eq_right (by omega : i≠0),ite_eq_right (by omega : i≠1),
    ite_eq_right (by omega : i≠2),ite_eq_left t]

theorem preserve (G : Graph) (d : Bool) (h : y∈cube (Elevator.Middle.expand z))
    (v : Space×Space) : proj z (insertAt G d z y v)=y := by
  funext i
  have m := Spot.spacer z
  rw [proj]
  split
  · rename_i l
    rw [prefix_at _ _ _ _ _ _ (by omega) (by unfold startAt spare;omega),
      Spot.put,ite_eq_right (by omega : ¬ i+cut z<cut z),Nat.add_sub_cancel]
  exact (Chambers.Geo.finite_support h _ (le_of_not_gt (by assumption))).symm

theorem valid (h : v∈model G) (t : y∈cube (Elevator.Middle.expand z)) (d : Bool) :
    Chambers.Geo.unit (insertAt G d z y v) ∧ supported G d z (insertAt G d z y v) ∧
    allowed G z (insertAt G d z y v) := by
  refine ⟨fun i => ?_,fun i r => ?_,?_,?_⟩
  · have b := (Spot.home true t).1.1 i
    unfold insertAt
    split_ifs <;> first | exact h.2.1.1 _ | exact twist_ok _ (h.1.1.1 _) | exact b | exact ⟨zero_le_one,le_rfl⟩
  · have m := ceiling G d z
    rw [wire,ite_eq_right G.pos.ne'] at m
    have k := (before G z).1
    unfold insertAt
    split_ifs <;> first | omega | exact h.2.1.2 _ (by omega)
  · rw [wire_at];exact h.2.1.2 _ le_rfl
  rw [scanned h];exact h

end
end KnotRoundTrip.Next.Flags
