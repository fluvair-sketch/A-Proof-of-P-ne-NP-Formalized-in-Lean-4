import OffsetNatural

/-! Continuous clause test for a projected cubical section.
A tautology imposes no corner restriction, even in the interior.
For a non-tautology a clause passes at every corner exactly when
one literal is forced true. All tests are local to one clause. -/
namespace KnotRoundTrip.Next.Offset
open Complexity Complexity.SAT
open Chambers.Geo (Space unit corner cube line along)
open Flags (clamp)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {S T : Set Space} {r s p q x y z : Space} {i j : ℕ} {φ : CNF}

variable {a : TotalAssignment} {l : Lit} {c : Clause}
def slack (l : Lit) (p : Space) := if l.sign then 1-p l.var else p l.var
def pinch (p : Space) : Clause → ℝ
  | [] => 1
  | l::c => min (slack l p) (pinch p c)
def canFail (c : Clause) := ∃ a : TotalAssignment, Clause.evalTotal a c=false
def risk (p : Space) : CNF → ℝ
  | [] => 0
  | c::t => if canFail c then max (pinch p c) (risk p t) else risk p t

theorem c_pinch (c : Clause) : Continuous (fun p => pinch p c) := by
  induction c with
  | nil => exact continuous_const
  | cons l c ih =>
    have h : Continuous (slack l) := by
      unfold slack;split
      · exact continuous_const.sub (continuous_apply _)
      exact continuous_apply _
    simp only [pinch];exact h.min ih
theorem c_risk (φ : CNF) : Continuous (fun p => risk p φ) := by
  induction φ with
  | nil => exact continuous_const
  | cons c t ih =>
    simp only [risk]
    split
    · exact (c_pinch c).max ih
    exact ih

theorem above {a : ℝ} (h : a<1) :
    a<pinch p c ↔ ∀ l∈c, a<slack l p := by
  induction c with
  | nil => simp [pinch,h]
  | cons l c ih => simp [pinch,lt_min_iff,ih]
theorem reading {a : ℝ} (n : 0≤a) :
    risk p φ≤a ↔ ∀ c∈φ, canFail c → pinch p c≤a := by
  induction φ with
  | nil => simp [risk,n]
  | cons c t ih =>
    by_cases m : canFail c <;> simp [risk,m,ih]

theorem lost (v : Clause.evalTotal a c=false) (h : l∈c) : a l.var≠l.sign := by
  intro eq
  have b : Clause.evalTotal a c=true :=
    List.any_eq_true.mpr ⟨l,h,by simp [Lit.evalTotal,eq]⟩
  exact Bool.false_ne_true (v.symm.trans b)

theorem witness (v : a l.var≠l.sign) (h : 0<slack l p) :
    Flags.co p (fun j => a j=true) l.var=a l.var := by
  unfold slack at h
  cases e : a l.var
  · have b : l.sign=true := Bool.eq_true_of_not_eq_false (fun m => v (e.trans m.symm))
    rw [ite_eq_left b] at h
    simp [Flags.co,e,show p l.var≠1 by linarith]
  have b : l.sign=false := Bool.eq_false_iff.mpr (fun m => v (e.trans m.symm))
  rw [b,ite_eq_right Bool.false_ne_true] at h
  simp [Flags.co,e,ne_of_gt h]

theorem none (h : p∈cube φ) : risk p φ≤0 := by
  rw [reading le_rfl]
  rintro c t ⟨a,v⟩
  by_contra! u
  let b := Flags.co p (fun j => a j=true)
  have e : Clause.evalTotal b c=Clause.evalTotal a c :=
    Clause.evalTotal_eq_of_agree_internal c (fun l k =>
      witness (lost v k) ((above zero_lt_one).mp u l k))
  have z := (h.2 b (Flags.corner_of p _)).2
  have y : Clause.evalTotal b c=true := List.all_eq_true.mp z _ t
  exact Bool.false_ne_true (v.symm.trans (e.symm.trans y))

def snap (p : Space) : Space := fun i => move (1/4) (p i)
theorem snap_zero {i : ℕ} (h : p i≤1/4) : snap p i=0 := low (by norm_num) h
theorem snap_one {i : ℕ} (h : 1-1/4≤p i) : snap p i=1 := high (by norm_num) h
theorem snap_face (p : Space) : sameFace p (snap p) := fun _ =>
  ⟨fun t => snap_zero (by rw [t];norm_num),fun t => snap_one (by rw [t];norm_num)⟩
theorem confident (h : risk p φ≤1/4) (d : corner (snap p) a) : CNF.evalTotal a φ=true := by
  apply List.all_eq_true.mpr
  intro c t
  by_contra! u
  have k := Bool.eq_false_iff.mpr u
  have e := (reading (by norm_num : (0:ℝ)≤1/4)).mp h c t ⟨a,k⟩
  apply e.not_gt
  apply (above (by norm_num : (1/4:ℝ)<1)).mpr
  intro l v
  have q := lost k v
  unfold slack
  split
  · rename_i b
    by_contra! r
    exact q (((d _).2 (snap_one (by linarith))).trans b.symm)
  rename_i b
  exact lt_of_not_ge fun r => q (((d _).1 (snap_zero r)).trans (Bool.eq_false_iff.mpr b).symm)
end
end KnotRoundTrip.Next.Offset
