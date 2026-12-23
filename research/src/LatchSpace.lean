import LatchLogic

/-! A change in the number of clauses also changes the allowed
certificate width. Keep all axes in the proof. Only the new bit and
the unused extra suffix are removed by the homotopy. -/
namespace KnotRoundTrip.Next.Latch
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best ports Built Public)
open Flags (Graph startAt site wire)
open Spot.Free (board)
open Seam (post endAt)
open Shores (span payload)
open Chambers (width vertex trim)
open Chambers.Geo (Space cube corner)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {G : Graph} {d : Bool} {w z x v : W} {a b : TotalAssignment} {i j : ℕ}
open Chambers.Geo (unit pick line along finite_support)
variable {p q y : Space}

def inside (G : Graph) (d : Bool) (z : W) (i : ℕ) := 0 < i ∧ i<width (Seam.formula G d z)
def align (G : Graph) (d : Bool) (z : W) (p q : Space) :=
  ∀ i, inside G d z i → p i=q i
def restricted (G : Graph) (d : Bool) (z : W) (p : Space) :=
  ∀ a, corner p a → CNF.evalTotal (head a) (Seam.formula G d z)=true
def bounded (φ : CNF) (p : Space) := ∀ i, width φ≤ i → p i=0

theorem transfer (h : restricted G d z p) (e : align G d z p q) : restricted G d z q := by
  intro a c
  let f : TotalAssignment := fun i => if inside G d z i then a i else pick p i
  have t : corner p f := by
    intro i
    unfold f
    split
    · rename_i u;rw [e _ u];exact c _
    exact Chambers.Geo.round _ _
  refine Eq.trans ?_ (h _ t)
  apply CNF.evalTotal_eq_of_agree_internal
  intro u k l m
  by_cases b : l.var=0
  · rw [b,first,first]
  have v : inside G d z l.var := ⟨Nat.pos_of_ne_zero b,Nat.lt_succ_of_le
    (((Clause.var_le_maxVar m).trans (CNF.clause_maxVar_le_maxVar k)).trans
     (CNF.maxVar_le_encode_length _))⟩
  rw [later _ v.1,later _ v.1]
  exact (ite_eq_left v).symm

theorem before (h : p∈cube (Seam.formula G d z)) :
    p 0=1 ∧ restricted G d z p := by
  have r := (Flags.chosen ((Seam.corner_data _ _ _ _).mp h).2.2.1).1.2.1
  change p 0=1 at r
  refine ⟨r,fun a c => ?_⟩
  have m : head a=a := by rw [head,←(c 0).2 r,Function.update_eq_self]
  rw [m]
  exact (h.2 _ c).2
theorem after (h : p∈cube (formula G d z)) : restricted G d z p :=
  fun _ c => ((logic _ _ _ _).mp (h.2 _ c).2).1

theorem left (h : restricted G d z p) (u : unit p) (b : bounded (Seam.formula G d z) p)
    (c : p 0=1) : p∈cube (Seam.formula G d z) := by
  refine ⟨u,fun a v => ⟨fun i k => (v _).1 (b _ k),?_⟩⟩
  have r := h a v
  have j : head a=a := by rw [head,←(v 0).2 c,Function.update_eq_self]
  rwa [j] at r
theorem right (h : restricted G d z p) (u : unit p) (b : bounded (formula G d z) p)
    (c : p 0=0) : p∈cube (formula G d z) := by
  refine ⟨u,fun a v => ⟨fun i k => (v _).1 (b _ k),(logic _ _ _ _).mpr
    ⟨h _ v,fun q => (Bool.false_ne_true (((v _).1 c).symm.trans q)).elim⟩⟩⟩

def down (p : Space) : Space := fun i => if i=0 then 0 else p i
def up (G : Graph) (d : Bool) (z : W) (p : Space) : Space :=
  fun i => if i=0 then 1 else if i<width (Seam.formula G d z) then p i else 0
theorem c_down : Continuous down := by
  apply continuous_pi
  intro i
  unfold down;split
  · exact continuous_const
  exact continuous_apply _
theorem c_up (G : Graph) (d : Bool) (z : W) : Continuous (up G d z) := by
  apply continuous_pi
  intro i
  unfold up;split_ifs <;> first | exact continuous_const | exact continuous_apply _

theorem direct (p : Space) (h : inside G d z i) : down p i=p i := ite_eq_right h.1.ne'
theorem keep (p : Space) (h : inside G d z i) : up G d z p i=p i := by
  rw [up,ite_eq_right h.1.ne',ite_eq_left h.2]
theorem window (G : Graph) (d : Bool) (z : W) (i : ℕ) (h : i<Spot.n z) :
    inside G d z (i+Spot.cut z) := by
  have j := (Seam.far G z).2
  have k := Seam.room G d z
  have q := Spot.spacer z
  unfold Spot.spare at j
  unfold endAt at k
  exact ⟨by omega,by omega⟩
theorem projected (h : align G d z p q) : Spot.proj z p=Spot.proj z q := by
  funext i
  rw [Spot.proj,Spot.proj]
  split
  · exact h _ (window _ _ _ _ (by assumption))
  rfl

theorem clean (h : unit p) : unit (down p) := by
  intro i;rw [down];split
  · exact ⟨le_rfl,zero_le_one⟩
  exact h i
theorem shrink (h : bounded (formula G d z) p) : bounded (formula G d z) (down p) := by
  intro i l
  rw [down,h _ l,ite_self]
theorem lower (h : p∈cube (formula G d z)) : down p∈cube (formula G d z) :=
  right (transfer (after h) (fun _ t => (direct _ t).symm)) (clean h.1)
    (shrink (finite_support h)) rfl
theorem lift (h : p∈cube (Seam.formula G d z)) : down p∈cube (formula G d z) :=
  right (transfer (before h).2 (fun _ t => (direct _ t).symm)) (clean h.1)
    (shrink (fun _ u => finite_support h _ ((enough _ _ _).trans u))) rfl
theorem project (h : p∈cube (formula G d z)) : up G d z p∈cube (Seam.formula G d z) := by
  refine left (transfer (after h) (fun _ t => (keep _ t).symm)) ?_ ?_ rfl
  · intro i;rw [up];split_ifs <;> first | exact h.1 _ | exact ⟨le_rfl,zero_le_one⟩ |
      exact ⟨zero_le_one,le_rfl⟩
  intro i l
  have a := (Nat.succ_pos _).trans_le l
  rw [up,ite_eq_right a.ne',ite_eq_right (not_lt_of_ge l)]
theorem fixed (h : p∈cube (Seam.formula G d z)) : up G d z (down p)=p := by
  funext i
  by_cases e : i=0
  · subst i;exact (before h).1.symm
  rw [up,ite_eq_right e,down,ite_eq_right e]
  split
  · rfl
  exact (finite_support h _ (le_of_not_gt (by assumption))).symm
end
end KnotRoundTrip.Next.Latch
