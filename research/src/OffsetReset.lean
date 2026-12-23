import OffsetJump

/-! If the calibration of the two channels can jump discontinuously,
a continuous reported trajectory alone does not force simultaneous
loss of resolution. Its true endpoints are solutions of the same
old zero fiber. -/
namespace KnotRoundTrip.Next.Offset
open Complexity Complexity.SAT
open Chambers.Geo (Space unit corner cube line along)
open Flags (clamp)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {S T : Set Space} {r s p q x y z : Space} {i j : ℕ} {φ : CNF}
open BarrierRoundTrip
open Spot (flat fiber form plain proj toggle idx)
open Chambers.Geo (draw)
open BarrierRoundTrip.Stars (W)
variable {u : W} {d : Bool} {a : TotalAssignment} {t : ℝ}

def route (d : Bool) (l : Space) (t : I) : Space :=
  set (idx d) (set 2 l (clamp (2*t))) (clamp (2*t-1))
def timing (d : Bool) (t : I) : Space :=
  fun i => if (t:ℝ)≤1/2 then (if i=2 then 1 else 0) else (if i=idx d then 1 else 0)

theorem rotor (d : Bool) (l : Space) : Continuous (route d l) := by
  have u : Continuous (fun t : I => (2:ℝ)*t) := continuous_const.mul continuous_subtype_val
  exact c_set _ (c_set _ continuous_const (Flags.clip.comp u))
    (Flags.clip.comp (u.sub continuous_const))
theorem exact_time (d : Bool) (t : I) :
    (∀ i, 0≤timing d t i) ∧ ¬openBoth d (timing d t) := by
  have f := other d
  constructor
  · intro i;unfold timing;split_ifs <;> norm_num
  by_cases p : (t:ℝ)≤1/2
  · simp only [timing,openBoth,ite_eq_left p,ite_eq_right f.symm];norm_num
  simp only [timing,openBoth,ite_eq_right p,ite_eq_right f];norm_num

theorem abrupt (d : Bool) (h : Spot.on u) :
    ∃ P : I → Space, Continuous P ∧
      P 0∈fiber d u 0 ∧ P 1∈fiber d u 0 ∧ P 0 2=0 ∧ P 1 2=1 ∧
      (∀ t, P t∈tube (fiber d u 0) (timing d t) ∧ ¬openBoth d (timing d t)) ∧
      ¬Continuous (timing d) := by
  obtain ⟨l,a,q,b,f,g,k⟩ := pair d h
  have l0 := (agrees a.1).trans f
  have q1 := (agrees b.1).trans g
  have o := other d
  have eq (t : I) : route d l t 2=clamp (2*t) := by rw [route,there o,here]
  have eq' (t : I) : route d l t (idx d)=clamp (2*t-1) := here _ _ _
  have all (t : I) (i) (x : i≠2) (y : i≠idx d) :
      route d l t i=l i := by rw [route,there y,there x]
  have r : route d l 0=l := by
    funext i
    by_cases p : i=2
    · subst i;rw [eq,f];norm_num [clamp]
    by_cases m : i=idx d
    · subst i;rw [eq',l0];norm_num [clamp]
    exact all _ _ p m
  have s : route d l 1=q := by
    funext i
    by_cases p : i=2
    · subst i;rw [eq,g];norm_num [clamp]
    by_cases m : i=idx d
    · subst i;rw [eq',q1];norm_num [clamp]
    exact (all _ _ p m).trans (k _ (not_or.mpr ⟨p,m⟩))
  have j (t : I) : route d l t∈tube (fiber d u 0) (timing d t) := by
    refine ⟨put_unit _ (put_unit _ a.1.1 (Flags.bounded _)) (Flags.bounded _),?_⟩
    by_cases e : (t:ℝ)≤1/2
    · refine ⟨l,a,fun i => ?_⟩
      by_cases w : i=2
      · subst i;rw [eq,f,sub_zero,abs_of_nonneg (Flags.bounded _).1]
        simp only [timing,ite_eq_left e,ite_true]
        exact (Flags.bounded _).2
      by_cases v : i=idx d
      · subst i;rw [eq',l0,Flags.start (by linarith),sub_self,abs_zero];exact (exact_time _ _).1 _
      rw [all t i w v,sub_self,abs_zero];exact (exact_time _ _).1 _
    refine ⟨q,b,fun i => ?_⟩
    by_cases v : i=idx d
    · subst i;rw [eq',q1,abs_of_nonpos (sub_nonpos.mpr (Flags.bounded _).2)]
      simp only [timing,ite_eq_right e,ite_true]
      linarith [(Flags.bounded (2*t-1)).1]
    by_cases w : i=2
    · subst i;rw [eq,g,Flags.stop (by linarith),sub_self,abs_zero];exact (exact_time _ _).1 _
    rw [all t i w v,k _ (not_or.mpr ⟨w,v⟩),sub_self,abs_zero];exact (exact_time _ _).1 _
  have l1 : route d l 0∈fiber d u 0 := r.symm ▸ a
  have q2 : route d l 1∈fiber d u 0 := s.symm ▸ b
  have m : route d l 0 2=0 := by rw [r,f]
  have n : route d l 1 2=1 := by rw [s,g]
  refine ⟨_,rotor d l,l1,q2,m,n,fun t => ⟨j t,(exact_time _ _).2⟩,fun ct => ?_⟩
  obtain ⟨t,l⟩ := moving (rotor d _) ct j 0 1 l1 q2 m n
  exact (exact_time d t).2 l
end
end KnotRoundTrip.Next.Offset
