import OffsetThreshold

/-! An observer can freely move the error budget from one wire
to the other. A continuous motion between opposite valid states
nevertheless has a single instant at which BOTH margins vanish.
No uniform positive gap in time is assumed. -/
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

def term (r x : ℝ) := max 0 (1/2-r)*(x-1/2)
def sign (d : Bool) (r p : Space) := term (r 2) (p 2)+term (r (idx d)) (p (idx d))
theorem c_term : Continuous (fun v : ℝ×ℝ => term v.1 v.2) :=
  (continuous_const.max (continuous_const.sub continuous_fst)).mul
    (continuous_snd.sub continuous_const)
theorem c_sign {X : Type*} [TopologicalSpace X] {P R : X → Space}
    (d : Bool) (p : Continuous P) (q : Continuous R) :
    Continuous (fun x => sign d (R x) (P x)) := by
  have k (i) := c_term.comp (((continuous_apply i).comp q).prodMk ((continuous_apply i).comp p))
  exact (k 2).add (k (idx d))

theorem light {a b : ℝ} (h : |b-0|≤a) :
    term a b≤0 ∧ (a<1/2 → term a b<0) := by
  by_cases l : a<1/2
  · have k := (abs_le.mp h).2
    have v : term a b<0 := mul_neg_of_pos_of_neg
      (lt_of_lt_of_le (by linarith : 0<1/2-a) (le_max_right _ _)) (by linarith)
    exact ⟨v.le,fun _ => v⟩
  rw [term,max_eq_left (by linarith : 1/2-a≤0),zero_mul]
  exact ⟨le_rfl,fun e => (l e).elim⟩
theorem dark {a b : ℝ} (h : |b-1|≤a) :
    0≤term a b ∧ (a<1/2 → 0<term a b) := by
  by_cases l : a<1/2
  · have k := (abs_le.mp h).1
    have v : 0<term a b := mul_pos
      (lt_of_lt_of_le (by linarith : 0<1/2-a) (le_max_right _ _)) (by linarith)
    exact ⟨v.le,fun _ => v⟩
  rw [term,max_eq_left (by linarith : 1/2-a≤0),zero_mul]
  exact ⟨le_rfl,fun e => (l e).elim⟩

theorem separated_sign (h : q∈fiber d u y) (b : near r p q) (e : ¬openBoth d r) :
    (q 2=0 → sign d r p<0) ∧ (q 2=1 → 0<sign d r p) := by
  have l : r 2<1/2 ∨ r (idx d)<1/2 := by
    by_cases k : r 2<1/2
    · exact .inl k
    exact .inr (lt_of_not_ge (fun m => e ⟨le_of_not_gt k,m⟩))
  have v := b 2
  have a := b (idx d)
  rw [agrees h.1] at a
  constructor
  · intro z
    rw [z] at v a
    exact l.elim (fun t => add_neg_of_neg_of_nonpos ((light v).2 t) (light a).1)
      (fun t => add_neg_of_nonpos_of_neg (light v).1 ((light a).2 t))
  intro z
  rw [z] at v a
  exact l.elim (fun t => add_pos_of_pos_of_nonneg ((dark v).2 t) (dark a).1)
    (fun t => add_pos_of_nonneg_of_pos (dark v).1 ((dark a).2 t))

theorem moving {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {P R : X → Space} (p : Continuous P) (r : Continuous R)
    (v : ∀ t, P t∈tube (fiber d u y) (R t))
    (a b : X) (l : P a∈fiber d u y) (h : P b∈fiber d u y)
    (e : P a 2=0) (f : P b 2=1) : ∃ t, openBoth d (R t) := by
  by_contra! n
  have eq (x : X) : near (R x) (P x) (P x) := by
    obtain ⟨_,_,_,k⟩ := v x
    exact fun i => by simpa using (abs_nonneg _).trans (k i)
  have z : (0:ℝ)∈Set.Icc (sign d (R a) (P a)) (sign d (R b) (P b)) :=
    ⟨((separated_sign l (eq a) (n _)).1 e).le,((separated_sign h (eq b) (n _)).2 f).le⟩
  obtain ⟨t,k⟩ := intermediate_value_univ a b (c_sign d p r) z
  obtain ⟨_,q,w,c⟩ := v t
  have j := separated_sign w c (n _)
  exact (Spot.discrete w.1).elim (fun u => (j.1 u).ne k) (fun u => (j.2 u).ne' k)
end
end KnotRoundTrip.Next.Offset
