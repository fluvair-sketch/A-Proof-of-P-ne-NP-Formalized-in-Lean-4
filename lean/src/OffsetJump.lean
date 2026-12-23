import OffsetMoving

/-! Finite, arbitrarily discontinuous recalibration. The old error,
new error and single observed jump must cover one full unit on
each of two actual coordinates at the same step. Conversely the
two scalar conditions suffice, even with zero budgets elsewhere. -/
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

def possible (d : Bool) (r s v : Space) :=
  ∀ i, watched d i → 1≤r i+s i+v i
def across (d : Bool) (u : W) (r s v : Space) :=
  ∃ l∈fiber d u 0, ∃ h∈fiber d u 0, l 2=0 ∧ h 2=1 ∧
    ∃ p q, unit p ∧ unit q ∧ near r p l ∧ near s q h ∧ near v p q

theorem pair (d : Bool) (e : Spot.on u) :
    ∃ l∈fiber d u 0, ∃ h∈fiber d u 0,
      l 2=0 ∧ h 2=1 ∧ ∀ i, ¬watched d i → l i=h i := by
  obtain ⟨h,a,v⟩ := Spot.high_point d e
  obtain ⟨l,k,w,z⟩ := (prism (lower a) d).1
  refine ⟨l,k,h,a,w,v,fun i b => ?_⟩
  have f : i≠idx d := fun t => b (.inr t)
  rw [z i f (fun t => b (.inl t)),shear,ite_eq_right f]

variable {v l h : Space}
theorem necessary (a : l∈fiber d u y) (b : h∈fiber d u y) (f : l 2=0) (g : h 2=1)
    (e : near r p l) (m : near s q h) (t : near v p q) : possible d r s v := by
  intro i k
  have c := (abs_le.mp (e i)).2
  have u := (abs_le.mp (m i)).1
  rw [shown a k,f] at c
  rw [shown b k,g] at u
  linarith [(abs_le.mp (t i)).1]

def first (d : Bool) (l r : Space) : Space :=
  fun i => if watched d i then min 1 (r i) else l i
def second (d : Bool) (l r s : Space) : Space :=
  fun i => if watched d i then max (min 1 (r i)) (1-s i) else l i

theorem possible_iff (d : Bool) (e : Spot.on u)
    (a : ∀ i, 0≤r i) (b : ∀ i, 0≤s i) (c : ∀ i, 0≤v i) :
    across d u r s v ↔ possible d r s v := by
  constructor
  · rintro ⟨l,p,h,q,f,g,_,_,_,_,k,m,t⟩
    exact necessary p q f g k m t
  intro t
  obtain ⟨l,p,h,q,f,g,k⟩ := pair d e
  have o (i) : 0≤min 1 (r i) := le_min zero_le_one (a _)
  have j (i) : max (min 1 (r i)) (1-s i)≤1 :=
    max_le (min_le_left _ _) (by linarith [b i])
  refine ⟨l,p,h,q,f,g,first d l r,second d l r s,fun i => ?_,fun i => ?_,
    fun i => ?_,fun i => ?_,fun i => ?_⟩
  · rw [first];split
    · exact ⟨o _,min_le_left _ _⟩
    exact p.1.1 _
  · rw [second];split
    · exact ⟨(o _).trans (le_max_left _ _),j _⟩
    exact p.1.1 _
  · rw [first];split
    · rename_i w
      rw [shown p w,f,sub_zero,abs_of_nonneg (o i)];exact min_le_right _ _
    simpa using a i
  · rw [second];split
    · rename_i w
      rw [shown q w,g,abs_of_nonpos (sub_nonpos.mpr (j i))]
      linarith [le_max_right (min 1 (r i)) (1-s i)]
    rename_i w;rw [k i w,sub_self,abs_zero];exact b _
  rw [first,second];split
  · rename_i w
    rw [abs_of_nonpos (sub_nonpos.mpr (le_max_left _ _))]
    have m : 1-s i≤min 1 (r i)+v i := by
      rw [←min_add_add_right]
      apply le_min <;> linarith [b i,c i,t i w]
    have u := max_le (le_add_of_nonneg_right (c i) : min 1 (r i)≤_) m
    linarith
  simpa using c i

theorem finite {n : ℕ} {X M R V : ℕ → Space}
    (a : ∀ i≤n, X i∈fiber d u y) (b : ∀ i≤n, near (R i) (M i) (X i))
    (c : ∀ i<n, near (V i) (M i) (M (i+1))) (l : X 0 2=0) (h : X n 2=1) :
    ∃ i<n, X i 2=0 ∧ X (i+1) 2=1 ∧ possible d (R i) (R (i+1)) (V i) := by
  by_contra! fail
  have k (i) (v : i≤n) : X i 2=0 := by
    induction i with
    | zero => exact l
    | succ i ih =>
      have w := ih (by omega)
      refine (Spot.discrete (a _ v).1).resolve_right fun q => ?_
      exact fail i v w q (necessary (a i (by omega)) (a _ v) w q (b i (by omega)) (b _ v) (c _ v))
  exact zero_ne_one ((k n le_rfl).symm.trans h)
end
end KnotRoundTrip.Next.Offset
