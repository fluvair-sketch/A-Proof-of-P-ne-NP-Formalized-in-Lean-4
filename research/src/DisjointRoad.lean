import DisjointEnds

/-! Read a tag at all the intermediate vertices by selecting
only current raw data and the two pairs of clause auxiliaries.
There is no hidden path index available to the reader. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section
variable {i j n k t : ℕ} {r h b d : Bool} {u v a : TotalAssignment} {ρ : ℕ → Bool}
  {R : Bits → Bits} {x y z : Bits}

open Fibre (Slot peak ok)
variable {a₀ a₁ : Data} {W Z : Table} {f : TotalAssignment → Bool}

theorem end_reads (e : 0<n) (d b : Bool) : tagged n ρ (endAt n ρ d b) := by
  intro i l
  rw [label,endAt,hit (sites l).1,hit (sites l).2.1,word e l,
    contains (sites l).1,contains (sites l).2.1,endTable]
  cases d <;> cases forward i <;> cases ρ i <;> rfl

theorem end_clear (n : ℕ) (d : Bool) (ρ : Data) :
    holds n ρ (dataAt (limit n d)) (endTable d ρ) := by
  intro i l
  rw [contains (sites l).1,contains (sites l).2.1,endTable]
  cases d <;> cases forward i <;> cases ρ i <;> rfl
theorem near_end (n : ℕ) (d : Bool) (ρ : Data) :
    Chambers.near (endAt n ρ d true) (endAt n ρ d false) := by
  refine ⟨B n,fun i k => ?_⟩
  simp only [endAt,state,sourceState,Function.update_of_ne k]

theorem enter (e : 0<n) (h : hold n ρ f) (d : Bool) :
    f (endAt n ρ d true)=f (endAt n ρ d false) := by
  have v := lift (actual (ρ:=ρ) (d:=d) e)
  rw [equal_upper e] at v
  exact h.2 _ _ ⟨v,end_reads e _ _,literal⟩ (access e (end_clear _ _ _)) (near_end _ _ _)

theorem from_first (e : 0<n) (h : hold n ρ f) :
    f (endAt n ρ false true)=f (state n false (dataAt 0) (station ρ 0)) := by
  let V : Table := fun i => fill (ρ i)
  let W : Table := fun i => hand (forward i) (ρ i)
  have k : sameBox n ρ (dataAt 0) (endTable false ρ) V :=
    fun i _ => (initial (forward i) (ρ i)).1
  have u : sameBox n ρ (dataAt 0) V W :=
    fun i _ => (initial (forward i) (ρ i)).2.1
  have p : sameBox n ρ (dataAt 0) W (station ρ 0) :=
    fun i _ => (initial (forward i) (ρ i)).2.2
  exact (enter e h false).trans ((across e h k).trans ((across e h u).trans (across e h p)))

theorem to_last (e : 0<n) (h : hold n ρ f) :
    f (state n false (dataAt (2*n+1)) (station ρ (2*n+1)))=f (endAt n ρ true true) := by
  let V : Table := fun i => cleared (forward i) (ρ i)
  have k : sameBox n ρ (dataAt (2*n+1)) (station ρ (2*n+1)) V := by
    intro i l
    obtain ⟨p,q,_⟩ := sites l
    rw [station,show dataAt (2*n+1) (src i)=true from decide_eq_true (Nat.lt_succ_of_le p),show dataAt (2*n+1) (dst i)=true from decide_eq_true (Nat.lt_succ_of_le q)]
    exact (final (forward i) (ρ i)).1
  have u : sameBox n ρ (dataAt (2*n+1)) V (endTable true ρ) := by
    intro i l
    obtain ⟨p,q,_⟩ := sites l
    rw [show dataAt (2*n+1) (src i)=true from decide_eq_true (Nat.lt_succ_of_le p),show dataAt (2*n+1) (dst i)=true from decide_eq_true (Nat.lt_succ_of_le q)]
    exact (final (forward i) (ρ i)).2
  exact (across e h k).trans ((across e h u).trans (enter e h true).symm)

theorem path (e : 0<n) (h : hold n ρ f) :
    f (endAt n ρ false true)=f (endAt n ρ true true) :=
  (from_first e h).trans ((transit e h (2*n+1)).trans (to_last e h))

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
