import OwnNeedleProbeCount
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Uniform average cost by counting the unfinished legal inputs
after each possible probe count. The baseline is never included
in this sum unless it separately occurs as a legal code. -/
namespace CoastlineQ.Own.Needle
open Finset
open scoped Classical
noncomputable section

variable {σ Y : Type} {P : Probe σ Y} {D : Finset ℕ} {code : ℕ → Bits}
    {baseline : Bits} {loc : ℕ → ℕ} {ok : ℕ → Y → Prop}

private theorem count_steps (D : Finset ℕ) (cost : ℕ → ℕ) (m : ℕ) :
    (∑ t∈range m, (D.filter fun i => t<cost i).card) ≤ ∑ i∈D, cost i := by
  have eq (t : ℕ) : (D.filter fun i => t<cost i).card=
      ∑ i∈D, if t<cost i then 1 else 0 := by
    rw [sum_boole,Nat.cast_id]
  simp_rw [eq]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_boole,Nat.cast_id]
  have sub : (range m).filter (fun t => t<cost i)⊆range (cost i) :=
    fun _ h => mem_range.mpr (mem_filter.mp h).2
  exact (card_le_card sub).trans_eq (card_range _)

theorem average (data : Family D code baseline loc) (sep : Separate D ok)
    (total : solves P D code ok) :
    (D.card-1)*(D.card+2)≤2*(∑ i∈D, P.depth (code i)) := by
  by_cases small : D.card≤1
  · rw [Nat.sub_eq_zero_of_le small,zero_mul]
    exact Nat.zero_le _
  let m := D.card-1
  let cost := fun i => P.depth (code i)
  have all : (∑ _t∈range m, D.card)≤
      ∑ t∈range m, (t+(D.filter fun i => t<cost i).card) :=
    sum_le_sum (fun t h => tail_count data sep total t
      (by have l := mem_range.mp h;unfold m at l;omega))
  rw [sum_const,card_range,Nat.nsmul_eq_mul,sum_add_distrib] at all
  have bound := all.trans (Nat.add_le_add_left (count_steps D cost m) _)
  have twice := Nat.mul_le_mul_left 2 bound
  rw [Nat.mul_add,Nat.mul_comm 2 (∑ i∈range m, i),sum_range_id_mul_two] at twice
  have key : m*(D.card+2)+m*(m-1)=2*(m*D.card) := by
    rw [←Nat.mul_add,show D.card+2+(m-1)=D.card+D.card by unfold m;omega,
      Nat.mul_add,two_mul]
  change m*(D.card+2)≤2*(∑ i∈D, cost i)
  omega

/-- Direct application when the intended row is specified for
each legal index. The runtime function may be an upper bound.
For nonempty D the cost of a legal input is at least |D|-1. -/
theorem outputs (data : Family D code baseline loc)
    {target : ℕ → Y} {time : ℕ → ℕ} (inj : Set.InjOn target (↑D : Set ℕ))
    (hit : ∀ i∈D, P.answer (code i) (time i)=some (target i)) :
    (D.Nonempty → ∃ i∈D, D.card-1≤P.depth (code i) ∧ P.depth (code i)≤time i) ∧
    (D.card-1)*(D.card+2)≤2*(∑ i∈D, time i) := by
  have sep := distinct inj
  have total : solves P D code (fun i y => y=target i) :=
    fun i m => ⟨time i,target i,hit i m,rfl⟩
  have bound (i : ℕ) (m : i∈D) := (P.exact (hit i m)).1
  constructor
  · intro nonempty
    obtain ⟨i,m,l⟩ := worst data sep total nonempty
    exact ⟨i,m,l,bound i m⟩
  exact (average data sep total).trans (Nat.mul_le_mul_left 2 (sum_le_sum bound))

/-- A bounded-depth run with no correctness requirement off of D.
An answer absent at the deadline counts as an error. -/
theorem budget (data : Family D code baseline loc) {target : ℕ → Y}
    (inj : Set.InjOn target (↑D : Set ℕ)) (P : Probe σ Y) (t : ℕ) :
    (D.filter fun i => P.answer (code i) t=some (target i)).card≤t+1 := by
  apply le_trans _ (success data (distinct inj) P t)
  apply card_le_card
  intro i m
  obtain ⟨l,ans⟩ := mem_filter.mp m
  exact mem_filter.mpr ⟨l,target i,ans,rfl⟩

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.average
#print axioms CoastlineQ.Own.Needle.outputs
#print axioms CoastlineQ.Own.Needle.budget
#print axioms CoastlineQ.Own.Needle.two_long
