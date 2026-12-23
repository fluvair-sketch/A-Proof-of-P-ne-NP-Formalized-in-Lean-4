import TurnResult

/-! The four-bit illustration has no exact analogue at its own
price scale in the formal ledger. The empty CNF is legal, with a
single assignment on zero variables but three allowed short words.
It attains the least strictly positive self charge. -/
namespace KnotRoundTrip.Next.Tickets
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Stars (W)
open Shores (span payload SAT3)
open Thread (candidate best)
open Positive.Lap (losses in_losses miss solved probe)
open SlotSpace (root)
open scoped Classical
noncomputable section
variable {x a v y : W}

open Positive.Lap (precision)

theorem least_rank (h : x∈SAT3) : 24≤rank x := by
  have e : 1≤extra x := lt_of_le_of_lt (Nat.zero_le _) (bounds x).2
  have a : 8≤unit x :=
    Nat.pow_le_pow_right (by decide : 0<2) (show 3≤extra x+2 by omega)
  have b : 4≤base x :=
    Nat.pow_le_pow_right (by decide : 0<2) (show 2≤extra x+1 by omega)
  rw [packed]
  exact le_trans (Nat.mul_le_mul a (Nat.mul_le_mul (show 1≤assignments x from (visible _).mpr h)
    (show 3≤base x-1 by omega))) (Nat.le_add_left _ _)

theorem empty_case : assignments []=1 ∧ rank []=24 ∧ second [] Positive.self=1728 := by
  have s : ThreeSAT.Witness [] [] := by
    refine ⟨⟨[],rfl,by simp,rfl⟩,(ThreeSAT.Syntax.encode_mem_language_iff []).mpr ?_⟩
    intro c t;cases t
  have eq : fixed [] (core [])={[]} := by
    ext v
    rw [at_width,show core []=0 from rfl,List.length_eq_zero_iff,mem_singleton]
    exact and_iff_left_of_imp (fun h => h.symm ▸ s)
  have a : assignments []=1 := by rw [assignments,count,eq,card_singleton]
  have e : early []=0 := by simp [early,core]
  have h : rank []=24 := by rw [packed,e,a];rfl
  exact ⟨a,h,by rw [bill,h];rfl⟩

theorem minimum (x : W) (f : W → W) :
    (second x f=0 ∨ 1728≤second x f) ∧
    (second x f=1728 ↔ x=[] ∧ x∉solved f) := by
  have m : 72≤precision x := by unfold precision span;omega
  by_cases v : x∈solved f
  · rw [amount,ite_eq_left v];simp [v]
  rw [amount,ite_eq_right v]
  have h : 0<rank x → precision x*24≤precision x*rank x :=
    fun l => Nat.mul_le_mul_left _ (least_rank ((nonzero x).mp l))
  constructor
  · by_cases j : rank x=0
    · simp [j]
    right
    have t := h (Nat.pos_of_ne_zero j);omega
  constructor
  · intro e
    have t := h (Nat.pos_of_ne_zero (by intro z;rw [z,mul_zero] at e;contradiction))
    refine ⟨?_,v⟩
    apply List.length_eq_zero_iff.mp
    unfold precision span at *
    omega
  rintro ⟨rfl,_⟩
  rw [empty_case.2.1];rfl

end
end KnotRoundTrip.Next.Tickets
