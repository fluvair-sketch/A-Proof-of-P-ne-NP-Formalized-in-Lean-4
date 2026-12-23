import HistoryMachines
import HistoryVolume

set_option maxHeartbeats 80000

/-! One sequence, every fixed decider, every displayed spatial cut,
and every binary prefix. The entire exceptional set is paid for once
per cut and machine. The loss is logarithmic in the input length. -/
namespace Elevator.Volume
open Finset KnotRoundTrip.Next Wall Elevator.History
open scoped Classical
noncomputable section
variable {k : ℕ}

def loss (k : ℕ) := 6+5*Nat.size k
def target (k : ℕ) := k^3-loss k
def Always (D : Tester) (u : Inside.Data k) :=
  ∀ (i : Fin (Inside.cuts k)) (p : Digits), p <+: binary D i u →
    2^target k < (survivors (binary D i) p).card * 2^p.length

theorem loss_bound (big : 6≤k) : loss k ≤ k^3/2 := by
  have base : 36*k ≤ k^3 := by
    have t := Nat.mul_le_mul_right k (Nat.pow_le_pow_left big 2)
    rw [show 6^2=36 by decide,← Nat.pow_succ] at t
    exact t
  have sz : Nat.size k ≤ k := Nat.size_le.mpr Nat.lt_two_pow_self
  unfold loss
  omega

theorem available (big : 6≤k) :
    k*Inside.cuts k*2^target k < 2^(k^3) := by
  have h : k*Inside.cuts k < 2^loss k := by
    rw [loss,pow_add,Nat.mul_comm 5, Nat.pow_mul]
    rw [show 2^6=64 by decide,show k*Inside.cuts k=64*k^5 by unfold Inside.cuts;ring]
    exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (Nat.lt_size_self k) (by decide)) (by decide)
  have enough := loss_bound big
  have e : loss k + target k = k^3 := by unfold target;omega
  have q := Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos (target k))
  rwa [←pow_add,e] at q

theorem row (F : Fin k → Tester) (big : 6≤k) :
    ∃ u : Inside.Data k, ∀ a, Always (F a) u := by
  let bad (a : Fin k × Fin (Inside.cuts k)) := rare (binary (F a.1) a.2) (2^target k)
  have count : (univ.biUnion bad).card < (univ : Finset (Inside.Data k)).card := by
    have h : ∑ a, (bad a).card ≤ ∑ _a : Fin k × Fin (Inside.cuts k), 2^target k :=
      sum_le_sum (fun a _ => maximal (binary (F a.1) a.2) _)
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,smul_eq_mul] at h
    rw [card_univ,Inside.population]
    exact (card_biUnion_le.trans h).trans_lt (available big)
  obtain ⟨u,_,e⟩ := exists_mem_notMem_of_card_lt_card count
  exact ⟨u,fun a i p sub => uniform _ _ (fun r => e
    (mem_biUnion.mpr ⟨(a,i),mem_univ _,r⟩)) sub⟩

theorem family (F : ℕ → Tester) :
    ∃ x : ∀ k, Inside.Data k, ∀ a k : ℕ, 6≤k → a<k → Always (F a) (x k) := by
  have each (k : ℕ) : ∃ u : Inside.Data k, ∀ a : ℕ, 6≤k → a<k → Always (F a) u := by
    by_cases big : 6≤k
    · obtain ⟨u,h⟩ := row (fun i : Fin k => F i.val) big
      exact ⟨u,fun a _ p => h ⟨a,p⟩⟩
    · exact ⟨fun _ => false,fun _ p => (big p).elim⟩
  choose x h using each
  exact ⟨x,fun a k => h k a⟩

theorem all_machines :
    ∃ x : ∀ k, Inside.Data k, ∀ c : Good, ∃ K, ∀ k≥K, 6≤k ∧ Always (canonical c) (x k) := by
  by_cases ex : Nonempty Good
  · let _ := History.codes
    let _ := ex
    obtain ⟨f,onto⟩ := exists_surjective_nat Good
    obtain ⟨x,p⟩ := family (fun i => canonical (f i))
    refine ⟨x,fun c => ?_⟩
    obtain ⟨a,rfl⟩ := onto c
    exact ⟨a+6,fun k e => ⟨by omega,p a k (by omega) (by omega)⟩⟩
  · exact ⟨fun _ _ => false,fun c => (ex ⟨c⟩).elim⟩

end
end Elevator.Volume
#print axioms Elevator.Volume.available
#print axioms Elevator.Volume.all_machines
