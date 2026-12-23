import WallFrontier

/-!
Choose an entire family of solvers first. One and the same
diagonal input is costly for all of them, simultaneously on every
cut, even when the number of programs is exponential in k^3.
The eventual sequence is existential, with no assumed fast sampler.
-/
namespace Elevator.Wall
open Complexity Finset KnotRoundTrip.Next PNP.ClockBridge
open scoped Classical
noncomputable section

structure Tester where
  tapes : ℕ
  tm : TM tapes
  T : ℕ → ℕ
  S : ℕ → ℕ
  exact : tm.DecidesInTimeSpace Circuit.closed T S

namespace Tester
variable (D : Tester) (k : ℕ)
def P := Multiple.single D.tm (D.S (N k))
def b := Multiple.exponent D.tm (D.S (N k))
def time := (actual D.exact k).choose
theorem sound : Exact (P D k) (time D k) := (actual D.exact k).choose_spec.1
theorem physical (u : Inside.Data k) (j : ℕ) :
    Horizontal.stopped D.tm (input u u) j ↔ j=time D k u :=
  (actual D.exact k).choose_spec.2.1 u j
theorem bits : (P D k).states≤2^(b D k) :=
  (Nat.le_succ _).trans (Multiple.width D.tm _)
theorem positive : 0<b D k := by
  unfold b Multiple.exponent
  have a : 0<(D.S (N k)+2)*(D.tapes+1) := Nat.mul_pos (by omega) (by omega)
  rw [Nat.mul_assoc 3];omega

def r := (k^3/2)/(b D k)
def Hard (u : Inside.Data k) :=
  (∀ i, k^3 < 2*b D k*cost (P D k) (time D k) i u) ∧
  (∀ i q, q≤r D k → ∃! j, barrier (P D k) (time D k) u i q j) ∧
  ∀ j, Horizontal.stopped D.tm (input u u) j → 32*k^7<b D k*j

theorem exceptional (pos : 0<k) :
    ∃ bad : Finset (Inside.Data k), bad.card ≤ Inside.cuts k * 2^(k^3/2) ∧ ∀ u∉bad, Hard D k u := by
  obtain ⟨bad,cap,p⟩ := sparse (sound D k) (r D k)
  have price : b D k*r D k≤k^3/2 := Nat.mul_div_le _ _
  have inc : k^3/2 < b D k * (r D k+1) := by
    by_contra! e
    have a : r D k+1 ≤ k^3/2/(b D k) := (Nat.le_div_iff_mul_le (positive D k)).mpr
      ((Nat.mul_comm _ _).trans_le e)
    unfold r at a;omega
  have cheap := (Nat.pow_le_pow_left (bits D k) (r D k)).trans
    ((pow_mul _ _ _).symm.trans_le
      (Nat.pow_le_pow_right (show 0<2 by decide) price))
  refine ⟨bad,cap.trans (Nat.mul_le_mul_left _ cheap),fun u v => ?_⟩
  obtain ⟨high,ticks,all⟩ := p u v
  refine ⟨fun i => ?_,all,fun j halt => ?_⟩
  · rw [Nat.mul_assoc 2]
    have t := inc.trans_le (Nat.mul_le_mul_left _ (high i))
    omega
  · rw [(physical D k u j).mp halt]
    have strict : k^3 < 2*(b D k*(r D k+1)) := by omega
    have g := Nat.mul_lt_mul_of_pos_left strict
      (show 0<32*k^4 from Nat.mul_pos (by decide) (Nat.pow_pos pos))
    rw [show 32*k^4*k^3=32*k^7 by ring,
      show 32*k^4*(2*(b D k*(r D k+1)))=b D k*(Inside.cuts k*(r D k+1)) by
        unfold Inside.cuts;ring] at g
    exact g.trans_le (Nat.mul_le_mul_left _ ticks)
end Tester

theorem room {k : ℕ} (big : 6≤k) :
    2^(k^3/4)*(Inside.cuts k*2^(k^3/2)) < 2^(k^3) := by
  have lin : 36*k≤k^3 := by
    have p := Nat.mul_le_mul_right k (Nat.pow_le_pow_left big 2)
    rw [show 6^2=36 by decide,← Nat.pow_succ] at p
    exact p
  have cap : Inside.cuts k ≤ 2^(6+k*4) := by
    rw [Inside.cuts,Nat.pow_add,pow_mul,show 2^6=64 by decide]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  calc
    _ ≤ 2^(k^3/4)*(2^(6+k*4)*2^(k^3/2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ cap)
    _ < _ := by
      rw [← pow_add,← pow_add]
      apply Nat.pow_lt_pow_right (by decide : 1<2)
      omega

theorem simultaneous {A : Type} [Fintype A] (D : A → Tester) {k : ℕ}
    (big : 6≤k) (small : Fintype.card A≤2^(k^3/4)) :
    ∃ u : Inside.Data k, ∀ a, (D a).Hard k u := by
  choose bad count all using fun a => Tester.exceptional (D a) k (by omega)
  have enough : (univ.biUnion bad).card < (univ : Finset (Inside.Data k)).card := by
    rw [card_univ,Inside.population]
    have total := sum_le_sum (s:=univ) (fun i _ => count i)
    rw [sum_const,card_univ,smul_eq_mul] at total
    exact lt_of_le_of_lt (card_biUnion_le.trans (total.trans (Nat.mul_le_mul_right _ small))) (room big)
  obtain ⟨u,_,ok⟩ := exists_mem_notMem_of_card_lt_card enough
  exact ⟨u,fun a => all a u fun hit => ok (mem_biUnion.mpr ⟨a,mem_univ _,hit⟩)⟩

theorem sequence (D : ℕ → Tester) :
    ∃ x : ∀ k, Inside.Data k, ∀ a k : ℕ, 6≤k → a<k → (D a).Hard k (x k) := by
  have each (k : ℕ) : ∃ u : Inside.Data k, ∀ a : ℕ, 6≤k → a<k → (D a).Hard k u := by
    by_cases big : 6≤k
    · have small : Fintype.card (Fin k)≤2^(k^3/4) := by
        rw [Fintype.card_fin]
        have cap : 36*k≤k^3 := by
          have p := Nat.mul_le_mul_right k (Nat.pow_le_pow_left big 2)
          rw [show 6^2=36 by decide,← Nat.pow_succ] at p
          exact p
        exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
      obtain ⟨u,h⟩ := simultaneous (fun i : Fin k => D i.val) big small
      exact ⟨u,fun a _ p => h ⟨a,p⟩⟩
    · exact ⟨fun _ => false,fun _ h => (big h).elim⟩
  choose g all using each
  exact ⟨g,fun a k => all k a⟩

end
end Elevator.Wall
#print axioms Elevator.Wall.Tester.exceptional
#print axioms Elevator.Wall.simultaneous
#print axioms Elevator.Wall.sequence
