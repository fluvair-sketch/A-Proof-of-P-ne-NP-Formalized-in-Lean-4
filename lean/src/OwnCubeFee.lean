import OwnCubePages
import OwnCubeLastRead

/-! Time on the explicit facet, distinct from the cubic cap on
the length of the answer. The separating bit is later than the
cap, on both actual calls, but earlier than the end of the input. -/
namespace CoastlineQ.Own.Cube.Inspect
open Complexity Complexity.TM
open KnotRoundTrip.Next Feedback.Native
open FinalWeave.Cube
open Port
open scoped Classical
noncomputable section

variable {n J E j : ℕ} {A : TM j} {x : Qualified A} {y l r : W}
    {T : Finset W}

theorem rest_big {b : Board E} (p : Page A x b y) (core : Core b.page T)
    (a : l∈forcedSet b.page) (c : r∈forcedSet b.page) (ne : l≠r) :
    2^E≤(rest T l r).length := by
  have s := rest_count core a c ne
  have strict := Finset.card_lt_card (p.proper T core)
  have bound := mandatory_size b p.pivot
  omega

theorem end_of_list {p : W} {S : List W} (t : widthOK p S) {v : W}
    (len : v.length=Shore.width p) (i : Fin (Shore.width p)) :
    entry p S i.val≤(pack p (S++[v])).length := by
  have type' : widthOK p (S++[v]) := by
    intro z h
    rcases List.mem_append.mp h with m|m
    · exact t _ m
    exact (List.mem_singleton.mp m).symm ▸ len
  rw [size type',List.length_append,List.length_singleton,Nat.mul_succ,entry]
  omega

theorem expansion (high : 2*J≤n) :
    J^3≤J*2^n := by
  have hl : J≤2^J := Nat.lt_two_pow_self.le
  rw [show J^3=J*(J*J) by ring]
  refine Nat.mul_le_mul_left _ ((Nat.mul_le_mul hl hl).trans ?_)
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem later {b : Board (3*n)} (pos : 0<J) (high : 100*J≤n)
    (size : b.page.length=J*2^n) (S : List W) (many : 2^(3*n)≤S.length) (i : ℕ) :
    b.page.length^3<entry b.page S i ∧ b.page.length^4<J^3*entry b.page S i := by
  let N := b.page.length
  have exactCube : b.page.length^3=J^3*2^(3*n) := by
    rw [size,mul_pow,←pow_mul,Nat.mul_comm n 3]
  have unit : b.page.length≤Shore.width b.page+2 := by
    rw [Crossing.dim b.valid,Coast.Native.trialBitLength]
    omega
  have base : b.page.length*2^(3*n)<entry b.page S i :=
    (Nat.mul_le_mul unit many).trans_lt (by unfold entry;omega)
  have ample : J^3≤b.page.length := (expansion (J:=J) (n:=n) (by omega)).trans_eq size.symm
  constructor
  · rw [exactCube]
    exact (Nat.mul_le_mul_right _ ample).trans_lt base
  rw [show b.page.length^4=b.page.length*b.page.length^3 by ring,exactCube,
    Nat.mul_left_comm]
  exact Nat.mul_lt_mul_of_pos_left base (pow_pos pos _)

end
end CoastlineQ.Own.Cube.Inspect
#print axioms CoastlineQ.Own.Cube.Inspect.rest_big
#print axioms CoastlineQ.Own.Cube.Inspect.later
#print axioms CoastlineQ.Own.Cube.Inspect.end_of_list
