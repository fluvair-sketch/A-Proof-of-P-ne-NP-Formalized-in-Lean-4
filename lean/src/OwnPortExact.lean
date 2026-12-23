import OwnPortCharge
import OwnPortSource

/-! Apply the two external bills to honest complete response
machines. At any chosen deadline, an emitted row is already correct.
An unfinished row is paid on the other port. The resulting equality
is sharp even if the two ports are both nonempty. -/
namespace CoastlineQ.Own.Port.Board
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next
open PNP.Replay PNP.ArithmeticTransfer
open PNP.Weaving (Supply)
open Needle (Bits Probe)
open scoped Classical
noncomputable section

variable {E n k : ℕ} {σ : Type} (b : Board E) (P : Probe σ Bits) (t : ℕ)

def Answers := ∀ i, ∃ t, b.answer P t i=some (b.row i)

def paid := (b.misses P t)ᶜ

theorem correct (ok : b.Answers P) (i : Slot E) :
    b.answer P t i=none ∨ b.answer P t i=some (b.row i) := by
  cases e : b.answer P t i with
  | none => exact .inl rfl
  | some y =>
    obtain ⟨u,hit⟩ := ok i
    have a := P.frozen e (le_max_left t u)
    have c := P.frozen hit (le_max_right t u)
    exact .inr (a.symm.trans c)

theorem matched (i : Slot E) : i∈b.paid P t ↔ b.answer P t i=some (b.row i) := by
  simp [paid,misses]

theorem matrix (ok : b.Answers P) : b.prediction P t=diag (b.paid P t) := by
  ext i j
  simp only [prediction,Matrix.of_apply,mark,diag,b.matched]
  rcases b.correct P t ok i with h|h
  · simp [h]
  simp [h,b.distinct.eq_iff]

theorem mass : (b.misses P t).card+(b.paid P t).card=2^E := by
  simpa only [paid,Slot,Fintype.card_fin] using Finset.card_add_card_compl (b.misses P t)

theorem shifted {F : Bits → Bits} {U : ℕ → ℕ} (M : TM k)
    (audit : Coast.uniformRow Shore.dom Shore.body Shore.width F) (time : M.ComputesInTime F U)
    (i : Slot E) :
    b.answer (Needle.skip M b.page) (U (2*b.page.length+2+b.base.length)-(2*b.page.length+3)) i =
      some (b.row i) := by
  have eq := Needle.computes_at M b.page time (b.codes i).encode
  rw [pair_length,(b.single i).1,b.forced audit i] at eq
  exact eq

theorem honest {F : Bits → Bits} {U : ℕ → ℕ} (M : TM k)
    (audit : Coast.uniformRow Shore.dom Shore.body Shore.width F)
    (time : M.ComputesInTime F U) :
    b.Answers (Needle.skip M b.page) := fun i => ⟨_,b.shifted M audit time i⟩

variable (b : Board (3*n)) (s : Supply)

theorem exact (ok : b.Answers P) :
    ∃ u : Joint s n, u.run=b.replay P t ∧ (∀ q, u.precise q) ∧
      (∀ q, u.first.price q=q*(b.misses P t).card) ∧
      (∀ q, u.second.price q=q*(b.paid P t).card) ∧
      ∀ q, u.charge q=q*2^(3*n) := by
  have right := (b.shared P t).trans (b.matrix P t ok)
  have left := b.difference P t s
  rw [b.identity,b.matrix P t ok,diag_compl,paid,compl_compl] at left
  obtain ⟨a,ag,al,x⟩ := diag_bill _ left
  obtain ⟨c,cg,cl,y⟩ := diag_bill _ right
  refine ⟨⟨b.replay P t,a,c⟩,rfl,exact_joint s _ a c ag al cg cl,x,y,fun q => ?_⟩
  change a.price q+c.price q=_
  rw [x,y,←Nat.mul_add,b.mass]

theorem saturated (ok : b.Answers P) (hn : 0<n) {q : ℕ} (hq : 4*(3*n)≤q) :
    IsLeast {v : ℕ | ∃ u : Joint s n, u.run=b.replay P t ∧ u.precise q ∧ u.charge q=v}
      (q*2^(3*n)) := by
  obtain ⟨u,e,precise,_,_,cost⟩ := b.exact P t s ok
  refine ⟨⟨u,e,precise q,cost q⟩,?_⟩
  rintro v ⟨a,_,h,rfl⟩
  exact joint_lower a hn hq h

include s in
theorem time_lower {F : Bits → Bits} {U : ℕ → ℕ} (M : TM k)
    (audit : Coast.uniformRow Shore.dom Shore.body Shore.width F)
    (time : M.ComputesInTime F U) (hn : 0<n) :
    2*b.page.length+2+2^(3*n)≤U (2*b.page.length+2+b.base.length) := by
  let P := Needle.skip M b.page
  let T := U (2*b.page.length+2+b.base.length)-(2*b.page.length+3)
  have done : b.misses P T=∅ := by
    ext i
    simp only [misses,Finset.mem_filter,Finset.mem_univ,Finset.notMem_empty,true_and]
    exact iff_of_false (not_not.mpr (b.shifted M audit time i)) id
  have low := b.diagonal_cost P T s hn
  rw [done,Finset.card_empty] at low
  have big := Nat.one_lt_two_pow (by omega : 3*n≠0)
  unfold T at low
  omega

end
end CoastlineQ.Own.Port.Board
#print axioms CoastlineQ.Own.Port.Board.exact
#print axioms CoastlineQ.Own.Port.Board.saturated
#print axioms CoastlineQ.Own.Port.Board.time_lower
