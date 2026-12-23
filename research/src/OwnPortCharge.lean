import OwnPortHistory

/-! Actual replay charges on the two ports, with the same fast
matrix on both. The two factors count uncorrected rows and distinct
responses. The accuracy requirement holds at every precision. -/
namespace CoastlineQ.Own.Port.Board
open PNP.Replay PNP.ArithmeticTransfer
open PNP.Weaving (Supply)
open Needle (Bits Probe)
open scoped Classical
noncomputable section

variable {n E : ℕ} {σ : Type} (b : Board E) (P : Probe σ Bits) (t : ℕ)

theorem right_port {Y : Square E} (eq : Y=b.prediction P t) :
    ∃ a : Bill (E:=E) Y, a.G=0 ∧ a.L=0 ∧ ∀ q, a.price q=q*labels (b.answer P t) :=
  rows_bill (b.answer P t) b.mark (fun i j => by rw [eq];rfl)

theorem left_port {X : Square E} (eq : X=b.failure-b.prediction P t) :
    ∃ a : Bill (E:=E) X, a.G=0 ∧ a.L=0 ∧ ∀ q, a.price q=q*(b.misses P t).card := by
  apply support_bill
  · intro i miss j
    have good : b.answer P t i=some (b.row i) := by simpa [misses] using miss
    rw [eq,b.identity,Matrix.sub_apply,Matrix.one_apply,prediction,Matrix.of_apply,mark,good]
    by_cases e : i=j <;> simp [b.distinct.eq_iff,e]
  rw [eq,b.identity]
  intro i j
  refine ⟨(if i=j then (1:ℤ) else 0)-b.mark (b.answer P t i) j,?_⟩
  rw [pow_zero,one_mul,Matrix.sub_apply,Matrix.one_apply,prediction,Matrix.of_apply,Int.cast_sub]
  by_cases e : i=j <;> simp [e]

theorem exact_joint (s : Supply) (r : Run (3*n))
    (a : Bill (E:=3*n) (PNP.KernelTensor.matrix s.middle n+r.F-r.Zhat))
    (c : Bill (E:=3*n) (r.Zhat-r.F))
    (ag : a.G=0) (al : a.L=0) (cg : c.G=0) (cl : c.L=0) (q : ℕ) :
    (⟨r,a,c⟩ : Joint s n).precise q := by
  constructor
  · intro i j
    refine ⟨0,?_⟩
    simp [ag,cg]
  intro i j
  simp only [al,cl,zero_add,Matrix.zero_apply,abs_zero]
  positivity

variable (b : Board (3*n)) (s : Supply)

theorem difference : PNP.KernelTensor.matrix s.middle n+(b.replay P t).F-(b.replay P t).Zhat =
    b.failure-b.prediction P t := by
  rw [←b.kernel s,←b.shared P t]
  abel

theorem joint : ∃ u : Joint s n, u.run=b.replay P t ∧
    (∀ q, u.precise q) ∧ (∀ q, u.first.price q=q*(b.misses P t).card) ∧
    (∀ q, u.second.price q=q*labels (b.answer P t)) ∧
    ∀ q, u.charge q=q*((b.misses P t).card+labels (b.answer P t)) := by
  obtain ⟨a,ag,al,first⟩ := b.left_port P t (b.difference P t s)
  obtain ⟨c,cg,cl,second⟩ := b.right_port P t (b.shared P t)
  refine ⟨⟨b.replay P t,a,c⟩,rfl,exact_joint s _ a c ag al cg cl,first,second,fun q => ?_⟩
  change a.price q+c.price q=_
  rw [first,second,Nat.mul_add]

include s in
theorem trade (hn : 0<n) :
    2^(3*n)≤(b.misses P t).card+labels (b.answer P t) := by
  obtain ⟨u,_,ok,_,_,total⟩ := b.joint P t s
  have low := joint_lower u hn (le_refl (4*(3*n))) (ok _)
  rw [total] at low
  exact Nat.le_of_mul_le_mul_left low (by omega)

include s in
theorem diagonal_cost (hn : 0<n) :
    2^(3*n)≤(b.misses P t).card+(t+1) :=
  (b.trade P t s hn).trans (Nat.add_le_add_left
    ((b.image P t).trans (Nat.succ_le_succ (b.visited_card P t))) _)

end
end CoastlineQ.Own.Port.Board
#print axioms CoastlineQ.Own.Port.Board.joint
#print axioms CoastlineQ.Own.Port.Board.trade
#print axioms CoastlineQ.Own.Port.Board.diagonal_cost
