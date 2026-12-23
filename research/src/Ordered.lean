import OwnCostFloor

/-! A local version of the ordered comparison in B54. The predecessor
may depend on the witness. Fees are local to nodes and need not be
monotone. No program deciding either language on all words is assumed. -/
namespace CoastlineQ.Own.Contest.Ordered
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open scoped Classical
noncomputable section
variable {j : ℕ} {A : TM j} {d t B : ℕ} {f : Cfg j A.Q}

/-- These are facts about one actual run and its label, before qualification. -/
structure AtPage (A : TM j) (d t : ℕ) (f : Cfg j A.Q) : Prop where
  pos : 0 < t
  run : A.reachesIn t (A.initCfg (Shore.page A d)) f
  halt : A.halted f
  head : f.input.head = 1
  label : Printed A d t

/-- A genuine ONE rules out every budget. No verdict about any other
packet enters this step. -/
theorem anchor (p : AtPage A d t f) (yes : f.output.cells 1 = Γ.one) :
    ¬job B (Shore.page A d) :=
  impossible A d p.pos p.run p.halt p.head p.label yes

/-- In a nonempty set of positive challenges there is an actual non-ONE
run whose challenge cannot move to any strictly lower rank. -/
theorem obstruction {ι : Type} {a s b rank : ι → ℕ} {endAt : ι → Cfg j A.Q}
    (p : ∀ i, AtPage A (a i) (s i) (endAt i))
    (pos : ∃ i, job (b i) (Shore.page A (a i))) :
    ∃ i, (endAt i).output.cells 1 ≠ Γ.one ∧ job (b i) (Shore.page A (a i)) ∧
      ∀ k, rank k < rank i → ¬job (b k) (Shore.page A (a k)) := by
  let R (n : ℕ) := ∃ i, rank i = n ∧ job (b i) (Shore.page A (a i))
  have nonempty : ∃ n, R n := by
    obtain ⟨i,h⟩ := pos
    exact ⟨rank i,i,rfl,h⟩
  obtain ⟨i,eq,h⟩ := Nat.find_spec nonempty
  refine ⟨i,fun yes => anchor (p i) yes h,h,fun k lt hk => ?_⟩
  exact Nat.not_le_of_lt (lt.trans_eq eq) (Nat.find_min' nonempty ⟨k,rfl,hk⟩)

theorem descent {ι : Type} {a s b rank : ι → ℕ} {endAt : ι → Cfg j A.Q}
    (p : ∀ i, AtPage A (a i) (s i) (endAt i))
    (move : ∀ i, (endAt i).output.cells 1 ≠ Γ.one →
      job (b i) (Shore.page A (a i)) →
      ∃ k, rank k < rank i ∧ job (b k) (Shore.page A (a k))) :
    ∀ i, ¬job (b i) (Shore.page A (a i)) := by
  intro i hi
  obtain ⟨u,v,w,low⟩ := obstruction (b:=b) (rank:=rank) p ⟨i,hi⟩
  obtain ⟨k,lt,h⟩ := move u v w
  exact low k lt h

/-- The one-sided transfer is needed only at non-ONE runs. -/
theorem from_no (p : AtPage A d t f) (neg : f.output.cells 1 ≠ Γ.one)
    (bill : (Shore.page A d).length^3 ≤ B) (no : ¬job B (Shore.page A d)) :
    Outcome A d t B := by
  have size : (Tag.select (Shore.page A d)).length = Shore.width (Shore.page A d) := by
    rw [p.label.row,Tag.length,Shore.packet_length]
  have outside := mt (includes bill size) no
  obtain ⟨z,r,h,_⟩ := Finish.exact_run A d p.pos p.run p.halt p.head
  exact ⟨no,outside,p.label.room,⟨z,r,h⟩,f,p.run,p.halt,iff_of_false outside neg⟩

/-- One sharp alternative. A single rejection and the absence of the
local challenge imply qualification, a common late query and a time bill.
The constants are fixed before the run, the budget and the partner. -/
theorem local_cost (norm : Reset.marked A) :
    ∃ K H N : ℕ, 0 < K ∧ ∀ d ≥ H, N ≤ (Shore.page A d).length →
      ∀ t (f : Cfg j A.Q) B, AtPage A d t f → f.output.cells 1 ≠ Γ.one →
      t ≤ 2^((Shore.page A d).length / 128) → (Shore.page A d).length^3 ≤ B →
      ¬job B (Shore.page A d) →
      (∃ x : Qualified A, x.val = d ∧ Lock A x (last A d t-5) B) ∧
      B < (K*((Shore.page A d).length+t+1))^2 := by
  obtain ⟨u,v,rep⟩ := Motion.eventual (Physical.model A).predict
  obtain ⟨H,wide⟩ := Qualify.wide A
  obtain ⟨N,get⟩ := lock A norm
  refine ⟨Plain.price A u v,H,max N u,by unfold Plain.price Plain.coeff; positivity,?_⟩
  intro d hd n t f B p neg speed bill no
  obtain ⟨large,start⟩ := max_le_iff.mp n
  have ok := from_no p neg bill no
  let x : Qualified A := ⟨d,wide d hd t f speed p.run p.halt (iff_of_false ok.original neg)⟩
  have held := get x t B large p.label ok
  exact ⟨⟨x,rfl,held⟩,price_one A x norm.1 rep start held p.run p.halt⟩

/-- Above the trace bill, there is a witness at x and none at a ONE
partner, even if the partner's budget is set independently. -/
theorem broken_edge (norm : Reset.marked A) :
    ∃ K H N : ℕ, 0 < K ∧ ∀ d ≥ H, N ≤ (Shore.page A d).length →
      ∀ t (f : Cfg j A.Q) B, AtPage A d t f → f.output.cells 1 ≠ Γ.one →
      t ≤ 2^((Shore.page A d).length / 128) → (Shore.page A d).length^3 ≤ B →
      (K*((Shore.page A d).length+t+1))^2 ≤ B →
      ∀ e s (g : Cfg j A.Q) D, AtPage A e s g → g.output.cells 1 = Γ.one →
        job B (Shore.page A d) ∧ ¬job D (Shore.page A e) := by
  obtain ⟨K,H,N,k,cost⟩ := local_cost norm
  refine ⟨K,H,N,k,?_⟩
  intro d hd n t f B p neg speed bill cheap e s g D q one
  refine ⟨?_,anchor q one⟩
  by_contra no
  exact Nat.not_le_of_lt (cost d hd n t f B p neg speed bill no).2 cheap

end
end CoastlineQ.Own.Contest.Ordered
#print axioms CoastlineQ.Own.Contest.Ordered.anchor
#print axioms CoastlineQ.Own.Contest.Ordered.obstruction
#print axioms CoastlineQ.Own.Contest.Ordered.descent
#print axioms CoastlineQ.Own.Contest.Ordered.from_no
#print axioms CoastlineQ.Own.Contest.Ordered.local_cost
#print axioms CoastlineQ.Own.Contest.Ordered.broken_edge
