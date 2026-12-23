import OwnContest
import OwnWideQual
import OwnSelectLift

/-! Rejecting a selected challenge can itself be the decision
problem. This gives a single adversarial time, fixed before a circuit
is selected. The machine solves the auxiliary problem on all inputs;
agreement with the original Q will be proved on the tagged inputs. -/
namespace CoastlineQ.Own.Contest
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits)
open Quant
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) (d : ℕ) {t B : ℕ}

theorem includes {z : Bits} (big : z.length^3≤B) (len : (Tag.select z).length=Shore.width z)
    (yes : z∈Shore.Q) : job B z := by
  obtain ⟨u,c,l,q⟩ := (Shore.original _).mp yes
  exact ⟨u,c,l.trans big,fun r n _ => ((Shore.applies _ _ _).mp (q r n)).2,
    .inl ((Shore.applies _ _ _).mp (q _ len)).2⟩

def question (B : ℕ → ℕ) : Language := {z | job (B z.length) z}

def penalty (n cost : ℕ) := 16384*(cost+(n+1)^2)

structure Outcome (A : TM j) (d t B : ℕ) : Prop where
  no : ¬job B (Shore.page A d)
  original : Shore.page A d∉Shore.Q
  small : last A d t≤(Select.packet A d).d
  path : ∃ z, (machine A).toTM.reachesIn (last A d t) (Select.packet A d).cfg z ∧
    (machine A).toTM.halted z
  official : ∃ f, A.reachesIn t (A.initCfg (Shore.page A d)) f ∧ A.halted f ∧
      (Shore.page A d∈Shore.Q ↔ f.output.cells 1=Γ.one)

theorem win {T L : ℕ → ℕ} (run : Pace.Exact (question L) A T)
    (b : (Shore.page A d).length^3≤L (Shore.page A d).length)
    (label : Printed A d (T (Shore.page A d).length)) :
    Outcome A d (T (Shore.page A d).length) (L (Shore.page A d).length) := by
  obtain ⟨f,r,h,one,yes,no⟩ := run (Shore.page A d)
  have pos : 0<T (Shore.page A d).length := by
    by_contra! early
    rw [Nat.eq_zero_of_le_zero early] at r
    have z := TM.reachesIn_zero_iff.mp r
    rw [←z] at one
    exact Nat.zero_ne_one one
  have bad : ¬job (L (Shore.page A d).length) (Shore.page A d) :=
    fun v => impossible A d pos r h one label (yes v) v
  have size : (Tag.select (Shore.page A d)).length=Shore.width (Shore.page A d) := by
    rw [label.row,Tag.length,Shore.packet_length]
  have outside := mt (includes b size) bad
  obtain ⟨z,p,u,_⟩ := Finish.exact_run A d pos r h one
  exact ⟨bad,outside,label.room,⟨z,p,u⟩,f,r,h,iff_of_false outside
    (by rw [no bad];decide)⟩

theorem fail_one (label : Printed A d t) (done : Outcome A d t B) (c : Bits)
    (length : c.length≤B) (base : passes (Shore.page A d) c) :
    Shore.rawTest (Shore.page A d) c (Tag.row (Shore.span A d) (Tag.finish A (last A d t)))≠[true] ∧
      ¬Select.absent c (Tag.probe (Shore.page A d)) := by
  have dom : Shore.page A d∈Shore.dom := NativeSafety.uniformCompactDomain_own A d
  have w := fun m => done.no ⟨dom,c,length,base,m⟩
  rw [←label.row]
  exact ⟨fun m => w (.inl m),fun m => w (.inr m)⟩

theorem force (label : Printed A d t) (done : Outcome A d t B)
    (C : RawCircuit) (ok : candidate (Select.packet A d) C)
    (price : penalty (Shore.page A d).length C.encode.length≤B) :
    Binary.observe C (Time.word A (Shore.page A d).length (last A d t-5))=true := by
  obtain ⟨G,cost,all,same⟩ := Select.lift A d C ok
  have hit := (fail_one A d label done G.encode (cost.trans price) all).2
  rw [Select.absent_iff,label.question] at hit
  have seen : inv (Select.packet A d) G (last A d t-5) (Park.header A)
      (high (verdictAddr j)) ink=true := Bool.eq_true_of_not_eq_false hit
  have answer := (same (last A d t-5) (Park.header A) (high (verdictAddr j)) ink (laws A).liveHi).symm.trans seen
  change Binary.observe C (Coast.Native.query (machine A) (Shore.span A d) (last A d t-5)
    (Park.header A) (high (verdictAddr j)) ink)=true at answer
  rw [Shore.time_level] at answer
  exact answer

theorem compatible {x : Qualified A} (eq : x.val=d) :
    Own.packet A x=Select.packet A d := by
  subst d
  rw [Select.packet,Shore.time_level]
  rfl

end
end CoastlineQ.Own.Contest
#print axioms CoastlineQ.Own.Contest.win
#print axioms CoastlineQ.Own.Contest.force
