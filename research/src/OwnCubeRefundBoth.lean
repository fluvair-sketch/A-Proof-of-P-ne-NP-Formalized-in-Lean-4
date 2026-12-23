import OwnCubeRefundProduct
import OwnCubeRefundInvoice

/-! Use the table immediately before the last bit twice and
the table immediately after it with negative sign. The same
calculation works without a branch on the SAT answer. On a
negative instance it already equals I. On a positive instance
the first square is I + 4(M-1)J and each further square gains
exactly one binary place. -/
namespace CoastlineQ.Own.Cube.OriginCut.Refund
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open PNP.Determinant (Dyadic Divisible)
open Pairs (Input)
open IndexSAT

variable {p : Bits} {n E q : ℕ}
    (s : Supply) (P : Pairs p n) (z : Bits) (f : Slot E → Input n)

def driver := answers s P z f (n+n)+changeAtEnd s P z f

theorem formula_driver :
    driver s P z f=answers s P z f (n+n)+answers s P z f (n+n)-answers s P z f (n+n+1) := by
  rw [driver,changeAtEnd];abel

theorem start_positive (inj : Function.Injective f) (sat : z∈Complexity.SAT.language) :
    driver s P z f=(allOn E+allOn E)-1 := by
  rw [formula_driver,before s P z f inj,final s P z f inj,ite_eq_left sat]

theorem start_negative (inj : Function.Injective f) (no : z∉Complexity.SAT.language) :
    driver s P z f=1 := by
  rw [driver,before s P z f inj,raw s P z f inj,ite_eq_right no,ite_eq_right no,add_zero]

theorem start_squared (inj : Function.Injective f) (sat : z∈Complexity.SAT.language) :
    pulse (driver s P z f) 1=base E (4*(2^E-1)) := by
  rw [pulse,pulse,start_positive s P z f inj sat,sub_mul,one_mul,mul_sub,mul_one,
    add_mul,mul_add,all_mul,base]
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_one,Int.cast_ofNat]
  ring

theorem strong (inj : Function.Injective f) (sat : z∈Complexity.SAT.language)
    (wide : 2≤E) (bits : 2≤q) :
    AtLevel (pulse (driver s P z f) (q-1)) q := by
  induction q,bits using Nat.le_induction with
  | base =>
    refine ⟨2^(E-1)-1,?_⟩
    rw [show (2:ℕ)-1=1 from rfl,start_squared s P z f inj sat]
    have eq : (2:ℤ)^E=2^(E-1)*2 := by
      rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤E)]
    congr 1
    rw [eq];ring
  | succ k bound ih =>
    have eq : Nat.succ k-1=(k-1)+1 := by omega
    rw [eq,pulse]
    exact again wide ih

theorem integer_I (E : ℕ) : Dyadic 0 (1 : Square E) := by
  intro i j
  exact ⟨if i=j then 1 else 0,by by_cases h : i=j <;> simp [Matrix.one_apply,h]⟩

theorem deliver (inj : Function.Injective f)
    (wide : 2≤E) (bits : 2≤q) :
    let X := pulse (driver s P z f) (q-1)
    Dyadic 0 X ∧ Divisible q (1-X) ∧
      (Divisible (q+1) (1-X) ↔ z∉Complexity.SAT.language) ∧
      X.rank=2^E ∧ (halves X).rank=2^E ∧ halves X+halves X=X := by
  let X := pulse (driver s P z f) (q-1)
  have main : Dyadic 0 X ∧ Divisible q (1-X) ∧
      (Divisible (q+1) (1-X) ↔ z∉Complexity.SAT.language) := by
    by_cases sat : z∈Complexity.SAT.language
    · obtain ⟨yes,no,clear⟩ := exact_digit (strong s P z f inj sat wide bits)
      exact ⟨clear,yes,iff_of_false no (not_not.mpr sat)⟩
    have quiet : X=1 := by unfold X;rw [power,start_negative s P z f inj sat,one_pow]
    rw [quiet,sub_self]
    have zero (m : ℕ) : Divisible m (0 : Square E) := fun _ _ => ⟨0,by simp⟩
    exact ⟨integer_I _,zero q,iff_of_true (zero _) sat⟩
  have eq : halves X+halves X=X := by
    rw [halves,←add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul]
  have low : Dyadic 1 (halves X) := by
    intro i j
    obtain ⟨k,h⟩ := main.1 i j
    refine ⟨k,?_⟩
    change (2:ℝ)^1*((1/2:ℝ)*X i j)=_
    rw [←h];ring
  have d : Divisible 1 (1-X) := reduce_power main.2.1 (by omega)
  have rank := half low (show Divisible 1 (1-(halves X+halves X)) by rw [eq];exact d)
  exact ⟨main.1,main.2.1,main.2.2,parity main.1 d,rank.1,eq⟩

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.formula_driver
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.start_squared
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.strong
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.deliver
