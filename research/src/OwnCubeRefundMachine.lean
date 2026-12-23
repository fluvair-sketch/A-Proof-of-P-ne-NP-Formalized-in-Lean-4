import OwnCubeRefundReset

/-! A closed two-register recycling operation. The machine receives
only the two existing tables. It squares the second, multiplies it
by the first, and broadcasts one off-diagonal scalar of the square.
Both next registers are computed from these products. The circuit
does not read the target identity or the SAT word at the next lap. -/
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

variable {p : Bits} {n E : ℕ} (s : Supply) (P : Pairs p n) (z : Bits) (f : Slot E → Input n)

structure Bank (E : ℕ) where
  seed : Square E
  code : Square E

def initial : Bank E := ⟨answers s P z f (n+n),driver s P z f⟩

namespace Bank
variable (a : Bank E)
def square := a.code*a.code
def cross := a.code*a.seed
def common (i j : Slot E) : Square E := Matrix.of fun _ _ => a.square i j
def output (i j : Slot E) := a.square-a.common i j
def turn (i j : Slot E) : Bank E :=
  ⟨a.cross-halves (a.common i j),a.cross+a.cross-a.square⟩

def roundsAt (i j : Slot E) : ℕ → Bank E
  | 0 => a
  | t+1 => (roundsAt i j t).turn i j

theorem regenerated {i j : Slot E} (start : a.code=a.seed+a.seed-1)
    (money : a.output i j=1) :
    a.turn i j=a ∧ halves (a.common i j)=a.cross-a.seed := by
  have next : a.cross+a.cross-a.square=a.code := by
    have rel : a.square=a.cross+a.cross-a.code := by
      change a.code*a.code=_
      calc
        _ = a.code*(a.seed+a.seed-1) := congrArg (a.code*·) start
        _ = _ := by rw [mul_sub,mul_add,mul_one];rfl
    rw [rel];abel
  have paid : a.common i j=(a.cross-a.seed)+(a.cross-a.seed) := by
    have out : a.square-a.common i j=1 := money
    calc
      _ = a.square-1 := by rw [←out];abel
      _ = (a.cross+a.cross-a.code)-1 := by rw [←next];abel
      _ = _ := by rw [start];abel
  have half : halves (a.common i j)=a.cross-a.seed := by
    rw [paid,halves,←two_smul ℝ (a.cross-a.seed),smul_smul,
      show (1/2:ℝ)*2=1 by norm_num,one_smul]
  refine ⟨?_,half⟩
  unfold turn
  rw [next,half,sub_sub_cancel]
end Bank

local notation "S" => initial s P z f

theorem starting (inj : Function.Injective f) : (S).code=(S).seed+(S).seed-1 := by
  change driver s P z f=answers s P z f (n+n)+answers s P z f (n+n)-1
  rw [formula_driver,final s P z f inj]

theorem scalar (inj : Function.Injective f) {i j : Slot E} (apart : i≠j) :
    (S).common i j=excess (driver s P z f) := by
  have full : (S).square=1+excess (driver s P z f) := by
    have law := restore s P z f inj
    unfold recover at law
    exact sub_eq_iff_eq_add.mp law
  ext u v
  rw [Bank.common,Matrix.of_apply,full,Matrix.add_apply,Matrix.one_apply,ite_eq_right apart,zero_add,
    surplus s P z f inj]
  split <;> simp [allOn]

theorem restart (inj : Function.Injective f) {i j : Slot E} (apart : i≠j) :
    (S).output i j=1 ∧ (S).turn i j=S ∧ halves ((S).common i j)=(S).cross-(S).seed := by
  have supply : (S).output i j=1 := by
    rw [Bank.output,scalar s P z f inj apart]
    exact restore s P z f inj
  exact ⟨supply,(S).regenerated (starting s P z f inj) supply⟩

theorem cycles (inj : Function.Injective f) {i j : Slot E} (apart : i≠j) (t : ℕ) :
    (S).roundsAt i j t=S ∧ ((S).roundsAt i j t).output i j=1 := by
  obtain ⟨first,again,_⟩ := restart s P z f inj apart
  have hold : (S).roundsAt i j t=S := by
    induction t with
    | zero => rfl
    | succ t ih => rw [Bank.roundsAt,ih,again]
  exact ⟨hold,by rw [hold];exact first⟩

theorem income (inj : Function.Injective f) {i j : Slot E} (apart : i≠j) :
    (S).square i j=(if z∈Complexity.SAT.language then 4*((2:ℝ)^E-1) else 0) ∧
    (S).square i i=(S).square i j+1 := by
  have common := scalar s P z f inj apart
  have value := congrArg (fun A : Square E => A i j) common
  change (S).square i j=excess (driver s P z f) i j at value
  have paid := (restart s P z f inj apart).1
  have paidAt := congrArg (fun A : Square E => A i i) paid
  simp only [Bank.output,Bank.common,Matrix.sub_apply,Matrix.of_apply,Matrix.one_apply,
    ite_true] at paidAt
  refine ⟨?_,by rw [add_comm];exact sub_eq_iff_eq_add.mp paidAt⟩
  rw [value,surplus s P z f inj]
  split <;> simp [allOn]

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.Bank.regenerated
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.scalar
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.restart
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.cycles
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.income
