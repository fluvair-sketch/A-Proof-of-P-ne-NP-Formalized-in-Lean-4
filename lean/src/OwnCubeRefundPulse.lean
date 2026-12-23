import OwnCubeRefundSeed

/-! Use the raw all-pairs answers, not the table which keeps
only the first candidate. The final bit leaves the diagonal
unchanged. The off-diagonal change squared recovers an exact
identity modulo two on the SAT-positive branch. -/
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

variable {p : Bits} {E n u : ℕ} (s : Supply) (P : Pairs p n)
    (z : Bits) (f : Slot E → Input n)

def allOn (E : ℕ) : Square E := Matrix.of fun _ _ => 1
def off (E : ℕ) : Square E := allOn E-1

def answers (k : ℕ) : Square E :=
  Matrix.of fun i j => if Switch.response s P (f i) (f j) z k then 1 else 0

def changeAtEnd := answers s P z f (n+n) - answers s P z f (n+n+1)

theorem unchanged (i : Slot E) :
    answers s P z f (n+n) i i=1 ∧ answers s P z f (n+n+1) i i=1 := by
  have old := (Switch.before s P (f i) (f i) z (le_refl (n+n))).mpr
    (.inl (by rw [List.take_of_length_le (IndexSAT.len _).le];exact (IndexSAT.diagonal ..).mpr rfl))
  have fin := (Switch.after s P (f i) (f i) z (Nat.lt_succ_self (n+n))).mpr rfl
  simp only [answers,Matrix.of_apply,old,fin,ite_true,and_self]

theorem final (inj : Function.Injective f) :
    answers s P z f (n+n+1)=1 := by
  ext i j
  simp only [answers,Matrix.of_apply,Switch.after s P _ _ z (Nat.lt_succ_self (n+n)),
    inj.eq_iff,Matrix.one_apply]

theorem before (inj : Function.Injective f) :
    answers s P z f (n+n)=if z∈Complexity.SAT.language then allOn E else 1 := by
  ext i j
  simp only [answers,Matrix.of_apply,Switch.before s P _ _ z (le_refl (n+n)),
    List.take_of_length_le (IndexSAT.len _).le,IndexSAT.diagonal,inj.eq_iff]
  by_cases sat : z∈Complexity.SAT.language <;> simp [sat,allOn,Matrix.one_apply]

theorem raw (inj : Function.Injective f) :
    changeAtEnd s P z f=if z∈Complexity.SAT.language then off E else 0 := by
  rw [changeAtEnd,before s P z f inj,final s P z f inj]
  split
  · rfl
  exact sub_self _

theorem all_mul (E : ℕ) :
    allOn E*allOn E=((2:ℝ)^E) • allOn E := by
  ext i j
  simp [Matrix.mul_apply,allOn,Matrix.smul_apply,Slot]

def base (E : ℕ) (j : ℤ) : Square E := 1+(j : ℝ) • allOn E

theorem kick (E : ℕ) : off E*off E=base E ((2 : ℤ)^E-2) := by
  rw [off,sub_mul,mul_sub,one_mul,mul_one,all_mul,base]
  ext i j
  simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,
    Int.cast_sub,Int.cast_pow,Int.cast_ofNat]
  ring

theorem square (E : ℕ) (j : ℤ) :
    base E j*base E j=base E (2*j+2^E*j^2) := by
  unfold base
  rw [add_mul,one_mul,mul_add,mul_one,smul_mul_assoc,mul_smul_comm,all_mul]
  ext i l
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Int.cast_add,Int.cast_pow,
    Int.cast_mul,Int.cast_ofNat]
  ring

def pulse (X : Square E) : ℕ → Square E
  | 0 => X
  | k+1 => pulse X k * pulse X k

theorem power (X : Square E) (k : ℕ) : pulse X k=X^(2^k) := by
  induction k with
  | zero => simp [pulse]
  | succ k ih => rw [pulse,ih,pow_succ,pow_mul,pow_two]

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.unchanged
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.raw
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.kick
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.square
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.power
