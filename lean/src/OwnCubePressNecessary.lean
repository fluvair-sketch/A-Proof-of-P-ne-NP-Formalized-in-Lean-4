import OwnCubePressEither

/-! The column choice is forced for total signed jumps, irrespective
of how an intermediate Joint is billed. Even a fresh residual of
the allowed precision cannot hide any incorrect diagonal choice. -/
namespace CoastlineQ.Own.Cube.OriginCut.Press
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section
open PNP.Replay (Square Slot Run Piece Bill)
open PNP.Weaving (Supply)
open PNP.PrefixLanguage (Live)
open Pairs (Input)
open IndexSAT
open Complexity.SAT BarrierRoundTrip

namespace Charges
open Bundle (Record Process)
open Port (Board)
open Refund (material)
open PNP.Determinant (Divisible)
variable {u j l E k : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {B : Board (3*u)} (r : Record q A l B)
    {s : Supply} (w : ℕ → PNP.ArithmeticTransfer.Joint s u)

def posted {X : Square E} (a : Bill (E:=E) X) := material a+a.G+a.L
theorem posted_eq {X : Square E} (a : Bill (E:=E) X) : posted a=X := a.identity.symm

def collect (a b : Slot (3*u) → Slot (3*u)) :=
  jump r a (fun t => posted (w t).first)+jump r b (fun t => posted (w t).second)

def Near (k : ℕ) (D : Square E) :=
  ∃ G L : Square E, (1:Square E)=D+G+L ∧ Divisible k G ∧
    ∀ i j, |L i j|≤1/(2:ℝ)^k

theorem pointwise (two : 2≤k) {a b : Prop} [Decidable a] [Decidable b]
    {t : ℝ} {z : ℤ} (small : |t|≤1/(2:ℝ)^k)
    (eq : (1:ℝ)=(if a then 1 else 0)-(if b then 1 else 0)+2^2*(z:ℝ)+t) :
    a ∧ ¬b := by
  have le : (2:ℝ)^2≤2^k := pow_le_pow_right₀ (by norm_num) two
  have bound := small.trans (one_div_le_one_div_of_le (by norm_num) le)
  obtain ⟨low,high⟩ := abs_le.mp bound
  have frame : (-1:ℝ)≤(if a then 1 else 0)-(if b then 1 else 0) ∧
      ((if a then 1 else 0)-(if b then 1 else 0) : ℝ)≤1 := by
    split <;> split <;> norm_num
  have pos : (-1:ℤ)<z := by
    have h : (-1:ℝ)<(z:ℝ) := by linarith [frame.2]
    exact_mod_cast h
  have neg : z<(1:ℤ) := by
    have h : (z:ℝ)<1 := by linarith [frame.1]
    exact_mod_cast h
  rw [show z=0 by omega,Int.cast_zero] at eq
  by_cases x : a <;> by_cases y : b <;> simp [x,y] at eq ⊢ <;> linarith

theorem total_jumps
    (read : ∀ t, (w t).run.Zhat-(w t).run.F=mask (opened r t))
    (a b : Slot (3*u) → Slot (3*u)) :
    collect r w a b=diag (retained a)-diag (retained b) := by
  have first : (fun t => posted (w t).first)=(fun t => 1-mask (opened r t)) := by
    funext t
    rw [posted_eq,PNP.KernelTensor.matrix_eq s.legal,←read]
    abel
  have second : (fun t => posted (w t).second)=(fun t => mask (opened r t)) := by
    funext t
    rw [posted_eq,read]
  have zero : jump r a (fun _ => (1:Square (3*u)))=0 := by ext i j;simp [jump]
  rw [collect,first,second,jump_sub,zero,jump_mask,jump_mask]
  abel

theorem required (two : 2≤k)
    (read : ∀ t, (w t).run.Zhat-(w t).run.F=mask (opened r t))
    (a b : Slot (3*u) → Slot (3*u)) :
    Near k (collect r w a b) ↔ a=id ∧ ∀ i, b i≠i := by
  rw [total_jumps r w read]
  constructor
  · rintro ⟨G,L,eq,wide,small⟩
    have all (i) : a i=i ∧ b i≠i := by
      obtain ⟨z,h⟩ := Refund.reduce_power wide two i i
      have v := congrArg (fun X : Square (3*u) => X i i) eq
      simp only [Matrix.add_apply,Matrix.sub_apply,diag,Matrix.of_apply,retained,
        Finset.mem_filter,Finset.mem_univ,true_and,and_true,Matrix.one_apply,ite_true,h] at v
      exact pointwise two (small i i) v
    exact ⟨funext fun i => (all i).1, fun i => (all i).2⟩
  rintro ⟨rfl,ne⟩
  refine ⟨0,0,?_,fun _ _ => ⟨0,by simp⟩,fun _ _ => by simp⟩
  ext i j
  simp [diag,retained,ne,Matrix.one_apply]
end Charges

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.pointwise
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.total_jumps
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.required
