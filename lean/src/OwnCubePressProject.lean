import OwnCubePressScale

/-! A constant-size first port does not require a fixed image.
Pay for any integral idempotent using its true rank on an arbitrary
prescribed history. Both signed errors are explicit and opposite. -/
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
open VerifierLift
open Refund (material)
open PNP.Determinant (Dyadic)
open PNP.ArithmeticTransfer (Joint)
variable {E u : ℕ}

def Project (X : Square E) := Dyadic 0 X ∧ X*X=X

def Allocation (s : Supply) (r : Run (3*u)) (X : Square (3*u))
    (w : PNP.ArithmeticTransfer.Joint s u) :=
  let D := r.Zhat-r.F
  w.run=r ∧ material w.first=X ∧ material w.second=1-X ∧
  w.first.G=(1-D)-X ∧ w.second.G=D-(1-X) ∧
  w.first.L=0 ∧ w.second.L=0 ∧
  ∀ k, w.precise k ∧ w.first.price k=k*X.rank ∧
    w.second.price k=k*(2^(3*u)-X.rank) ∧ w.charge k=k*2^(3*u)

theorem pay {X : Square E} (int : Dyadic 0 X) (T : Square E) :
    ∃ b : Bill (E:=E) T, material b=X ∧ b.G=T-X ∧ b.L=0 ∧
      ∀ k, b.price k=k*X.rank := by
  let w := Books.pay int
  have id := w.identity
  have g : w.G=0 := rfl
  have l : w.L=0 := rfl
  rw [g,l,add_zero,add_zero] at id
  exact ⟨Retarget.shift w T,id.symm,zero_add _,rfl,Books.price int⟩

theorem assign (s : Supply) (r : Run (3*u)) {X : Square (3*u)} (ok : Project X) :
    ∃ w : PNP.ArithmeticTransfer.Joint s u, Allocation s r X w := by
  let D := r.Zhat-r.F
  obtain ⟨a,am,ag,al,ac⟩ := pay ok.1 (PNP.KernelTensor.matrix s.middle u+r.F-r.Zhat)
  obtain ⟨c,cm,cg,cl,cc⟩ := pay (DefectBill.unit_grid _ ok.1) D
  have first : a.G=(1-D)-X := by
    rw [ag,PNP.KernelTensor.matrix_eq s.legal]
    unfold D
    abel
  have dim := (DefectBill.projection X).mpr ok.2
  rw [Fintype.card_fin] at dim
  have rank : (1-X).rank=2^(3*u)-X.rank := by omega
  refine ⟨⟨r,a,c⟩,rfl,am,cm,first,cg,al,cl,fun k => ?_⟩
  have fee : c.price k=k*(2^(3*u)-X.rank) := by rw [cc,rank]
  refine ⟨?_,ac k,fee,?_⟩
  · change PNP.Determinant.Divisible k (a.G+c.G) ∧ ∀ i j, |(a.L+c.L) i j|≤1/(2:ℝ)^k
    have cancel : a.G+c.G=0 := by rw [first,cg];abel
    rw [cancel,al,cl,zero_add]
    exact ⟨fun _ _ => ⟨0,by simp⟩,fun _ _ => by simp⟩
  change a.price k+c.price k=_
  rw [ac,cc,←Nat.mul_add,Nat.add_comm X.rank,dim]

theorem unit (E : ℕ) : Project (1:Square E) :=
  ⟨Refund.integer_I E,one_mul _⟩

theorem empty (E : ℕ) : Project (0:Square E) :=
  ⟨fun _ _ => ⟨0,by simp⟩,zero_mul _⟩
end Charges

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.pay
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.assign
