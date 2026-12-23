import OwnCubePressRoute

/-! Build the crossed output as an actual Joint, on the same
all-pinned run. Sum the increases of the first bill at the
physical events, and the matching decreases of the second.
Exactly the first bill's increases pay for the extracted identity. -/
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

open Bundle (Record Process)
open Port (Board)
open Refund (material full_width integer_I)
variable {s : Supply} {u j l : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {B : Board (3*u)} (r : Record q A l B) {H : ℕ → Run (3*u)}
    {w : ℕ → PNP.ArithmeticTransfer.Joint s u}

def debit (w : ℕ → PNP.ArithmeticTransfer.Joint s u) (k : ℕ) (i : Slot (3*u)) :=
  (w (r.clock i+1)).first.price k - (w (r.clock i+2)).first.price k

def credit (w : ℕ → PNP.ArithmeticTransfer.Joint s u) (k : ℕ) (i : Slot (3*u)) :=
  (w (r.clock i+2)).second.price k - (w (r.clock i+1)).second.price k

theorem step_price (law : Accounting r H w) (k : ℕ) (i : Slot (3*u)) :
    debit r w k i=k ∧ credit r w k i=k := by
  obtain ⟨inc,no⟩ := one_step r i
  obtain ⟨_,_,_,_,_,_,_,at₁⟩ := law (r.clock i+1)
  obtain ⟨_,_,_,_,_,_,_,at₂⟩ := law (r.clock i+2)
  obtain ⟨_,l,rp,a⟩ := at₁ k
  obtain ⟨_,v,rv,c⟩ := at₂ k
  have move : (w (r.clock i+1)).first.price k=(w (r.clock i+2)).first.price k+k := by
    rw [l,v,inc,Finset.card_insert_of_notMem no,Nat.mul_add,Nat.mul_one]
  unfold PNP.ArithmeticTransfer.Joint.charge at a c
  unfold debit credit
  constructor <;> omega

theorem transfers (law : Accounting r H w) (k : ℕ) :
    (∑ i, debit r w k i)=k*2^(3*u) ∧ (∑ i, credit r w k i)=k*2^(3*u) := by
  simp only [fun i => (step_price r law k i).1,fun i => (step_price r law k i).2,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.mul_comm]
  exact ⟨trivial,trivial⟩

def Matches (w : ℕ → PNP.ArithmeticTransfer.Joint s u) (a b : Slot (3*u) → Slot (3*u))
    (v : PNP.ArithmeticTransfer.Joint s u) :=
  material v.first=jump r a (fun t => material (w t).first) ∧
  material v.second=jump r b (fun t => material (w t).second) ∧
  v.first.G=jump r a (fun t => (w t).first.G) ∧
  v.second.G=jump r b (fun t => (w t).second.G) ∧ v.first.L=0 ∧ v.second.L=0

theorem issue (law : Accounting r H w) (endAt : Run (3*u)) (right : endAt.Zhat-endAt.F=1)
    {b : Slot (3*u) → Slot (3*u)} (miss : ∀ i, b i≠i) :
    ∃ v : PNP.ArithmeticTransfer.Joint s u, v.run=endAt ∧ Matches r w id b v ∧
      ∀ k, v.precise k ∧ v.charge k=k*2^(3*u) ∧
      v.charge k=(∑ i, debit r w k i) ∧ v.charge k=(∑ i, credit r w k i) := by
  have sum := (which r law id b).2.1.mpr ⟨rfl,miss⟩
  obtain ⟨g,h,_,second⟩ := routed r law id b
  have none : diag (retained b)=0 := by ext i j;simp [diag,retained,miss]
  rw [none,neg_zero] at second
  rw [draw,second,add_zero] at sum
  let a : Bill (E:=3*u) (PNP.KernelTensor.matrix s.middle u+endAt.F-endAt.Zhat) :=
    ⟨1,fun _ => full_width _ (integer_I _),-1,0,by
      rw [Fin.sum_univ_one,Piece.matrix,full_width,PNP.KernelTensor.matrix_eq s.legal]
      dsimp only
      rw [one_mul]
      calc
        _ = 1-(endAt.Zhat-endAt.F) := by abel
        _ = _ := by rw [right];abel⟩
  let c : Bill (E:=3*u) (endAt.Zhat-endAt.F) :=
    ⟨0,fun i => i.elim0,1,0,by rw [right];simp⟩
  have first : material a=1 := by
    change (∑ _ : Fin 1, (full_width _ (integer_I (3*u))).matrix)=_
    rw [Fin.sum_univ_one,Piece.matrix,full_width];simp
  have empty : material c=0 := by simp [c,material]
  refine ⟨⟨endAt,a,c⟩,rfl,⟨first.trans sum.symm,empty.trans second.symm,
    g.symm,h.symm,rfl,rfl⟩,fun k => ?_⟩
  have fee : a.price k+c.price k=k*2^(3*u) := by simp [a,c,Bill.price,full_width]
  refine ⟨?_,fee,fee.trans (transfers r law k).1.symm,fee.trans (transfers r law k).2.symm⟩
  change PNP.Determinant.Divisible k ((-1:Square (3*u))+1) ∧
    ∀ i j, |((0:Square (3*u))+0) i j|≤1/(2:ℝ)^k
  rw [neg_add_cancel];exact ⟨fun _ _ => ⟨0,by simp⟩,fun _ _ => by simp⟩

theorem necessary (law : Accounting r H w) (v : PNP.ArithmeticTransfer.Joint s u)
    {a b : Slot (3*u) → Slot (3*u)} (matchAt : Matches r w a b v) :
    a=id ∧ (∀ i, b i≠i) ∧ ∀ k, k*2^(3*u)≤v.first.price k := by
  obtain ⟨ma,mb,ga,gb,la,lb⟩ := matchAt
  have eq := Refund.original_diagonal v
  rw [ma,mb,ga,gb,la,lb,(which r law a b).2.2.2,zero_add,add_zero,add_zero] at eq
  obtain ⟨one,ne⟩ := (which r law a b).2.1.mp eq.symm
  have zero : diag (retained b)=0 := by ext i j;simp [diag,retained,ne]
  rw [(routed r law a b).2.2.2,zero,neg_zero,add_zero] at eq
  have paid : material v.first=1 := ma.trans eq.symm
  refine ⟨one,ne,fun k => ?_⟩
  have rank := PNP.Determinant.rank_sum_le (fun i => (v.first.parts i).matrix) Finset.univ
  change (material v.first).rank≤_ at rank
  rw [paid,Matrix.rank_one,Fintype.card_fin] at rank
  apply le_trans (Nat.mul_le_mul_left k rank)
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    Nat.mul_le_mul (Nat.le_add_right _ _) (v.first.parts i).rank_cap

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.step_price
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.transfers
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.issue
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.necessary
