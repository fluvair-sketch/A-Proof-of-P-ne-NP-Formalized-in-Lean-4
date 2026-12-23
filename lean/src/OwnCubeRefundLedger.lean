import OwnCubeRefundReceipts

/-! Price the actual raw response history immediately before the
last bit. The two targets are I-J and J on the positive branch.
Separating or merging the first-disagreement receipts changes only
the bills. The ordered history, both targets and q stay fixed. -/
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

namespace WeaveBack
variable {p : Bits} {n u E : ℕ} (s : Supply) (P : Pairs p n)
    (z : Bits) (f : Slot (3*u) → Input n)

def tick (k : ℕ) := answers s P z f (k+1)-answers s P z f k

def history : Run (3*u) where
  replay := ⟨1,fun _ => -answers s P z f 0⟩
  fast := ⟨n+n,fun i => tick s P z f i.val⟩

theorem timeline :
    (history s P z f).Zhat-(history s P z f).F=answers s P z f (n+n) := by
  change (∑ i : Fin (n+n),tick s P z f i.val)-(∑ _ : Fin 1,-answers s P z f 0)=_
  rw [Fin.sum_univ_eq_sum_range (tick s P z f),Fin.sum_univ_one]
  unfold tick
  rw [Finset.sum_range_sub];abel

theorem targets (inj : Function.Injective f) (sat : z∈Complexity.SAT.language) :
    let r := history s P z f
    PNP.KernelTensor.matrix s.middle u+r.F-r.Zhat= -off (3*u) ∧
    r.Zhat-r.F=allOn (3*u) := by
  have eq := timeline s P z f
  rw [before s P z f inj,ite_eq_left sat] at eq
  refine ⟨?_,eq⟩
  rw [PNP.KernelTensor.matrix_eq s.legal,off,←eq];abel

def Regular (w : PNP.ArithmeticTransfer.Joint s u) :=
  w.first.G=0 ∧ w.first.L=0 ∧ w.second.G=0 ∧ w.second.L=0

def Straight (r : Run (3*u)) (m : ℕ) :=
  ∃ w : PNP.ArithmeticTransfer.Joint s u, w.run=r ∧ Regular s w ∧
    (∀ q, w.precise q) ∧ (∀ q, w.first.price q=q*m) ∧
    (∀ q, w.second.price q=q) ∧ ∀ q, w.charge q=q*(m+1)

theorem transport {X Y : Square E} {m : ℕ} (eq : X=Y)
    (w : Bill (E:=E) Y) (g : w.G=0) (l : w.L=0) (cost : ∀ q, w.price q=q*m) :
    ∃ a : Bill (E:=E) X, a.G=0 ∧ a.L=0 ∧ ∀ q, a.price q=q*m := by
  subst Y
  exact ⟨w,g,l,cost⟩

theorem old_price (inj : Function.Injective f) (sat : z∈Complexity.SAT.language)
    {m : ℕ} (w : Bill (E:=3*u) (-off (3*u))) (g : w.G=0) (l : w.L=0)
    (price : ∀ q, w.price q=q*m) :
    Straight s (history s P z f) m := by
  obtain ⟨a,b⟩ := targets s P z f inj sat
  obtain ⟨r,rg,rl,first⟩ := transport a w g l price
  obtain ⟨h,hg,hl,cost⟩ := all_price (3*u)
  obtain ⟨t,tg,tl,second⟩ := transport (m:=1) b h hg hl
    (fun q => by rw [cost,Nat.mul_one])
  refine ⟨⟨_,r,t⟩,rfl,⟨rg,rl,tg,tl⟩,Port.Board.exact_joint s _ r t rg rl tg tl,
    first,fun q => by change t.price q=q;rw [second,Nat.mul_one],fun q => ?_⟩
  change r.price q+t.price q=_
  rw [first,second,Nat.mul_add]

theorem no_errors_min (inj : Function.Injective f) (sat : z∈Complexity.SAT.language)
    (big : 0<u) (q : ℕ) :
    IsLeast {a : ℕ | ∃ w : PNP.ArithmeticTransfer.Joint s u,
      w.run=history s P z f ∧ Regular s w ∧ w.charge q=a} (q*(2^(3*u)+1)) := by
  obtain ⟨d,g,l,cost⟩ := complete_price (net_integer (3*u))
  obtain ⟨w,r,valid,_,_,_,price⟩ := old_price s P z f inj sat d g l cost
  refine ⟨⟨w,r,valid,price q⟩,?_⟩
  rintro a ⟨v,eq,⟨ag,al,bg,bl⟩,rfl⟩
  obtain ⟨left,right⟩ := targets s P z f inj sat
  have first := price_floor v.first ag al q
  have second := price_floor v.second bg bl q
  have base : (allOn (3*u)).rank=1 := rank_one (b:=1) (by intros;simp [allOn]) (by decide)
  have ra : (PNP.KernelTensor.matrix s.middle u+v.run.F-v.run.Zhat).rank=2^(3*u) := by
    rw [eq,left,neg_rank (by omega : 2≤3*u)]
  have rb : (v.run.Zhat-v.run.F).rank=1 := by rw [eq,right,base]
  rw [ra] at first
  rw [rb] at second
  rw [Nat.mul_add]
  exact Nat.add_le_add first second

end WeaveBack

end
end CoastlineQ.Own.Cube.OriginCut.Refund
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.timeline
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.targets
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.old_price
#print axioms CoastlineQ.Own.Cube.OriginCut.Refund.WeaveBack.no_errors_min
