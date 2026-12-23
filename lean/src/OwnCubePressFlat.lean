import OwnCubePressProject

/-! The two payments may stay flat at every clock step. It suffices
to choose a rank-one projection at each step. The two column maps
are allowed to differ. Record all material terms and both G terms. -/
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
variable {u j l : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {B : Board (3*u)} (r : Record q A l B) (s : Supply)
    (H : ℕ → Run (3*u)) (X : ℕ → Square (3*u))

def Flat (w : ℕ → PNP.ArithmeticTransfer.Joint s u) :=
  (∀ t, Allocation s (H t) (X t) (w t)) ∧
  (∀ t k, (w t).precise k ∧ (w t).first.price k=k ∧
    (w t).second.price k=k*(2^(3*u)-1) ∧ (w t).charge k=k*2^(3*u)) ∧
  ∀ k i, debit r w k i=0 ∧ credit r w k i=0

theorem flat (valid : ∀ t, Project (X t) ∧ (X t).rank=1) :
    ∃ w, Flat r s H X w := by
  choose w ok using fun t => assign s (H t) (valid t).1
  have price (t k : ℕ) : (w t).precise k ∧ (w t).first.price k=k ∧
      (w t).second.price k=k*(2^(3*u)-1) ∧ (w t).charge k=k*2^(3*u) := by
    have first := (ok t).2.2.2.2.2.2.2 k
    rw [(valid t).2,Nat.mul_one] at first
    exact first
  refine ⟨w,ok,price,fun k i => ?_⟩
  rw [debit,credit,(price _ _).2.1,(price _ _).2.1,(price _ _).2.2.1,(price _ _).2.2.1]
  simp

theorem connect {Z : Square (3*u)} (valid : Project Z)
    (read : ∀ t, (H t).Zhat-(H t).F=mask (opened r t))
    {w : ℕ → PNP.ArithmeticTransfer.Joint s u} (law : Flat r s H X w)
    {b : Slot (3*u) → Slot (3*u)} (away : ∀ i, b i≠i)
    (first : jump r id X=Z) (second : jump r b X=Z-1) :
    let endAt := H (r.clock r.last+2)
    ∃ v : PNP.ArithmeticTransfer.Joint s u, Allocation s endAt Z v ∧
      Matches r w id b v := by
  let endAt := H (r.clock r.last+2)
  have final : endAt.Zhat-endAt.F=1 := by
    unfold endAt;rw [read,(times r).1,sealed]
  obtain ⟨v,issued⟩ := assign s endAt valid
  have m := funext fun t => (law.1 t).2.1
  have c := funext fun t => (law.1 t).2.2.1
  have g : (fun t => (w t).first.G)=(fun t => 1-mask (opened r t)-X t) := by
    funext t;rw [(law.1 t).2.2.2.1,read]
  have h : (fun t => (w t).second.G)=(fun t => mask (opened r t)-(1-X t)) := by
    funext t;rw [(law.1 t).2.2.2.2.1,read]
  have zero (a) : jump r a (fun _ => (1:Square (3*u)))=0 := by ext i j;simp [jump]
  have old : jump r id (fun t => mask (opened r t))=0 := by
    rw [jump_mask];ext i j;simp [diag,retained,Matrix.one_apply]
  have fresh : jump r b (fun t => mask (opened r t))=1 := by
    rw [jump_mask];ext i j;simp [diag,retained,away]
  have retain := issued
  obtain ⟨_,a0,b0,left,right,al,bl,_⟩ := retain
  refine ⟨v,issued,?_,?_,?_,?_,al,bl⟩
  · rw [m,first,a0]
  · rw [c,b0,jump_sub,zero,second];abel
  · rw [g,left,final,jump_sub,jump_sub,zero,old,first];abel
  rw [h,right,final,jump_sub,jump_sub,zero,fresh,second];abel
end Charges

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.flat
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.Charges.connect
