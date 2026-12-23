import OwnCubePressSweep

/-! Read each of the two real bills at its own chosen columns at
the very same clock jumps. The broadcast terms cancel even if
the columns differ. The material terms yield an exact diagonal
difference, and yield the whole identity exactly for one kind
of mismatch. -/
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
open Refund (material)
variable {s : Supply} {u j l : ℕ} {m : Machines} {q : Process m} {A : TM j}
    {B : Board (3*u)} (r : Record q A l B)

def Accounting (H : ℕ → Run (3*u)) (w : ℕ → PNP.ArithmeticTransfer.Joint s u) :=
  ∀ t, let S := opened r t
       (w t).run=H t ∧
       material (w t).first=diag S ∧ material (w t).second=diag Sᶜ ∧
       (w t).first.G= -broadcast S ∧ (w t).second.G=broadcast S ∧
       (w t).first.L=0 ∧ (w t).second.L=0 ∧
       ∀ k, (w t).precise k ∧ (w t).first.price k=k*S.card ∧
         (w t).second.price k=k*Sᶜ.card ∧ (w t).charge k=k*2^(3*u)

theorem family (s : Supply) (H : ℕ → Run (3*u))
    (read : ∀ t, (H t).Zhat-(H t).F=mask (opened r t)) :
    ∃ w : ℕ → PNP.ArithmeticTransfer.Joint s u, Accounting r H w := by
  choose w h using fun t => recover_mask s (H t) _ (read t)
  refine ⟨w,fun t => ?_⟩
  obtain ⟨same,a,b,c,d,price⟩ := h t
  refine ⟨same,?_,?_,a,b,c,d,price⟩
  · have left := (w t).first.identity
    rw [a,c,add_zero] at left
    have eq : PNP.KernelTensor.matrix s.middle u+(w t).run.F-(w t).run.Zhat=diag (opened r t)-broadcast (opened r t) := by
      rw [PNP.KernelTensor.matrix_eq s.legal,same,←(split_mask _).1,←read];abel
    exact (add_right_cancel (left.symm.trans (eq.trans (sub_eq_add_neg _ _))))
  have right := (w t).second.identity
  rw [b,d,add_zero] at right
  have eq : (w t).run.Zhat-(w t).run.F=diag (opened r t)ᶜ+broadcast (opened r t) :=
    by rw [same,read,(split_mask _).2]
  exact add_right_cancel (right.symm.trans eq)

variable {H : ℕ → Run (3*u)} {w : ℕ → PNP.ArithmeticTransfer.Joint s u}

theorem routed (law : Accounting r H w) (a b : Slot (3*u) → Slot (3*u)) :
    jump r a (fun t => (w t).first.G)= -1 ∧
    jump r b (fun t => (w t).second.G)=1 ∧
    jump r a (fun t => material (w t).first)=diag (retained a) ∧
    jump r b (fun t => material (w t).second)= -diag (retained b) := by
  have first := funext fun t => (law t).2.1
  have second : (fun t => material (w t).second)=(fun t => 1-diag (opened r t)) := by
    funext t
    rw [(law t).2.2.1]
    ext i k
    by_cases c : i=k
    · subst k;by_cases h : i∈opened r t <;> simp [diag,h]
    simp [diag,c]
  have G := funext fun t => (law t).2.2.2.1
  have G' := funext fun t => (law t).2.2.2.2.1
  rw [first,second,G,G',jump_neg,jump_broadcast,jump_broadcast,jump_diag,jump_sub,jump_diag]
  have zero : jump r b (fun _ => (1:Square (3*u)))=0 := by ext i k;simp [jump]
  rw [zero,zero_sub]
  exact ⟨rfl,rfl,rfl,rfl⟩

def draw (w : ℕ → PNP.ArithmeticTransfer.Joint s u) (a b : Slot (3*u) → Slot (3*u)) :=
    jump r a (fun t => material (w t).first)+jump r b (fun t => material (w t).second)

theorem which (law : Accounting r H w) (a b : Slot (3*u) → Slot (3*u)) :
    draw r w a b=diag (retained a)-diag (retained b) ∧
    (draw r w a b=1 ↔ a=id ∧ ∀ i, b i≠i) ∧ draw r w a a=0 ∧
    jump r a (fun t => (w t).first.G)+jump r b (fun t => (w t).second.G)=0 := by
  obtain ⟨g,h,c,d⟩ := routed r law a b
  have eq : draw r w a b=diag (retained a)-diag (retained b) := by
    rw [draw,c,d,sub_eq_add_neg]
  refine ⟨eq,?_,by rw [draw,c,(routed r law a a).2.2.2,add_neg_cancel],
    by rw [g,h,neg_add_cancel]⟩
  rw [eq]
  constructor
  · intro ok
    have facts (i) : a i=i ∧ b i≠i := by
      have edge := congrArg (fun D : Square (3*u) => D i i) ok
      by_cases x : a i=i <;> by_cases y : b i=i <;>
        norm_num [diag,retained,x,y] at edge
      exact ⟨x,y⟩
    exact ⟨funext fun i => (facts i).1,fun i => (facts i).2⟩
  rintro ⟨rfl,away⟩
  ext i k
  simp [diag,retained,away,Matrix.one_apply]

end
end CoastlineQ.Own.Cube.OriginCut.Press
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.family
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.routed
#print axioms CoastlineQ.Own.Cube.OriginCut.Press.which
