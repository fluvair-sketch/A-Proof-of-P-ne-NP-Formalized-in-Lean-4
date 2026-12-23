import OwnDonorAdvance
import OwnLineageRow

/-! A missing old WORK pair or a concrete three-address conflict.
The printed order of old slots is target 0, target 1, WORK head,
then OUT head. The last slot is shared by all donors in context. -/
namespace CoastlineQ.Own.Witnesses
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open Quant Lineage
open Donors (Slot)
noncomputable section

def WorkPair (a : Addr) := ∀ i, ∃ p, a i = .work p

def tri (i : Fin 3) : Slot :=
  if i=0 then .inl 0 else if i=1 then .inl 1 else .inr false

variable {j : ℕ} (A : TM j) (x : Qualified A) (U : Qualified A → Prop)

def Child (S : Set Bits) (t h : ℕ) (a : Addr) (r : Row (packet A x)) : Prop :=
  ∃ f : Fin 2 → Slot, StrictMono (fun i => rowIndex (f i)) ∧
    Function.Injective (fun i => extendAddr r.ctrl a (f i)) ∧
    WorkPair (fun i => extendAddr r.ctrl a (f i)) ∧
    query (packet A x).D (packet A x).w t r.ctrl
      (fun i => extendAddr r.ctrl a (f i)) (fun i => r.old (f i)) ∈
        Backward.layer (packet A x) S h ∧
    ¬havePair A U t r.ctrl (fun i => extendAddr r.ctrl a (f i)) (fun i => r.old (f i))

def Triple (t : ℕ) (a : Addr) (r : Row (packet A x)) : Prop :=
  WorkPair a ∧ Function.Injective (fun i : Fin 3 => extendAddr r.ctrl a (tri i)) ∧
    (¬∃ y, present A U t r.ctrl y ∧ ∀ i : Fin 3,
      cells A t y (extendAddr r.ctrl a (tri i)) = r.old (tri i)) ∧
    ∃ donors : Fin 3 → Qualified A, Function.Injective donors ∧
      ∀ i, present A U t r.ctrl (donors i) ∧
        cells A t (donors i) (.out r.ctrl.outHead) = r.old (.inr true) ∧
        ∀ k : Fin 3, (cells A t (donors i) (extendAddr r.ctrl a (tri k)) = r.old (tri k) ↔ k≠i)

end
end CoastlineQ.Own.Witnesses
