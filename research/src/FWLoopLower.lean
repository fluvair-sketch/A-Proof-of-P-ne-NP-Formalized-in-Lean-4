import FWLoopPeak
import FWLoopCount
import FWLoopClock

/-! Auxiliary information is issued once per mask, for both readers.
    A request is allowed to depend on the book. Different requests
    can share any admissible answer that keeps the entire prior list. -/
namespace FinalWeave.Loop
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Process Record)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open Feedback.Native (demand agrees)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate Run)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Paid (Vec signal)
open WeftOutside (outside fits fork common)
open scoped Classical
noncomputable section
variable {p z c : Bits} {F H R : Bits → Bits} {t E n q : ℕ} {T D : Finset Bits} {A : List Bits}

variable {w : Book E} {B : Vec E → Finset Bits} {Y : Type} [Fintype Y]

def need (E : ℕ) := 2^(2^E/2-1)

def distinguish (p : Bits) (A : List Bits) (B : Vec E → Finset Bits) (w : Book E)
    {Y : Type} (aux : Vec E → Y) :=
  ∀ x y, Mask.mass x=0 → Mask.mass y=0 → Weft.collision w x y → aux x=aux y →
    ∀ c, fits p A (B x) c → fits p A (B y) c → x=y

theorem threshold {h : ℕ} (big : 0<E) (le : 2^(2^E) ≤ (2*h)^2) :
    need E≤h := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero big.ne'
  have eq : 2^(2^v) ≤ 2*h := by
    rw [pow_succ 2 v,pow_mul] at le
    exact le_of_not_gt (fun g => le.not_gt (Nat.pow_lt_pow_left g (by decide : 2≠0)))
  have pos := Nat.two_pow_pos v
  have e : 2^(2^(v+1)/2-1)*2=2^(2^v) := by
    rw [pow_succ 2 v,Nat.mul_div_cancel _ (by decide : 0<2),←pow_succ,Nat.sub_add_cancel pos]
  rw [mul_comm 2 h] at eq
  exact Nat.le_of_mul_le_mul_right (e.trans_le eq) (by decide : 0<2)

theorem priced (big : 0<E) (bits : 4*E≤q) (ok : Accurate w q) (cheap : w.total q≤q*2^E)
    (legal : ∀ x, ask p A T (B x)) (aux : Vec E → Y)
    (read : distinguish p A B w aux) :
    need E ≤ (peaks p A T).card * Fintype.card Y := by
  choose D mem sub using fun x => extend (legal x)
  let tag : Vec E → ↥(peaks p A T) := fun x => ⟨D x,mem x⟩
  have law (x y) (a : Mask.mass x=0) (b : Mask.mass y=0)
      (same : Weft.collision w x y) (eq : tag x=tag y) (h : aux x=aux y) : x=y := by
    have e : D x=D y := congrArg Subtype.val eq
    obtain ⟨c,keep,all⟩ := (at_peak.mp (mem y)).1.2
    exact read x y a b same h c ⟨keep,fun j hj => all _ (e ▸ sub x hj)⟩
      ⟨keep,fun j hj => all _ (sub y hj)⟩
  have cross := Paid.book_cross w big bits ok
    (le_antisymm cheap (PNP.Replay.total_lower w big bits ok))
  have size := LoopCount.bound _ _ cross tag aux
    (fun x y a b l => law x y a b (.inl l)) (fun x y a b r => law x y a b (.inr r))
  rw [Fintype.card_coe,mul_assoc] at size
  exact threshold big size

theorem lose (big : 0<E) (bits : 4*E≤q) (ok : Accurate w q) (cheap : w.total q≤q*2^E)
    (legal : ∀ x, ask p A T (B x)) (aux : Vec E → Y)
    (small : (peaks p A T).card * Fintype.card Y < need E) :
    ∃ x y, Mask.mass x=0 ∧ Mask.mass y=0 ∧ Weft.collision w x y ∧ aux x=aux y ∧
      ∃ c, fits p A (B x) c ∧ fits p A (B y) c ∧ x≠y := by
  have no : ¬distinguish p A B w aux :=
    fun read => small.not_ge (priced big bits ok cheap legal aux read)
  unfold distinguish at no
  push Not at no
  exact no

variable {m : Cube.Machines} {j l : ℕ} {pr : Process m} {M : TM j} {board : Port.Board E}

def clocks (r : Record pr M l board) (p : Bits) (A : List Bits)
    (B : Vec E → Finset Bits) (w : Book E) :=
  ∀ x y, Mask.mass x=0 → Mask.mass y=0 → Weft.collision w x y →
    ∀ c, fits p A (B x) c → fits p A (B y) c →
      ∀ t, StopParity.part (Press.opened r t) x=StopParity.part (Press.opened r t) y

theorem full (r : Record pr M l board) :
    clocks r p A B w ↔ distinguish p A B w (fun _ => ()) := by
  exact ⟨fun h x y a b e _ c u v => LoopClock.separate r x y (h x y a b e c u v),
    fun h x y a b e c u v _ => congrArg _ (h x y a b e rfl c u v)⟩

theorem lower (r : Record pr M l board) (big : 0<E) (bits : 4*E≤q)
    (ok : Accurate w q) (cheap : w.total q≤q*2^E) (legal : ∀ x, ask p A T (B x))
    (read : clocks r p A B w) : need E ≤ (peaks p A T).card := by
  simpa using priced big bits ok cheap legal (fun _ => ()) ((full r).mp read)

end
end FinalWeave.Loop
#print axioms FinalWeave.Loop.threshold
#print axioms FinalWeave.Loop.priced
#print axioms FinalWeave.Loop.lose
#print axioms FinalWeave.Loop.full
#print axioms FinalWeave.Loop.lower
