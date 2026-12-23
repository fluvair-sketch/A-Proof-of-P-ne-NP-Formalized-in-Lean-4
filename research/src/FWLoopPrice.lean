import FWLoopLower
import FWLoopXor

/-! The threshold is sharp for every prescribed replay at the given
    scale. The additional messages are feasible subsets of outside rows,
    interpreted only by which old-history-preserving codes pass them. -/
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

variable {u l j : ℕ} {m : Cube.Machines} {pr : Process m} {M : TM j}
    {board : Port.Board (3*u)} {s : Supply}
    (r : Record pr M l board) (run : Run (3*u))

def affordable (s : Supply) (r : Record pr M l board) (run : Run (3*u))
    (p : Bits) (A : List Bits) (T : Finset Bits) :=
  ∃ (w : Joint s u) (B : Vec (3*u) → Finset Bits),
    w.run=run ∧ (∀ k, w.precise k ∧ w.charge k=k*2^(3*u)) ∧
    (∀ x, ask p A T (B x)) ∧ clocks r p A B w.toBook

theorem exact (s : Supply) (pos : 0<u)
    (U : Finset (Slot (3*u))) (h : U.card=2^(3*u)/2) :
    affordable s r run p A T ↔ need (3*u) ≤ (peaks p A T).card := by
  constructor
  · rintro ⟨w,B,_,bill,legal,read⟩
    obtain ⟨ok,fee⟩ := bill (4*(3*u))
    exact lower (w:=w.toBook) r (by omega) le_rfl ok fee.le legal read
  intro enough
  let m := 2^(3*u)/2-1
  have size : Fintype.card (Fin m → Bool)≤(peaks p A T).card := by
    simpa [m,need] using enough
  obtain ⟨menu,legal,sep⟩ := count_iff.mp size
  obtain ⟨tag,restore⟩ := LoopXor.attain pos s run U h
  let w := Allocate.allocate s run Uᶜ
  refine ⟨w,menu ∘ tag,rfl,fun k => ?_,fun v => legal _,(full r).mpr ?_⟩
  · obtain ⟨ok,fee,_⟩ := Allocate.invoice s run Uᶜ k
    exact ⟨ok,fee⟩
  exact fun x y a b col _ c hx hy => restore x y a b (sep _ _ c hx hy) col

theorem large (wide : 3≤E) : 8≤need E := by
  have h : 8≤(2:ℕ)^E := Nat.pow_le_pow_right (by decide : 0<2) wide
  exact (show 8≤(2:ℕ)^3 by decide).trans
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 3≤2^E/2-1))

theorem fork_needed (a : Trail.Final F H p (t+1) T)
    (U : Finset (Slot (3*u))) (h : U.card=2^(3*u)/2) (pos : 0<u)
    (works : affordable s r run p (log F H p t).tests T) :
    fork p (log F H p t).tests T := by
  by_contra no
  have high := (large (by omega : 3≤3*u)).trans ((exact r run s pos U h).mp works)
  rw [(one a).mpr no] at high
  omega

end
end FinalWeave.Loop
#print axioms FinalWeave.Loop.exact
#print axioms FinalWeave.Loop.fork_needed
