import FWParityGate
import FWParityRead
import FWParityHalt

/-! At the final two-row window the parity becomes odd. The only
    forced rejection is a dead root. The joint input must genuinely
    be read on the same deterministic computation. -/
namespace FinalWeave.Parity
open Complexity KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Trail Process Record Alone)
open CoastlineQ.Own.Cube.Bundle.Trail (failure log)
open Feedback.Native (demand agrees widthOK pack)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate Run)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open BarrierRoundTrip
open scoped Classical
noncomputable section
variable {p c v r j e d z : Bits} {F H R g : Bits → Bits} {t E n q : ℕ}
    {T D : Finset Bits} {A : List Bits}

variable {gate : Three.Gate} {m : ℕ} {M : TM m} {U : ℕ → ℕ}

def observed (p : Bits) (A : List Bits) (r j z : Bits) (M : TM m) (U : ℕ → ℕ) :=
  ∃ h ≤ U (pack p (A++[r,j])).length, ParityRead.Reads M p A r j z h

theorem actual_reads (run : M.ComputesInTime (output R gate) U)
    (w : Window p A r j z)
    (act : ∀ x y, signal R gate p A r j z x y=(x && y)) :
    observed p A r j z M U := by
  have first : widthOK p (A++[r,j]) := w.wide true true
  have diff (x y : Bool) (e : (x && y)=false) :
      Feedback.Native.print (output R gate) p (board A r j z true true) ≠
      Feedback.Native.print (output R gate) p (board A r j z x y) := by
    intro eq
    have miss : signal R gate p A r j z true true=signal R gate p A r j z x y :=
      (List.cons.inj eq).1
    rw [act,act,e] at miss
    contradiction
  exact ParityRead.both run first (w.typed _ w.repeatRow) (diff false true rfl) (diff true false rfl)

def event (R g : Bits → Bits) (gate : Three.Gate) (p : Bits) (A : List Bits)
    (r j z : Bits) (M : TM m) (U : ℕ → ℕ) :=
  (∀ x y, signal R gate p A r j z x y=(x && y)) ∧
  odd (signal R gate p A r j z) ∧
  (∀ x y, cost R g gate p A r j z x y=1) ∧
  (∀ x y, let u := query R p A r j z x y
    (Stars.live (g u) (Endgame.root u) ↔ (x && y)=false)) ∧
  observed p A r j z M U

theorem closed (built : ∀ x, Thread.Built x (g x)) (cheap : Three.ExactGate g gate)
    (red : Reduction R) (run : M.ComputesInTime (output R gate) U)
    (w : Window p A r j z) (stop : ¬joint p A r j) :
    event R g gate p A r j z M U := by
  obtain ⟨fee,eq,odd⟩ := table built red (fun u => (cheap.2 u).1) w
    (fun x y => (cheap.2 _).2)
  have act : ∀ x y, signal R gate p A r j z x y=(x && y) := by
    intro x y
    rw [eq,decide_eq_true stop,Bool.and_true]
  refine ⟨act,odd.mpr stop,fee,?_,actual_reads run w act⟩
  intro x y u
  exact (Plain.zero_live (built u)).trans ((red _ _ (w.wide x y)).trans
    ((w.truth _ _).trans (or_iff_left stop)))

def chronology (R g : Bits → Bits) (gate : Three.Gate) (p : Bits)
    (F H : Bits → Bits) (n : ℕ) (M : TM m) (U : ℕ → ℕ) :=
  ∀ t, 0<t → t+2≤n →
    let A := (log F H p t).tests
    let r := failure F H p t
    let j := failure F H p (t+1)
    let z := failure F H p 0
    (∀ x y, (pack p (board A r j z x y)).length =
      2*p.length+4+(Shore.width p+2)*(t+2)) ∧
    (∀ x y, cost R g gate p A r j z x y=1) ∧
    (∀ x y, signal R gate p A r j z x y=((x && y) && decide (t+2=n))) ∧
    (odd (signal R gate p A r j z) ↔ t+2=n) ∧
    (t+2=n → event R g gate p A r j z M U)

theorem timeline (a : Trail.Final F H p n T) (built : ∀ x, Thread.Built x (g x))
    (cheap : Three.ExactGate g gate) (red : Reduction R)
    (run : M.ComputesInTime (output R gate) U) :
    chronology R g gate p F H n M U := by
  intro t pos enough A r j z
  obtain ⟨w,bound,_⟩ := last_two a pos enough
  have stop : ¬joint p A r j ↔ t+2=n := (not_congr bound).trans (by omega)
  obtain ⟨fee,eq,odd⟩ := table built red (fun u => (cheap.2 u).1) w
    (fun x y => (cheap.2 _).2)
  refine ⟨fun x y => ?_,fee,fun x y => ?_,odd.trans stop,
    fun h => closed built cheap red run w (stop.mpr h)⟩
  · have length : A.length=t := (a.prefixAt t (by omega)).2.1
    exact (w.equal_length x y).trans (by rw [length])
  have test : decide (¬joint p A r j)=decide (t+2=n) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,stop]
  exact (eq x y).trans (congrArg (fun b => (x && y) && b) test)

end
end FinalWeave.Parity
#print axioms FinalWeave.Parity.actual_reads
#print axioms FinalWeave.Parity.closed
#print axioms FinalWeave.Parity.timeline
