import FWParityWindow
import FWMenuEnd

/-! Compile the actual native list into 3-SAT, then read the original
    zero ticket of the very same gate at all four lists. -/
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

open PNPBlueprint.FixedAlternation.NativeSafety
variable {gate : Three.Gate}

def Reduction (R : Bits → Bits) := ∀ p A, widthOK p A →
  (R (pack p A) ∈ Shores.SAT3 ↔ feasible p A)

theorem reduce : ∃ R∈FP, Reduction R := by
  obtain ⟨R,fp,correct⟩ := SAT.ThreeSAT.NPHard_language
    (polyExistsLang (Polynomial.X^3) Feedback.Native.body)
    (exists_bound _ Feedback.Native.cheap)
  refine ⟨R,fp,fun p A typed => ?_⟩
  rw [show Shores.SAT3=SAT.ThreeSAT.language from rfl,←correct,mem_polyExistsLang]
  constructor
  · rintro ⟨c,_,ok⟩
    exact ⟨c,(Feedback.Native.check typed).mp ok⟩
  rintro ⟨c,ok⟩
  refine ⟨c,?_,(Feedback.Native.check typed).mpr ok⟩
  rw [Polynomial.eval_pow,Polynomial.eval_X]
  exact ok.1.trans (Nat.pow_le_pow_left (by rw [pack,pair_length];omega) _)

def query (R : Bits → Bits) (p : Bits) (A : List Bits) (r j z : Bits) (x y : Bool) :=
  R (pack p (board A r j z x y))

def reject (R : Bits → Bits) (gate : Three.Gate) (u : Bits) :=
  gate (R u) (Endgame.root (R u))

def signal (R : Bits → Bits) (gate : Three.Gate) (p : Bits) (A : List Bits)
    (r j z : Bits) (x y : Bool) := reject R gate (pack p (board A r j z x y))

def cost (R g : Bits → Bits) (gate : Three.Gate) (p : Bits) (A : List Bits)
    (r j z : Bits) (x y : Bool) :=
  let u := query R p A r j z x y
  Plain.price u (g u) (gate u)

def odd (f : Bool → Bool → Bool) :=
  ((f false false ^^ f false true) ^^ (f true false ^^ f true true))=true

def output (R : Bits → Bits) (gate : Three.Gate) (x : Bits) := [reject R gate x]

theorem public_output (fp : R∈FP) (pub : Thread.Public gate) :
    output R gate ∈ FP := by
  have test : FPPred (fun x => reject R gate x=true) :=
    (pub.comp (mem_FP_pair fp (mem_FP_comp fp (Shores.repeated_fp false)))).of_iff
      (fun x => by simp only [pairFst_pair,pairSnd_pair];rfl)
  have h := test.flag_mem_FP
  change (fun x : List Bool => [reject R gate x])∈FP
  simpa using h

theorem gate_exact (built : ∀ u, Thread.Built u (g u)) (red : Reduction R)
    (ok : ∀ u, Plain.sound u (g u) (gate u)) (w : Window p A r j z)
    (x y : Bool) (cheap : cost R g gate p A r j z x y<3) :
    cost R g gate p A r j z x y=1 ∧
    (signal R gate p A r j z x y=false ↔ (x && y)=false ∨ joint p A r j) := by
  let u := query R p A r j z x y
  have hit : Stars.live (g u) (Endgame.root u) ↔ (x && y)=false ∨ joint p A r j :=
    (Plain.zero_live (built u)).trans ((red p _ (w.wide x y)).trans (w.truth x y))
  have fee : Plain.price u (g u) (gate u)=1 := by
    change Plain.price u (g u) (gate u)<3 at cheap
    rw [Plain.amount (built u)] at cheap ⊢
    omega
  refine ⟨fee,?_⟩
  exact ⟨fun h => hit.mp (ok u _ (Endgame.root_valid u) h),
    fun yes => (Plain.cheapest (built u) _).mp fee _ (Endgame.root_valid u) (hit.mpr yes)⟩

theorem table (built : ∀ u, Thread.Built u (g u)) (red : Reduction R)
    (ok : ∀ u, Plain.sound u (g u) (gate u)) (w : Window p A r j z)
    (low : ∀ x y, cost R g gate p A r j z x y<3) :
    (∀ x y, cost R g gate p A r j z x y=1) ∧
    (∀ x y, signal R gate p A r j z x y = ((x && y) && decide (¬joint p A r j))) ∧
    (odd (signal R gate p A r j z) ↔ ¬joint p A r j) := by
  have law (x y) := gate_exact built red ok w x y (low x y)
  have eq (x y) : signal R gate p A r j z x y = ((x && y) && decide (¬joint p A r j)) := by
    have iff := (law x y).2
    by_cases k : joint p A r j
    · simp [k,iff]
    cases x <;> cases y <;> simp [k] at iff ⊢ <;> exact iff
  refine ⟨fun x y => (law _ _).1,eq,?_⟩
  simp [odd,eq]

theorem even_gap (built : ∀ u, Thread.Built u (g u)) (red : Reduction R)
    (ok : ∀ u, Plain.sound u (g u) (gate u)) (w : Window p A r j z)
    (stop : ¬joint p A r j) (flat : ¬odd (signal R gate p A r j z)) :
    ∃ x y, (x && y)=false ∧ signal R gate p A r j z x y=true ∧
      3≤cost R g gate p A r j z x y := by
  have truth : signal R gate p A r j z true true=true := by
    let u := query R p A r j z true true
    apply Bool.eq_true_of_not_eq_false
    intro no
    have live : Stars.live (g u) (Endgame.root u) := ok u _ (Endgame.root_valid u) no
    exact stop (((w.truth true true).mp ((red p _ (w.wide true true)).mp
      ((Plain.zero_live (built u)).mp live))).resolve_left (by decide))
  have failed : ∃ x y, (x && y)=false ∧ signal R gate p A r j z x y=true := by
    by_contra! no
    have zeros (x y) (h : (x && y)=false) : signal R gate p A r j z x y=false :=
      Bool.eq_false_iff.mpr (no x y h)
    exact flat (by rw [odd,zeros false false rfl,zeros false true rfl,zeros true false rfl,truth];rfl)
  obtain ⟨x,y,yes,miss⟩ := failed
  let u := query R p A r j z x y
  have live : Stars.live (g u) (Endgame.root u) := (Plain.zero_live (built u)).mpr
    ((red p _ (w.wide x y)).mpr ((w.truth _ _).mpr (.inl yes)))
  exact ⟨x,y,yes,miss,Endgame.actual_price (built u) live miss⟩

end
end FinalWeave.Parity
#print axioms FinalWeave.Parity.reduce
#print axioms FinalWeave.Parity.public_output
#print axioms FinalWeave.Parity.gate_exact
#print axioms FinalWeave.Parity.table
#print axioms FinalWeave.Parity.even_gap
