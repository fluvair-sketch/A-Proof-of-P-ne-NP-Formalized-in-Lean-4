import PlainPins

/-! A fair control at the very width used by the width-two K15 rows.
Replace the eight-prefix row by a framed prefix history of equal length.
These are different records. The frame and its inverse are ordinary FP. -/
namespace BarrierRoundTrip.Plain.Control
open Complexity
open Stars (W)
open PNP.TriangleSimulation (signature)
open scoped Classical
noncomputable section

def tailWidth (z : W) := 2*((pairFst z).length+1-(pairSnd z).length)+176
def wide (z : W) := pair (pairFst z) (pair (pairSnd z) (List.replicate (tailWidth z) false))

theorem wide_fp : wide ∈ FP := by
  have base := (UnaryFn.const 2).mul
    (((UnaryFn.length pairFst_mem_FP).add (UnaryFn.const 1)).sub (UnaryFn.length pairSnd_mem_FP))
  have len : UnaryFn tailWidth := base.add (UnaryFn.const 176)
  exact mem_FP_pair pairFst_mem_FP (mem_FP_pair pairSnd_mem_FP (len.replicate_mem_FP false))

theorem restored (x p : W) : Trace.unpack (wide (pair x p))=pair x p := by
  simp only [Trace.unpack,wide,pairFst_pair,pairSnd_pair]

theorem bytes {x p : W} (le : p.length ≤ x.length+1) :
    (wide (pair x p)).length = 4*x.length+182 := by
  simp only [wide,tailWidth,pairFst_pair,pairSnd_pair,pair_length,List.length_replicate]
  omega

theorem radius (s : W) (p : W) (le : p.length ≤ (formula s).encode.length+1) :
    (wide (pair (formula s).encode p)).length + 2 = 2^Static.exponent (source s) 2 := by
  rw [bytes le,Static.exponent,Nat.pow_add _ _ 2,← Static.power,formula]
  omega

theorem width_of_row (s : W) (p : W) (le : p.length ≤ (formula s).encode.length+1)
    (a : W) (size : a.length=2) (i : SecondExchange.Slot 7) :
    (wide (pair (formula s).encode p)).length =
      (SecondExchange.wire (FixedTests.packed (Static.root (source s) 2)) (Static.main a i)).length :=
  Nat.add_right_cancel ((radius s p le).trans
    (Static.radius Static.first (source s) 2 _ size i).symm)

theorem blind (s : W) (p q : W) (hp : p.length ≤ (formula s).encode.length+1)
    (hq : q.length ≤ (formula s).encode.length+1) :
    Trace.look wide 2 (formula s).encode p = Trace.look wide 2 (formula s).encode q := by
  let X := (formula s).encode
  let parts := fun t => pair t (List.replicate (tailWidth (pair X t)) false)
  have eq (t : W) : wide (pair X t)=pair X (parts t) := by
    simp only [wide,pairFst_pair,pairSnd_pair,parts]
  rw [Trace.look,Trace.look,eq,eq]
  refine PowerCone.paired _ _ _ ?_ (Static.exponent (source s) 2) ?_
  · rw [← eq,← eq,bytes hp,bytes hq]
  · rw [← eq];exact radius _ _ hp

/-- Higher fixed levels can distinguish parity of the true depth.
The equal total frame length does not hide the prefix separator. -/
theorem higher :
    ∃ k, ∀ x p q, Trace.look wide k x p = Trace.look wide k x q →
      (p.length%2=1 ↔ q.length%2=1) := by
  let Q : Language := {z | (pairSnd (Trace.unpack z)).length%2=1}
  have get := mem_FP_comp Trace.unpack_fp pairSnd_mem_FP
  have small : Q ∈ P := FPPred.mem_P (FPPred.eq
    ((UnaryFn.length get).mod (UnaryFn.const 2)) (UnaryFn.const 1))
  obtain ⟨k,read⟩ := (FixedTests.test_iff Q).mp small
  refine ⟨k,fun x p q same => ?_⟩
  have h : wide (pair x p) ∈ Q ↔ wide (pair x q) ∈ Q :=
    decide_eq_decide.mp (read.constant_on_types (u:=wide (pair x p)) (v:=wide (pair x q)) same)
  simpa only [Q,Set.mem_ofPred_eq,restored,pairSnd_pair] using h

/-- The same framing is also valid in the previous all-level
equivalence on the hard family. -/
theorem general {g : W → W} (fp : g ∈ FP) (ok : ∀ x, Thread.Built x (g x)) :
    (∀ k n, Trace.blocked g wide k n) ↔ P ≠ NP := by
  refine ⟨fun all => (Trace.equivalence fp ok).2.mp ?_,
    fun ne => Trace.after_fp fp ok ne wide_fp⟩
  exact Trace.reflect Trace.unpack_fp restored fun k => all k 1
end
end BarrierRoundTrip.Plain.Control
#print axioms BarrierRoundTrip.Plain.Control.width_of_row
#print axioms BarrierRoundTrip.Plain.Control.blind
#print axioms BarrierRoundTrip.Plain.Control.higher
#print axioms BarrierRoundTrip.Plain.Control.general
