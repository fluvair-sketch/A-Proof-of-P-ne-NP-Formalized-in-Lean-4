import CapPair

/-! Summary on the same whole-source decision interface.
The computed answers do not uniquely determine the topology of
the ambient solution space, even when an actual projected lap is
also specified. -/
namespace KnotRoundTrip.Next.Overall.Cap
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (inside join core challenge pins links)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j n : ℕ} {d r : Bool} {p q : Space}

open Fold (winding trigger)
open Fold.Leaf (canonical canonical_iff)
open Spot.Ordered.Screen (slide)

def packaged (z : W) (d : Bool) :=
  let X := Expand.emit d z
  let Y := emit d z
  Y.length=X.length ∧
  Function.Involutive (flip d z) ∧
  (∀ w, (flip d z w).length=w.length ∧
      (ThreeSAT.Witness X w ↔ ThreeSAT.Witness Y (flip d z w))) ∧
  (∀ a, (Thread.best X a ↔ Thread.best Y a) ∧
      (Positive.yes X a ↔ Positive.yes Y a)) ∧
  (∀ G H, Built X G → Built Y H → ∀ D,
      (sound X G D ↔ sound Y H D) ∧ discarded X G D=discarded Y H D ∧
      price X G D=price Y H D ∧ (Register.exactSecond X G D ↔ Register.exactSecond Y H D)) ∧
  Fold.display z '' cube (form d z)=Fold.display z '' cube (Expand.form d z)

theorem paired_data (d : Bool) (z : W) : packaged z d := by
  refine ⟨same _ _,twice _ _,fun w => ⟨size _ _ _,equivalence _ _ _⟩,
    fun a => ⟨(greatest _ _ _).symm,(answers _ _ _).symm⟩,fun G H b p D => ?_,
    (image _ _).1.trans (image _ _).2.symm⟩
  obtain ⟨u,v,w,r⟩ := account p b D
  exact ⟨u.symm,v.symm,w.symm,r.symm⟩

theorem comparison (h : canonical z) (t : trigger z) :
    packaged z false ∧ packaged z true ∧
    (∀ s, compress (stream (hull z) s)=z) ∧
    (∃! q, exceptional z q) ∧
    ¬ContractibleSpace ↥(cube (Expand.form true z)) ∧ ContractibleSpace ↥(cube (form true z)) ∧
    (∀ q∈box z, ContractibleSpace ↥(fiber true z q)) ∧
    ∃ a b, let P := Fold.lap z a b true true false
           let Q := film z a b true false
           (∀ i, Fold.pairAt true z (P i) ∧ pairAt z (Q i) ∧
              Fold.value z (P i)=Fold.value z (Q i) ∧
              Fold.separation z (P i)=Fold.separation z (Q i)) ∧
           (∀ p, ¬slide (Fold.pairAt true z) P (fun _ => p)) ∧
           slide (pairAt z) Q (fun _ => Q 0) := by
  have f := ((canonical_iff _).mp h).1
  have v : Spot.on z := by
    obtain ⟨x,rfl⟩ := f
    exact (Fold.start _).mp t
  obtain ⟨a,u⟩ := Fold.prepare t
  obtain ⟨b,p⟩ := Square.seed v
  have g := paired u t.1 p
  exact ⟨paired_data _ _,paired_data _ _,fun s => (frozen _ s).trans (Fold.Leaf.restored h),
    (anomaly f).mpr t,(unfilled f t.1).mpr t,contract t.1 _,fun _ h => single h _,
    a,b,g.1,g.2.2.2.2.2⟩

theorem unrestricted (x : W) (d : Bool) :
    emit d∈FP ∧ (form d (compress x)).Is3CNF ∧
    (emit d (compress x)∈ThreeSAT.language ↔ x∈ThreeSAT.language) ∧
    compress (emit d (compress x))=compress x ∧
    packaged (compress x) d ∧
    (x∈ThreeSAT.language → ContractibleSpace ↥(cube (form d (compress x)))) :=
  ⟨fast d,typed _ _,(truth _ _).trans (viable _),reentry _ _,paired_data _ _,
    fun p => contract ((viable _).mpr p) _⟩
end
end KnotRoundTrip.Next.Overall.Cap
