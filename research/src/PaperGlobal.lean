import PaperSpectrum
import PaperEfficient

/-! The entire public circuit is processed before the choice of a
labelled address. The canonical representative is no longer than
the original string. There is no explicit table of 2^n addresses,
no private lookup key, and no postulated free truth oracle. -/
namespace Elevator.Paper.Spectrum
open Complexity LivePairs FixedTests SecondExchange BarrierRoundTrip
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

theorem test (eq : P=NP) {f g : W → W} (u : f∈FP) (v : g∈FP) (i j : Corner) :
    FPPred (fun x => occupies (f x) (g x) i j) := by
  let B := polyExistsLang (Polynomial.X+1) (Static.rules i j)
  have ok : B∈P := eq.symm ▸ exists_bound _ (Static.public_rules i j)
  have p : FPPred (fun z => z∈B) := exists_decisionFn_of_mem_P ok
  apply (p.comp (mem_FP_pair u v)).of_iff
  intro x
  have h := Static.flag (f x) (g x) i j
  rw [UniformStack.cells,decide_eq_true_eq] at h
  exact h

def compareAt (w : W) := ∀ i j, occupies (pairFst (pairFst w)) (pairSnd w) i j ↔
  occupies (pairSnd (pairFst w)) (pairSnd w) i j

theorem compare_fp (eq : P=NP) : FPPred compareAt := by
  apply Context.finite_all
  intro i
  apply Context.finite_all
  intro j
  have p := test eq (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairSnd_mem_FP i j
  have q := test eq (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairSnd_mem_FP i j
  exact ((p.and q).or (p.not.and q.not)).of_iff fun _ => by tauto

theorem bound (x : W) : Same (pairFst x) (pairSnd x) ↔
    ∀ a : W, a.length≤x.length → compareAt (pair x a) := by
  simp only [compareAt,pairFst_pair,pairSnd_pair]
  constructor
  · exact fun h a _ => h a
  · intro h a i j
    by_cases le : a.length≤x.length
    · exact h a le i j
    · exact iff_of_false (fun p => le ((Static.bound p.1).trans (pairFst_length_le x)))
        (fun p => le ((Static.bound p.1).trans (pairSnd_length_le x)))

theorem check (eq : P=NP) : Representative.Fast Same := by
  let D : Language := {z | compareAt z}
  have p : D∈P := FPPred.mem_P (compare_fp eq)
  have allP : FPPred (fun x => Same (pairFst x) (pairSnd x)) :=
    (Representative.universal eq p).of_iff fun x => (bound x).symm
  intro f g s t
  exact (allP.comp (mem_FP_pair s t)).of_iff fun z => by rw [pairFst_pair,pairSnd_pair]

def fold (y : W) := Representative.choose Same equivalence y
theorem represents (y : W) : Same y (fold y) := (Representative.chosen Same equivalence y).1
theorem canonical (y z : W) : fold y=fold z ↔ Same y z :=
  Representative.canonical Same equivalence _ _
theorem shortest {y z : W} (h : Same y z) : (fold y).length≤z.length :=
  Representative.min_size Same equivalence y z h
theorem idempotent (y : W) : fold (fold y)=fold y :=
  Representative.fixed Same equivalence y

theorem necessary (C : W → W) (faithful : ∀ x y, C x=C y → Same x y) :
    ∀ x y, C x=C y → fold x=fold y :=
  fun x y e => (canonical _ _).mpr (faithful x y e)

theorem erased (x : W) :
    fold (Boundary.before x)=fold (Boundary.after x) ↔ x∉SAT.language :=
  (canonical _ _).trans (contrast x)

theorem complete_cost : fold∈FP ↔ P=NP := by
  constructor
  · intro fp
    have both (x : W) : Boundary.Equal fold x ↔ Boundary.sameTask x :=
      (erased x).trans (Boundary.label x).symm
    exact Boundary.exact_cost.mp ⟨fold,fp,fun x => (both x).mp,fun x => (both x).mpr⟩
  · exact fun eq => Representative.compress_fp equivalence eq (check eq)

theorem directions (y : W) (a : W) :
    Panel.gate (pair (fold y) a)=Panel.gate (pair y a) := by
  have v := legal (represents y) a
  by_cases s : Static.valid y a
  · rw [Panel.held (v.mp s),Panel.held s]
    have b (t) : Middle.allow (Circuit.support (fold y) a) t=Middle.allow (Circuit.support y a) t :=
      Bool.eq_iff_iff.mpr ((Circuit.bit _ _ _).trans
        ((phase (represents y) s t).symm.trans (Circuit.bit _ _ _).symm))
    exact Prod.ext (b false) (b true)
  · have q := mt v.mpr s
    simp only [Panel.gate,pairFst_pair,pairSnd_pair,Circuit.mixed,Set.mem_ofPred_eq,
      s,q,false_and]

theorem later (y a t : W) :
    Panel.joint (Panel.pack (fold y) a t)=Panel.joint (Panel.pack y a t) := by
  rw [Panel.sealed,Panel.sealed,directions]

end
end Elevator.Paper.Spectrum
#print axioms Elevator.Paper.Spectrum.erased
#print axioms Elevator.Paper.Spectrum.complete_cost
#print axioms Elevator.Paper.Spectrum.later
