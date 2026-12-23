import CirclesRank
import CirclesPrice
import ExpoTruth

/-! One uniform public rule works on a family whose intrinsic
based-loop complexity exceeds every polynomial of the public input
length. The lower bound is on generators, not on the decision time. -/
namespace KnotRoundTrip.Next.Overall.Circles
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (emit inside join core challenge)
open Fold (trigger L datum target localAt)
open Fold.Leaf (canonical publicBoard ending)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j m n : ℕ} {d : Bool} {p q : Space}

open Fold (review delay anchor)
open Fold.Leaf (decision stop)

theorem eventually_large (p : Polynomial ℕ) :
    ∃ M, ∀ m≥M, p.eval (panel m true).length<2^m := by
  let B : Polynomial ℕ := 36*Polynomial.X*Polynomial.X+102*Polynomial.X+96
  let q := p.comp B + 1
  have h := BigO.of_polynomial_bound q (f:=fun i => q.eval i) (fun _ => le_rfl)
  obtain ⟨n,b⟩ := Expo.below h
  refine ⟨n,fun m k => ?_⟩
  have r := b m k
  rw [bits]
  rw [Nat.lt_iff_add_one_le]
  simpa [q,B,Polynomial.eval_comp,Expo.limit] using r

theorem pivotal (M : TM n) (m : ℕ) : panel m false∈decision M := by
  have s : stop (panel m false)=place (pfx m).length := by
    rw [stop,Fold.Leaf.stride,count,←length,Nat.add_sub_cancel]
  obtain ⟨u,v⟩ := (Fold.Leaf.canonical_iff _).mp (actual m false)
  refine ⟨u,v,?_⟩
  rw [s,panel,Fold.Leaf.public_change,←encoded,←encoded,
    ←readout,←readout]
  have r (d : Bool) :
      Elevator.Middle.col false (panel m d)∈SAT.language ↔ d=true :=
    (and_iff_right (clean_at _ _)).symm.trans (transition _ _)
  rw [r,r];decide

theorem cleared (m : ℕ) (d : Bool) :
    (∃! q, Cap.exceptional (panel m d) q) ↔ d=true :=
  (Cap.anomaly ((Fold.Leaf.canonical_iff _).mp (actual _ _)).1).trans (transition _ _)

theorem reliable :
    ∃ g∈FP, (∀ x, Built x (g x)) ∧
      Public Fold.initial ∧ Public review ∧ Fold.reliable g true review ∧
      Public delay ∧ Fold.reliable g true delay ∧
      (∀ m d, let z := panel m d
              Fold.exactAt g false Fold.initial z ∧ Fold.exactAt g true review z ∧
              (review z (anchor (panel m false))=false ↔ d=true) ∧
              price (emit true z) (g (emit true z)) (delay z)=(if d then 3 else 1)) ∧
      ∀ p : Polynomial ℕ, ∃ m, (∃! q, Cap.exceptional (panel m true) q) ∧
        (∀ n, ∀ f : Fin n → Classes m, (∀ w, Generates f w) → p.eval (panel m true).length<n) ∧
        Function.Surjective (winding m) ∧ (∀ U V, winding m (U.trans V)=winding m U+winding m V) ∧
        ContractibleSpace ↥(cube (Cap.form true (panel m true))) := by
  obtain ⟨g,f,b⟩ := Thread.build
  refine ⟨g,f,b,Fold.initial_fp,Fold.review_fp,Fold.honest b,Fold.delay_fp,Fold.safe_delay b,
    fun m d => ?_,fun p => ?_⟩
  · obtain ⟨u,v,e,r,_⟩ := payment b m d
    exact ⟨u,v,e,r⟩
  obtain ⟨m,r⟩ := eventually_large p
  exact ⟨m,(cleared _ _).mpr rfl,fun n k l => (r m le_rfl).trans_le (lower k l),
    onto m,additive,Cap.contract (clean_at m true) true⟩
end
end KnotRoundTrip.Next.Overall.Circles
