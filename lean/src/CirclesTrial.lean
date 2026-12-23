import CirclesResult

/-! Superpolynomially many necessary homotopy generators and a
correct, reliable crossing occur in the very same input family.
The decision time includes the full P input and all memory writes. -/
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
open Fold.Leaf (revise stop broke)
open Cache (machine clock Verified)
def index (m : ℕ) := 2*size m-2

theorem seen (m : ℕ) (d : Bool) : (panel m d)[index m]?=some d := by
  rw [index,←length,show 2*((pfx m).length+6)-2=place (pfx m).length by unfold place;omega]
  exact (Fold.Leaf.prefix_at _ _).2
theorem scheduled (m : ℕ) (d : Bool) : stop (panel m d)=index m := by
  rw [stop,Fold.Leaf.stride,count,index,place];have := length m;omega

theorem change (m : ℕ) (d : Bool) : d=true ↔ panel m d∈revise review :=
  (detected m d).symm.trans (not_not.symm.trans (not_congr (Fold.answer _)).symm)

theorem positive (m : ℕ) (d : Bool) (i : Bool) :
    ThreeSAT.Witness (emit i (panel m d)) (payload (anchor (panel m false))) := by
  rw [←common_address m d,anchor,ite_eq_left (clean_at _ _)]
  exact (Fold.fixed (clean_at _ _) _).2

structure Cross {r : ℕ} (M : TM r) (T : ℕ → ℕ) (g : W → W) (m : ℕ) : Prop where
  contact : Motion.Common (machine M) (panel m false) (panel m true) (index m) (index m+1)
  pivotal : broke (machine M) Fold.Row.legal (panel m false) (index m+1)
  verifies : ∀ d, Verified M T (panel m d) (index m) d
  fixed : ∀ d, anchor (panel m d)=anchor (panel m false)
  actual : ∀ d i, ThreeSAT.Witness (emit i (panel m d)) (payload (anchor (panel m false)))
  truth : ∀ d, let z := panel m d
               Fold.exactAt g false Fold.initial z ∧ Fold.exactAt g true review z ∧
               (review z (anchor (panel m false))=false ↔ d=true) ∧
               price (emit true z) (g (emit true z)) (delay z)=(if d then 3 else 1)
  obstruction : ∃! q, Cap.exceptional (panel m true) q
  surjection : Function.Surjective (winding m)

theorem combined :
    ∃ g∈FP, (∀ x, Built x (g x)) ∧ Public review ∧ Fold.reliable g true review ∧
    ∃ n d : ℕ, ∃ M : TM n, ∃ T, M.DecidesInTime (revise review) T ∧ BigO (clock T) (·^d) ∧
    (machine M).DecidesInTime (revise review) (clock T) ∧ Cache.physical (machine M) ∧
    (∀ m, Cross M T g m) ∧
    (∀ p : Polynomial ℕ, ∃ k, ∀ m≥k, ∀ n, ∀ f : Fin n → Classes m,
      (∀ W, Generates f W) → p.eval (panel m true).length<n) := by
  obtain ⟨g,p,b⟩ := Thread.build
  obtain ⟨_,n,M,T,q,t⟩ := Set.mem_iUnion.mp (Fold.Leaf.public_test Fold.review_fp)
  obtain ⟨d,h⟩ := Cache.poly t
  refine ⟨g,p,b,Fold.review_fp,Fold.honest b,n,d,M,T,q,h,Cache.decides _ q,Cache.schedule M,
    fun m => ?_,fun p => ?_⟩
  · have c : Cache.Cut (panel m false) (panel m true) (index m) := at_cut m
    have u := Fold.Leaf.always M c.lt
    have v := Fold.Leaf.always M (c.lt.trans_eq c.length)
    obtain ⟨a,_,e⟩ := Motion.same_visit (machine M) c u.1
    refine ⟨⟨u,v,a,e⟩,?_,fun d => Cache.verifies M q (seen _ _) (change m d),
      common_address m,positive m,fun d => ?_,(cleared _ _).mpr rfl,onto _⟩
    · have f := Fold.Leaf.diagonal (machine M) (actual m false)
        (Fold.Leaf.always M (Fold.Leaf.spatial (actual m false)).1)
      rw [scheduled] at f
      exact f.mpr (pivotal _ _)
    obtain ⟨h,i,r,k,_⟩ := payment b m d
    exact ⟨h,i,r,k⟩
  obtain ⟨k,v⟩ := eventually_large p
  exact ⟨k,fun m h _ f a => (v m h).trans_le (lower f a)⟩
end
end KnotRoundTrip.Next.Overall.Circles
