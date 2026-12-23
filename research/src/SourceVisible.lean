import SourceBoundary

/-! Explicit upper control for inspection of a whole board. The number
of answers here grows with the printed width. These tests can be read
by a single P predicate. The theorem asserts visibility, not efficient
evaluation of an arbitrary predicate on the resulting bit vector. -/
namespace KnotRoundTrip.Next.Feasible.Source
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Reserve (node width guess)
open Spot.Ordered (obstruction)
open scoped Classical
noncomputable section

def bitAt : Language :=
  {z | Assignment.get (pairFst z) (pairSnd z).length=true}
theorem plain : bitAt∈P := FPPred.mem_P (FPPred.getBit pairFst_mem_FP UnaryFn.index)
def columns (x : W) : Fin (width x) → ℕ := fun i => i.val

theorem recovers {x p t : W} (h : equal bitAt (columns x) x p t) :
    node x p=node x t := by
  have a : (node x p).length=width x := Reserve.length _ _
  have b : (node x t).length=width x := Reserve.length _ _
  apply List.ext_getElem (a.trans b.symm)
  intro i u v
  have same := h ⟨i,u.trans_eq a⟩
  apply Bool.eq_iff_iff.mpr
  simpa [bitAt,columns,guess,Assignment.get,u,v] using same

theorem full (x : W) :
    Good (width x) Polynomial.X x (columns x) ∧
    ¬clash bitAt (columns x) x ∧
    ¬resists bitAt Polynomial.X (width x) x := by
  have g : Good (width x) Polynomial.X x (columns x) :=
    fun _ => by simp [limit,columns]
  have c : ¬clash bitAt (columns x) x := by
    rintro ⟨p,t,_,_,a,b,h⟩
    exact b (show node x t∈obstruction from recovers h ▸
      (show node x p∈obstruction from a))
  exact ⟨g,c,fun h => c (h _ g)⟩

/-- Even an arbitrary source-dependent test menu must be fixed in
cardinality before the source is chosen. Compare that order with
the preceding theorem. -/
theorem boundary :
    (PNP.ArithmeticTransfer.SourceTransfer ↔ all) ∧
    (PNP.ArithmeticTransfer.SourceTransfer ↔ ∃ u v, Limit u v) ∧
    (obstruction∈Reserve.tests ↔ P=NP) ∧ bitAt∈P ∧
    (∀ x, ¬clash bitAt (columns x) x) ∧ Reserve.extraTest∈P ∧
    ∀ x∈ThreeSAT.language, ∃ w, w.length≤x.length+1 ∧ ThreeSAT.Witness x w ∧
      Reserve.success Reserve.extraTest x w :=
  ⟨condition.2.symm,exact_boundary.symm,Reserve.verdict.1,plain,
    fun x => (full x).2.1,Reserve.check,fun _ t => Reserve.known_witness t⟩

end
end KnotRoundTrip.Next.Feasible.Source
