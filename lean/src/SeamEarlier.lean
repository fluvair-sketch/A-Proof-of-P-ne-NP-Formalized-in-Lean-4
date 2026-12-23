import SeamBit

/-! Agreement on the initial segment preserves every old clause,
including the old guarded data and projection. -/
namespace KnotRoundTrip.Next.Seam
open Flags (Graph base blend unit model high slack face)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Spot.Free (board)
open Chambers (width vertex)
open Chambers.Geo (corner cube)
open Spot (proj)
open Flags (wire site read insertAt)
variable {G : Graph} {d : Bool} {w z v : W} {p q r y : Space} {i j : ℕ}

open TapeCuts (skip)
open Spot (spare cut)
variable {a b : TotalAssignment}
def agree (G : Graph) (z : W) (a b : TotalAssignment) :=
  ∀ i, i<post G z → a i=b i

theorem visible (h : agree G z a b) : Spot.project z a=Spot.project z b := by
  funext i
  have l := (far G z).2
  by_cases v : i<Spot.n z
  · rw [Spot.visible _ _ _ v,Spot.visible _ _ _ v]
    apply h
    unfold spare at l;omega
  simp only [Spot.project,Chambers.trim,ite_eq_right v]

theorem old (t : agree G z a b) :
    CNF.evalTotal a (Spot.Ordered.print true z)=true ↔
      CNF.evalTotal b (Spot.Ordered.print true z)=true := by
  have u := (far G z).2
  have q := (far G z).1
  have e : CNF.evalTotal (skip 2 a) (NameSwap.pivot (Spot.data z)) =
      CNF.evalTotal (skip 2 b) (NameSwap.pivot (Spot.data z)) := by
    apply CNF.evalTotal_eq_of_agree_internal
    intro c h l r
    have v := ((Clause.var_le_maxVar r).trans (CNF.clause_maxVar_le_maxVar h)).trans
      (CNF.maxVar_le_encode_length _)
    apply t
    rw [spare,cut,NameSwap.off,(NameSwap.pivot_spec _).1] at u
    omega
  have m : CNF.evalTotal (skip (cut z) a) (Elevator.Middle.expand z) =
      CNF.evalTotal (skip (cut z) b) (Elevator.Middle.expand z) := by
    apply CNF.evalTotal_eq_of_agree_internal
    intro c h l r
    have v := ((Clause.var_le_maxVar r).trans (CNF.clause_maxVar_le_maxVar h)).trans
      (CNF.maxVar_le_encode_length _)
    apply t
    unfold spare Spot.n width at u
    omega
  rw [Flags.original,Flags.original,e,m,visible t,t 0 (by omega),t 1 (by omega),t 2 (by omega)]

theorem data_ok (t : agree G z a b) :
    Flags.qualifies G z a ↔ Flags.qualifies G z b := by
  have v (j) (r : j<G.size) : Flags.bit a z j=Flags.bit b z j :=
    Lit.evalTotal_eq_of_agree_internal _ (t _ (below _ r))
  have x : (∀ i, i<G.size → a (wire G z i)=false ∨ Flags.bit a z i=true ∨
      a (wire G z (i+1))=true) ↔
      ∀ i, i<G.size → b (wire G z i)=false ∨ Flags.bit b z i=true ∨ b (wire G z (i+1))=true := by
    refine forall_congr' fun i => forall_congr' fun l => ?_
    rw [t _ (lowWire _ l.le),v i l,t _ (lowWire _ l)]
  rw [Flags.qualifies,Flags.qualifies,x,t _ (lowWire _ le_rfl)]
  refine and_congr_right fun _ => and_congr_right fun _ =>
    forall_congr' fun i => forall_congr' fun l =>
    forall_congr' fun j => forall_congr' fun r => ?_
  rw [v i l,v j r]

theorem previous (t : agree G z a b) :
    CNF.evalTotal a (Flags.formula G true z)=true ↔ CNF.evalTotal b (Flags.formula G true z)=true := by
  rw [Flags.logic,Flags.logic,old t,data_ok t]

theorem preserves (G : Graph) (z v : W) :
    agree G z (Assignment.get (rewriteWord G z v)) (Assignment.get v) :=
  fun _ l => rest _ l.ne

theorem unchanged (G : Graph) (z v : W) :
    Spot.forget z (rewriteWord G z v)=Spot.forget z v ∧
    (∀ t, Spot.k15 (rewriteWord G z v) t ↔ Spot.k15 v t) := by
  refine ⟨?_,fun _ => by rw [Spot.k15,Spot.k15,signal]⟩
  apply List.ext_getElem
  · simp [Spot.forget,length]
  intro i m h
  have l := visible (preserves G z v)
  rw [←Spot.removed,←Spot.removed] at l
  simpa only [Assignment.get,List.getElem?_eq_getElem m,List.getElem?_eq_getElem h,
    Option.getD_some] using congrFun l i

end
end KnotRoundTrip.Next.Seam
