import OwnCubeOriginDynamic

/-! A fixed pair of genuine visits produces one original charged
code. The logic is stated on the original serialized Q checker,
including inactive challenges and out-of-range words. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open Slice
variable {k t u i j R : ℕ} (A : TM k) (x : Qualified A)
    {C G : RawCircuit} {f y : Cfg 1 (machine A).toTM.Q}

def Class (b : Addr) (G : RawCircuit) :=
  Slice.original A x G ∧ ∀ r, Shore.rawTest (Shore.page A x.val) G.encode r≠[true] ↔
    Initial (packet A x) b r

theorem current (e : EndAt A x t R f C)
    (path : (machine A).toTM.reachesIn u (packet A x).cfg y)
    (pos : (y.work 0).head=j) : At (packet A x) C u j := by
  intro m a v fit yes
  have ctrl := ((e.exactRead _ _ _ _ fit).mp yes).1.2
  have now : Motion.frame (machine A).toTM (packet A x).cfg u=y :=
    Elevator.Third.sim _ path
  change Motion.same (Physical.model A) m (viewMeta (Motion.frame (machine A).toTM (packet A x).cfg u)) at ctrl
  rw [now] at ctrl
  exact ctrl.2.2.1.trans pos

theorem to_start (bank : Paid A x t) (path : (machine A).toTM.reachesIn t (packet A x).cfg f) :
    ∃ G, Class A x (Slice.heads (viewMeta f)) G := by
  obtain ⟨R,z,C,e,charge⟩ := bank
  have eq := TM.reachesIn_right_unique path e.path
  subst z
  obtain ⟨G,wf,sz,stat⟩ := OriginCut.mask (packet A x) C e.wf (Slice.heads (viewMeta f))
  have diff : distinctB (Slice.heads (viewMeta f))=true := by
    rw [distinctB_correct]
    intro a b same
    fin_cases a <;> fin_cases b <;> first | rfl | cases same
  refine ⟨G,charge G wf (by omega),fun r => ?_⟩
  change Shore.rawTest ((family A).packet x) G.encode r≠[true] ↔ _
  rw [ne_eq,Slice.worker]
  apply pull_iff stat diff
  intro fail
  have bad := (Slice.boundary_iff A x e r).mp (mt (Slice.worker A x C r).mp fail)
  obtain ⟨m,a,v,dec,_,same,_⟩ := bad
  exact ⟨t,m,a,v,dec,by rw [Slice.heads,Slice.heads,same.2.2.1,same.2.2.2]⟩

theorem two_visits (bank : Paid A x t) (order : u<t)
    (early : (machine A).toTM.reachesIn u (packet A x).cfg y)
    (late : (machine A).toTM.reachesIn t (packet A x).cfg f)
    (fst : (y.work 0).head=j) (snd : (f.work 0).head=i) (ne : i≠j) :
    ∃ G, Class A x (slot i j) G := by
  obtain ⟨R,z,C,e,charge⟩ := bank
  have eq := TM.reachesIn_right_unique late e.path
  subst z
  obtain ⟨G,wf,sz,s⟩ := OriginCut.compile (packet A x) C e.wf i j u
  have first := current A x e early fst
  have room := Size.spare A x
  have limit : (packet A x).d<2^(packet A x).w := by omega
  refine ⟨G,charge G wf sz,fun r => ?_⟩
  change Shore.rawTest ((family A).packet x) G.encode r≠[true] ↔ _
  rw [ne_eq,Slice.worker]
  apply s.exact ne first limit
  intro fail
  have bad := (Slice.boundary_iff A x e r).mp (mt (Slice.worker A x C r).mp fail)
  obtain ⟨m,a,v,dec,_,same,_⟩ := bad
  exact ⟨t,m,a,v,dec,order,same.2.2.1.trans snd⟩

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.current
#print axioms CoastlineQ.Own.Cube.OriginCut.to_start
#print axioms CoastlineQ.Own.Cube.OriginCut.two_visits
