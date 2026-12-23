import FiberAttach
import PlainSeal

/-! Rewire the raw K15 incidence relation BEFORE its existential union.
For the tagged crossing route connect old output mate(j) to new port j.
The new connection itself preserves a, i, and the full witness w.
There is no second pass, added register, or lookup of the lost address. -/
namespace BarrierRoundTrip.Plain
open Complexity LivePairs SecondExchange
open Stars (W vertex edge live)
open Weave.OddCube (Corner Filling Odd conv conv_involutive)
open Weave.Cauchy (encode encode_injective)
open scoped Classical
noncomputable section

def cable (a : W) (i j : Corner) := Static.main a (e i) (e (Cut.mate j))
def routed (y a : W) (i j : Corner) (w : W) :=
  vertex y a ∧ Cut.tag (cable a i j) = true ∧ Follow.Ext (pairFst y,cable a i j) w

theorem public_cable (i j : Corner) : (fun a => cable a i j) ∈ FP :=
  Static.entry_fp id_mem_FP _ _

theorem public_routing (i j : Corner) :
    FPPred (fun t => routed (pairFst (pairFst t)) (pairSnd (pairFst t)) i j (pairSnd t)) := by
  have y := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have a := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have line := mem_FP_comp a (public_cable i j)
  exact (Stars.vertex_fp y a).and ((Cut.tag_public.comp line).and
    (Board.ext_fp (mem_FP_comp y pairFst_mem_FP) line pairSnd_mem_FP))

theorem at_port (a : W) (i : Corner) : cable a i i = Stars.stem a := by
  simp only [cable,Static.main,Static.rows,Pinned.make,Equiv.symm_apply_apply,
    (Cut.corners i (Cut.mate i)).2.mpr rfl,Stars.stem]

/-- Actual equality of the witnesses, not just equality of two bits. -/
theorem literal {y : W} (b : Shores.linked y) (a : W) (i j : Corner) (w : W) :
    routed y a i j w ↔ j=i ∧ edge y a w := by
  constructor
  · rintro ⟨v,tag,cert⟩
    have track := (b a v).2.2.1
    have yesAt : yes (cell (Static.base y) (Static.main a) (e i) (e (Cut.mate j))) :=
      ⟨w,cert⟩
    have same : j=i := by
      rcases (track.1 _ _).mp yesAt with h|⟨h,_⟩
      · unfold cable at tag
        rw [h,track.2.1 i] at tag
        contradiction
      · exact (Cut.mate_twice j).symm.trans ((congrArg Cut.mate h).trans (Cut.mate_twice i))
    subst j
    rw [at_port] at cert
    exact ⟨rfl,v,cert⟩
  · rintro ⟨rfl,v,cert⟩
    refine ⟨v,(b _ v).2.2.1.2.2 _,?_⟩
    rwa [at_port]

def wire (y a : W) (r : Filling) : Filling :=
  fun i => decide (∃ j : Corner, r j=true ∧ ∃ w, routed y a i j w)
def direct (y a : W) := Cut.lane false (Static.base y) (Static.main a)
def cut (y a : W) (f : Filling) := Cut.through f (wire y a)
def same (y a : W) (f : Filling) := Cut.through f (direct y a)
def series (y a : W) (f r : Filling) := cut y a f (same y a f r)
def parallel (y a : W) (f : Filling) :=
  Cut.through f (fun r => Cut.union (direct y a r) (wire y a r))

theorem wire_form {y : W} (b : Shores.linked y) (a : W) (r : Filling) :
    wire y a r = if live y a then r else Cut.blank := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [wire,decide_eq_true_eq]
  simp only [literal b]
  by_cases h : live y a
  · rw [ite_eq_left h]
    obtain ⟨w,p⟩ := h
    exact ⟨fun ⟨j,e,_,same,_⟩ => same ▸ e,fun eq => ⟨i,eq,w,rfl,p⟩⟩
  · rw [ite_eq_right h]
    exact ⟨fun ⟨_,_,w,_,edge⟩ => (h ⟨w,edge⟩).elim,fun no => (Bool.false_ne_true no).elim⟩

theorem single_pass {y : W} (b : Shores.linked y) (a : W) {f : Filling}
    (odd : Odd f) (r : Filling) :
    cut y a f r = if live y a then r else Cut.blank := by
  rw [cut,Cut.through,wire_form b]
  split
  · exact conv_involutive odd _
  · exact Cut.zero _

/-- All old witnesses in the crossing lane are preserved. The new
incidence is diagonal. The disjunction of both diagonal lanes is total.
Requiring both legs to work gives a different operator. -/
theorem modes {y a : W} (b : Shores.linked y) (v : vertex y a)
    {f : Filling} (odd : Odd f) (r : Filling) :
    same y a f r = r ∧ parallel y a f r = r ∧
      series y a f r = if live y a then r else Cut.blank := by
  have track := (b a v).2.2.1
  have straight : same y a f r = r := Cut.diagonal track odd r
  refine ⟨straight,?_,?_⟩
  · have unite (z : Filling) : Cut.union (direct y a z) (wire y a z) = z := by
      rw [direct,Cut.straight track,wire_form b]
      funext i;split
      · exact Bool.or_self _
      · exact Bool.or_false _
    rw [parallel,Cut.through,unite,conv_involutive odd]
  · rw [series,straight,single_pass b a odd]

theorem nonzero {r : Filling} (odd : Odd r) : Cut.blank ≠ r := by
  intro e
  apply Cut.odd_moves odd
  rw [← e]
  rfl

theorem test {y a : W} (b : Shores.linked y) (v : vertex y a)
    {f r : Filling} (hf : Odd f) (hr : Odd r) :
    (encode (series y a f r)=encode r ↔ live y a) ∧
    (encode (series y a f r)≠encode r ↔ Static.value (Static.base y) a=1) := by
  have hit : encode (series y a f r)=encode r ↔ live y a := by
    rw [show encode (series y a f r) = encode r ↔ series y a f r=r from
      ⟨encode_injective,fun h => congrArg encode h⟩,(modes b v hf r).2.2]
    by_cases h : live y a <;> simp [h,nonzero hr]
  exact ⟨hit,(not_congr hit).trans ((b _ v).2.2.2).symm⟩

/-- One transparent ordinary circuit preserves even the formerly
escaping concrete witness. Requiring the entire circuit at the old
vacancy to pass a nonzero test signal fails on exactly that address. -/
theorem same_ticket {x y h : W} (b : Thread.Built x y) (u : Shores.hole y h)
    (f r : Filling) (hf : Odd f) (hr : Odd r) :
    (∀ i w, edge y (Thread.flip h) w → routed y (Thread.flip h) i i w) ∧
    series y (Thread.flip h) f r = r ∧ series y h f r = Cut.blank ∧
    parallel y h f r = r ∧
    (∀ a, vertex y a → (encode (series y a f r)≠encode r ↔ a=h)) := by
  have liveF := Thread.partner b u
  refine ⟨fun i w e => (literal b.1 _ i i w).mpr ⟨rfl,e⟩,?_,?_,(modes b.1 u.1 hf r).2.1,?_⟩
  · rw [(modes b.1 liveF.1 hf r).2.2,ite_eq_left liveF.2]
  · rw [(modes b.1 u.1 hf r).2.2,ite_eq_right u.2]
  · intro a v
    rw [(test b.1 v hf hr).2,(b.1 _ v).2.2.2]
    exact (and_iff_right v).symm.trans (Thread.singleton b u a)

end
end BarrierRoundTrip.Plain
#print axioms BarrierRoundTrip.Plain.public_routing
#print axioms BarrierRoundTrip.Plain.literal
#print axioms BarrierRoundTrip.Plain.modes
#print axioms BarrierRoundTrip.Plain.test
#print axioms BarrierRoundTrip.Plain.same_ticket
