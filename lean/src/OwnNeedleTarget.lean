import OwnNeedleCompile
import OwnSliceClock
import OwnSliceEssential

/-! For the one-bit family, establish a full unmasked prefix first
as a semantic comparison. Only the actually serialized masked code
is charged in the original checker. -/
namespace CoastlineQ.Own.Needle
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits viewCell viewMeta NativeFits)
open Quant Slice
open scoped Classical
noncomputable section

variable {j R H t : ℕ} {A : TM j} {x : Qualified A}
  {C G : RawCircuit} {z y f : Cfg 1 (machine A).toTM.Q}

theorem unmask (e : EndAt A x H R f C) (clock : H<2^(packet A x).w) (l : t<H)
    (p : (machine A).toTM.reachesIn (t+1) (packet A x).cfg y)
    (live : y.state≠(machine A).toTM.qhalt)
    (read : Reads (packet A x) C G (t+1)) :
    ∃ D, EndAt A x (t+1) R y D ∧ Narrow.Mask (packet A x) D G t := by
  let P := packet A x
  obtain ⟨U,ok,_,hits⟩ := cutoff P.D P.w (t+1) (lt_of_le_of_lt l clock)
  obtain ⟨D,h,_,same⟩ := merge (P:=P) e.wf ok
  have split (i m a v) (fit : NativeFits P.w i m a) :
      inv P D i m a v=true ↔ inv P C i m a v=true ∧ i≤t+1 := by
    rw [same,NativeJoin.meet,Bool.and_eq_true]
    exact and_congr_right fun _ => hits i m a v fit.1
  refine ⟨D,⟨p,live,fun i s => e.small _ (s.trans l),h,?_⟩,?_⟩
  · intro i m a v fit
    rw [split i m a v fit,e.exactRead _ _ _ _ fit]
    simp only [Coast.Native.Frame.rel,Motion.test]
    exact ⟨fun u => ⟨⟨u.2,u.1.1.2⟩,u.1.2⟩,fun u => ⟨⟨⟨u.1.1.trans l,u.1.2⟩,u.2⟩,u.1.1⟩⟩
  intro i m a v fit
  rw [read i m a v fit,split i m a v fit,and_assoc]

theorem target (e : EndAt A x H R f C) (clock : H<2^(packet A x).w) (l : t<H)
    (pre : (machine A).toTM.reachesIn t (packet A x).cfg z)
    (det : ∀ m, Motion.same (Physical.model A) m (viewMeta z) → m=viewMeta z)
    (read : Reads (packet A x) C G (t+1)) (low : original A x G) :
    ∃ r, Only A x r G ∧ Critical A x t r := by
  obtain ⟨v,p,endRun⟩ := TM.reachesIn_prefix_internal e.path (show t+1≤H from l)
  have live : v.state≠(machine A).toTM.qhalt := by
    intro h
    have u := (machine A).toTM.reachesIn_le_halt endRun .zero h
    rw [Nat.eq_zero_of_le_zero u] at endRun
    exact e.live (TM.reachesIn_zero_iff.mp endRun ▸ h)
  obtain ⟨D,ready,mask⟩ := unmask e clock l p live read
  have narrow (s : Bits) (bad : Shore.rawTest ((family A).packet x) G.encode s≠[true]) :
      At (packet A x) t z v s := by
    obtain ⟨m,w,dec,_,color,u,o,old⟩ := narrowAt ready mask pre s (mt (worker A x G s).mpr bad)
    have eq : w=Slice.fields z v := by
      funext i
      cases i with
      | inl i => exact old i
      | inr i => cases i;exact u;exact o
    rw [det _ color,eq] at dec
    exact dec
  obtain ⟨r,size,bad⟩ := failure A x G low
  have dec := narrow r bad
  have singleton : Only A x r G := by
    refine ⟨low,size,fun s => ⟨fun h => same_row A x (narrow s h) dec,?_⟩⟩
    rintro rfl
    exact bad
  obtain ⟨a,path,tail⟩ := TM.reachesIn_split_internal (a:=t) (b:=1) p
  have eq := TM.reachesIn_right_unique pre path
  subst a
  obtain ⟨b,m,last⟩ := TM.reachesIn_succ_iff.mp tail
  have step : (machine A).toTM.step z=some v := by rwa [←TM.reachesIn_zero_iff.mp last]
  exact ⟨r,singleton,z,v,G,pre,step,dec,singleton⟩

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.unmask
#print axioms CoastlineQ.Own.Needle.target
