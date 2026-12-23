import OwnSlicePrefix
import OwnSweepRealBack
import Mathlib.Algebra.BigOperators.Intervals

/-! On each source step before the endpoint, every head position of
the physical rewind has its own clock. Projected control equality is
literal equality on those frames, even for a competing state outside
the replay component. -/
namespace CoastlineQ.Own.Slice
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast.Native (Meta viewMeta)
open scoped Classical
noncomputable section

private theorem color_rewind {k : ℕ} {Q : Type} {s : SimQ k Q} {d : RewindData k Q}
    (same : Predict.color s=Predict.color (SimQ.rewind d)) : s=SimQ.rewind d := by
  rcases s with _|⟨q,u,a,b,p,r,z⟩|_|_|_|_|⟨⟩ <;> first | exact same | skip
  exact (Sum.inl_ne_inr (Sum.inr.inj same)).elim

variable {j : ℕ} (A : TM j) (x : Qualified A)

theorem rewind_state {q : (machine A).toTM.Q} {d : RewindData (j+1) A.Q}
    (same : (Physical.model A).color q =
      (Physical.model A).color ((MotionLift.replay A).f (SimQ.rewind d))) :
    q=(MotionLift.replay A).f (SimQ.rewind d) := by
  let N := (packetReplayTM A).toNTM
  let L := MotionLift.replay A
  rcases L.collision (Predict.correct N) same with done|⟨u,v,old,hit,eq,_,_⟩
  · exact done
  have e : v=SimQ.rewind d := L.inj hit
  subst v
  have origin : u=SimQ.rewind d := color_rewind eq
  exact old.symm.trans (congrArg L.f origin)

theorem rewind_meta {z : Cfg 1 (machine A).toTM.Q} {d : RewindData (j+1) A.Q}
    (state : z.state=(MotionLift.replay A).f (SimQ.rewind d))
    (m : Meta (machine A).toTM.Q) (same : Motion.same (Physical.model A) m (viewMeta z)) :
    m=viewMeta z := by
  obtain ⟨color,inp,work,out⟩ := same
  have actual : (viewMeta z).state=(MotionLift.replay A).f (SimQ.rewind d) := state
  rw [actual] at color
  have ctrl : m.state=(viewMeta z).state := (rewind_state A color).trans actual.symm
  cases m
  simp only [viewMeta] at ctrl inp work out ⊢
  congr

def atTime (k h : ℕ) := stopAt A x k + SweepReal.offset (j+1) k h

theorem bounds (k h : ℕ) :
    stopAt A x k ≤ atTime A x k h ∧ atTime A x k h < stopAt A x (k+1) := by
  refine ⟨Nat.le_add_right _ _,?_⟩
  rw [atTime,stopAt,stopAt,macroPos,macroLen,Gather.end_cell,SweepReal.offset,
    Nat.mul_succ (3*(j+1)) k]
  omega

theorem increasing : StrictMono (stopAt A x) :=
  strictMono_nat_of_lt_succ fun k => (bounds A x k 0).1.trans_lt (bounds A x k 0).2

theorem injective (k : ℕ) :
    Set.InjOn (atTime A x k) {h | h≤3*(j+1)*k} := by
  intro h a l b e
  change h≤3*(j+1)*k at a
  change l≤3*(j+1)*k at b
  unfold atTime SweepReal.offset at e
  omega

theorem distinct {k l h g : ℕ} (hk : h≤3*(j+1)*k) (gl : g≤3*(j+1)*l)
    (same : atTime A x k h = atTime A x l g) : k=l ∧ h=g := by
  rcases lt_trichotomy k l with lt|eq|gt
  · have after := (increasing A x).monotone (show k+1≤l from lt)
    exact (ne_of_lt ((bounds A x k h).2.trans_le (after.trans (bounds A x l g).1)) same).elim
  · subst l
    exact ⟨rfl,injective A x k hk gl same⟩
  · have after := (increasing A x).monotone (show l+1≤k from gt)
    exact (ne_of_lt ((bounds A x l g).2.trans_le (after.trans (bounds A x k h).1)) same.symm).elim

variable {t k : ℕ} {cf : Cfg j A.Q}

theorem return_frame (p : A.reachesIn t (A.initCfg ((family A).packet x)) cf)
    (pos : 0<k) (early : k<t) (h : ℕ) (bound : h≤3*(j+1)*k) :
    ∃ z, (machine A).toTM.reachesIn (atTime A x k h) (packet A x).cfg z ∧
      (∃ d : RewindData (j+1) A.Q, z.state=(MotionLift.replay A).f (SimQ.rewind d)) ∧
      (∀ m, Motion.same (Physical.model A) m (viewMeta z) → m=viewMeta z) ∧
      (z.work 0).head=h ∧ z.state≠(machine A).toTM.qhalt := by
  obtain ⟨u,pre,rest⟩ := TM.reachesIn_prefix_internal p early.le
  have go : u.state≠A.qhalt := by
    intro stop
    have bad : t-k≤0 := A.reachesIn_le_halt rest .zero stop
    omega
  let i := (packet A x).cfg.input
  let N := (packetReplayTM A).toNTM
  let L := MotionLift.replay A
  obtain ⟨v,first,corr⟩ := RealAuthor.boundary A i _ (Enter.input A x) (Enter.read A x) pre
  obtain ⟨y,back,st,_,_,head,_⟩ := SweepReal.rewind N corr go h bound
  have full := (packedPacketReplayTM A).reachesIn_trans first back
  have time : 0<macroPos (j+1) k := by rw [Finish.macro_formula];positivity
  let s := macroPos (j+1) k-1+SweepReal.offset (j+1) k h
  rw [show macroPos (j+1) k+SweepReal.offset (j+1) k h=s+1 by unfold s;omega] at full
  have path : (machine A).toTM.reachesIn (atTime A x k h) (packet A x).cfg (L.embed y) := by
    rw [atTime,stopAt,Nat.add_assoc]
    exact Enter.path A x (t:=s) full
  have rewind : ∃ d : RewindData (j+1) A.Q, (L.embed y).state=L.f (SimQ.rewind d) := by
    unfold SweepReal.stored at st
    exact ⟨_,congrArg L.f st⟩
  obtain ⟨d,eq⟩ := rewind
  exact ⟨_,path,⟨d,eq⟩,rewind_meta A eq,head,MotionLift.replay_live A _⟩

/-- Keep the strict interior h<3*(j+1)*k. This omits the exposed
sentinel boundary and makes the k=0 contribution empty. -/
def returnBand (k : ℕ) :=
  (Finset.range (3*(j+1)*k)).image (atTime A x k)
def returnTimes (t : ℕ) := (Finset.range t).biUnion (returnBand A x)

theorem band_count (k : ℕ) : (returnBand A x k).card=3*(j+1)*k := by
  have inj : Set.InjOn (atTime A x k) ↑(Finset.range (3*(j+1)*k)) := by
    intro h b g d e
    exact injective A x k (Finset.mem_range.mp b).le (Finset.mem_range.mp d).le e
  rw [returnBand,Finset.card_image_of_injOn inj,Finset.card_range]

theorem return_count (t : ℕ) : (returnTimes A x t).card * 2 = 3*(j+1)*t*(t-1) := by
  have disjoint : (↑(Finset.range t) : Set ℕ).PairwiseDisjoint (returnBand A x) := by
    intro u _ v _ diff
    apply Finset.disjoint_left.mpr
    intro i first second
    obtain ⟨h,hb,eq⟩ := Finset.mem_image.mp first
    obtain ⟨g,gb,eq'⟩ := Finset.mem_image.mp second
    exact diff (distinct A x (Finset.mem_range.mp hb).le (Finset.mem_range.mp gb).le
      (eq.trans eq'.symm)).1
  rw [returnTimes,Finset.card_biUnion disjoint]
  simp only [band_count]
  have sum : (∑ k ∈ Finset.range t, 3*(j+1)*k) =
      3*(j+1)*(∑ k ∈ Finset.range t, k) := by rw [Finset.mul_sum]
  rw [sum,Nat.mul_assoc (3*(j+1)) _ 2,Finset.sum_range_id_mul_two,
    ←Nat.mul_assoc (3*(j+1)) t (t-1)]

theorem return_mem (p : A.reachesIn t (A.initCfg ((family A).packet x)) cf)
    {r : ℕ} (mem : r∈returnTimes A x t) :
    r<stopAt A x t ∧ ∃ z, (machine A).toTM.reachesIn r (packet A x).cfg z ∧
      (∀ m, Motion.same (Physical.model A) m (viewMeta z) → m=viewMeta z) ∧
      z.state≠(machine A).toTM.qhalt := by
  obtain ⟨u,lt,h⟩ := Finset.mem_biUnion.mp mem
  obtain ⟨v,early,rfl⟩ := Finset.mem_image.mp h
  have edge : v<3*(j+1)*u := Finset.mem_range.mp early
  have pos : 0<u := Nat.pos_of_ne_zero (by intro e;rw [e,Nat.mul_zero] at edge;omega)
  have small : u<t := Finset.mem_range.mp lt
  have endAt := (increasing A x).monotone (show u+1≤t from small)
  obtain ⟨z,path,_,same,_,live⟩ := return_frame A x p pos small v edge.le
  exact ⟨(bounds A x u v).2.trans_le endAt,z,path,same,live⟩

end
end CoastlineQ.Own.Slice
#print axioms CoastlineQ.Own.Slice.return_frame
#print axioms CoastlineQ.Own.Slice.distinct
#print axioms CoastlineQ.Own.Slice.return_count
#print axioms CoastlineQ.Own.Slice.return_mem
