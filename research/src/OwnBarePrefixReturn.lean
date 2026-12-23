import OwnBarePrefix
import OwnSliceReturn

/-! Count actual internal rewind frames before a positive source prefix
    ends. The count and the replay paths use no assumption on padding. -/
namespace CoastlineQ.Own.Bare
open Complexity Complexity.TM Complexity.NTM.SingleTape
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (viewMeta)
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) (pad : ℕ)

def atTime (k h : ℕ) := stopAt A pad k + SweepReal.offset (j+1) k h

theorem bounds (k h : ℕ) :
    stopAt A pad k ≤ atTime A pad k h ∧ atTime A pad k h < stopAt A pad (k+1) := by
  refine ⟨Nat.le_add_right _ _,?_⟩
  rw [atTime,stopAt,stopAt,macroPos,macroLen,Gather.end_cell,SweepReal.offset,
    Nat.mul_succ (3*(j+1)) k]
  omega

theorem increasing : StrictMono (stopAt A pad) :=
  strictMono_nat_of_lt_succ fun k => (bounds A pad k 0).1.trans_lt (bounds A pad k 0).2

theorem injective (k : ℕ) :
    Set.InjOn (atTime A pad k) {h | h≤3*(j+1)*k} := by
  intro h a l b e
  change h≤3*(j+1)*k at a
  change l≤3*(j+1)*k at b
  unfold atTime SweepReal.offset at e
  omega

theorem distinct {k l h g : ℕ} (hk : h≤3*(j+1)*k) (gl : g≤3*(j+1)*l)
    (same : atTime A pad k h = atTime A pad l g) : k=l ∧ h=g := by
  rcases lt_trichotomy k l with lt|eq|gt
  · have after := (increasing A pad).monotone (show k+1≤l from lt)
    exact (ne_of_lt ((bounds A pad k h).2.trans_le (after.trans (bounds A pad l g).1)) same).elim
  · subst l
    exact ⟨rfl,injective A pad k hk gl same⟩
  · have after := (increasing A pad).monotone (show l+1≤k from gt)
    exact (ne_of_lt ((bounds A pad l g).2.trans_le (after.trans (bounds A pad k h).1)) same.symm).elim

variable {t k : ℕ} {cf : Cfg j A.Q}

theorem return_frame (p : A.reachesIn t (A.initCfg (Shore.page A pad)) cf)
    (pos : 0<k) (early : k<t) (h : ℕ) (bound : h≤3*(j+1)*k) :
    ∃ z, (machine A).toTM.reachesIn (atTime A pad k h) (Select.packet A pad).cfg z ∧
      (∃ d : RewindData (j+1) A.Q, z.state=(MotionLift.replay A).f (SimQ.rewind d)) ∧
      (∀ m, Motion.same (Physical.model A) m (viewMeta z) → m=viewMeta z) ∧
      (z.work 0).head=h ∧ z.state≠(machine A).toTM.qhalt := by
  obtain ⟨u,pre,rest⟩ := TM.reachesIn_prefix_internal p early.le
  have go : u.state≠A.qhalt := by
    intro stop
    have bad : t-k≤0 := A.reachesIn_le_halt rest .zero stop
    omega
  let i := (Select.packet A pad).cfg.input
  let N := (packetReplayTM A).toNTM
  let L := MotionLift.replay A
  obtain ⟨v,first,corr⟩ := RealAuthor.boundary A i (Shore.page A pad)
    (marked A pad).1 (away A pad) pre
  obtain ⟨y,back,st,_,_,head,_⟩ := SweepReal.rewind N corr go h bound
  have full := (packedPacketReplayTM A).reachesIn_trans first back
  have time : 0<macroPos (j+1) k := by rw [Finish.macro_formula];positivity
  let s := macroPos (j+1) k-1+SweepReal.offset (j+1) k h
  rw [show macroPos (j+1) k+SweepReal.offset (j+1) k h=s+1 by unfold s;omega] at full
  have path : (machine A).toTM.reachesIn (atTime A pad k h) (Select.packet A pad).cfg (L.embed y) := by
    rw [atTime,stopAt,Nat.add_assoc]
    exact Bare.path A pad (t:=s) full
  have rewind : ∃ d : RewindData (j+1) A.Q, (L.embed y).state=L.f (SimQ.rewind d) := by
    unfold SweepReal.stored at st
    exact ⟨_,congrArg L.f st⟩
  obtain ⟨d,eq⟩ := rewind
  exact ⟨_,path,⟨d,eq⟩,Slice.rewind_meta A eq,head,MotionLift.replay_live A _⟩

/-- Keep the strict interior h<3*(j+1)*k. This omits the exposed
sentinel boundary and makes the k=0 contribution empty. -/
def returnBand (k : ℕ) :=
  (Finset.range (3*(j+1)*k)).image (atTime A pad k)
def returnTimes (t : ℕ) := (Finset.range t).biUnion (returnBand A pad)

theorem band_count (k : ℕ) : (returnBand A pad k).card=3*(j+1)*k := by
  have inj : Set.InjOn (atTime A pad k) ↑(Finset.range (3*(j+1)*k)) := by
    intro h b g d e
    exact injective A pad k (Finset.mem_range.mp b).le (Finset.mem_range.mp d).le e
  rw [returnBand,Finset.card_image_of_injOn inj,Finset.card_range]

theorem return_count (t : ℕ) : (returnTimes A pad t).card * 2 = 3*(j+1)*t*(t-1) := by
  have disjoint : (↑(Finset.range t) : Set ℕ).PairwiseDisjoint (returnBand A pad) := by
    intro u _ v _ diff
    apply Finset.disjoint_left.mpr
    intro i first second
    obtain ⟨h,hb,eq⟩ := Finset.mem_image.mp first
    obtain ⟨g,gb,eq'⟩ := Finset.mem_image.mp second
    exact diff (distinct A pad (Finset.mem_range.mp hb).le (Finset.mem_range.mp gb).le
      (eq.trans eq'.symm)).1
  rw [returnTimes,Finset.card_biUnion disjoint]
  simp only [band_count]
  have sum : (∑ k ∈ Finset.range t, 3*(j+1)*k) =
      3*(j+1)*(∑ k ∈ Finset.range t, k) := by rw [Finset.mul_sum]
  rw [sum,Nat.mul_assoc (3*(j+1)) _ 2,Finset.sum_range_id_mul_two,
    ←Nat.mul_assoc (3*(j+1)) t (t-1)]

theorem return_mem (p : A.reachesIn t (A.initCfg (Shore.page A pad)) cf)
    {r : ℕ} (mem : r∈returnTimes A pad t) :
    r<stopAt A pad t ∧ ∃ z, (machine A).toTM.reachesIn r (Select.packet A pad).cfg z ∧
      (∀ m, Motion.same (Physical.model A) m (viewMeta z) → m=viewMeta z) ∧
      z.state≠(machine A).toTM.qhalt := by
  obtain ⟨u,lt,h⟩ := Finset.mem_biUnion.mp mem
  obtain ⟨v,early,rfl⟩ := Finset.mem_image.mp h
  have edge : v<3*(j+1)*u := Finset.mem_range.mp early
  have pos : 0<u := Nat.pos_of_ne_zero (by intro e;rw [e,Nat.mul_zero] at edge;omega)
  have small : u<t := Finset.mem_range.mp lt
  have endAt := (increasing A pad).monotone (show u+1≤t from small)
  obtain ⟨z,path,_,same,_,live⟩ := return_frame A pad p pos small v edge.le
  exact ⟨(bounds A pad u v).2.trans_le endAt,z,path,same,live⟩

end
end CoastlineQ.Own.Bare
#print axioms CoastlineQ.Own.Bare.return_count
#print axioms CoastlineQ.Own.Bare.return_mem
