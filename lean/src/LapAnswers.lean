import PositiveInvariant

/-! A total answer uses [] for NO and the mandatory encoded packet for YES.
On each finite batch a single polynomial machine works at every address.
Its table can depend on the batch. A single machine for all batches is
equivalent to P = NP. The counting statement needs no time assumption. -/
namespace BarrierRoundTrip.Positive.Lap
open Complexity
open Stars (W)
open Thread (best)
open Together (Interval)
open scoped Classical
noncomputable section

/-- At a strict improvement all four printed labels are present.
At the maximum the packet is forced and the two counts are 2 and 1. -/
theorem failure_iff_best {x a w : W} (e : exhaustive x a w) (n : ℕ) (I : Interval) :
    ¬markedLaw (sent a w) n I.alarm I.stopwatch ↔ best x a := by
  refine ⟨fun bad => ?_,fun top => sent_law top e.1 n I⟩
  rcases (characterized e.1).mp e with ne|top
  · have lt := lt_of_le_of_ne e.1.1.2.2 (Ne.symm ne)
    obtain ⟨p,q,r,u⟩ := mandatory e.1
    have all (s t : Bool) : listed a w s t := by
      cases s <;> cases t
      · exact p
      · exact q
      · exact r
      · exact u.mpr lt
    have full (s : Bool) :
        (Finset.univ.filter fun t => listed a w s t) = (Finset.univ : Finset Bool) := by
      ext t; simp [all s t]
    exact (bad (common _ (by simp only [sent,full]) n I)).elim
  · exact top

/-- K15 is evaluated on the original compiled formula. -/
theorem failure_iff_k15 {x y a w : W} (b : compiled x y) (e : exhaustive x a w)
    (n : ℕ) (I : Interval) :
    ¬markedLaw (sent a w) n I.alarm I.stopwatch ↔ parity y a true=true := by
  rw [failure_iff_best e, (boundary b (Thread.allowed.mpr e.1.1.1)).1]
  exact (Boundary.interchanges x a).2.1.symm

theorem nonempty {x a w : W} (p : validPacket x a w) : w ≠ [] := by
  have h := congrArg List.length p.2
  rw [pack,pair_length] at h
  intro empty
  rw [empty,List.length_nil] at h
  omega

/-- The same function supplies sound packets even outside D. On D it also
finds an exhaustive packet whenever the threshold has a solution. -/
def Correct (D : W → Prop) (f : W → W) :=
  (∀ x a, f (pair x a) ≠ [] → validPacket x a (f (pair x a))) ∧
  ∀ x, D x → ∀ a, yes x a → exhaustive x a (f (pair x a))

theorem reject_iff {D : W → Prop} {f : W → W} (ok : Correct D f)
    {x : W} (dx : D x) (a : W) :
    f (pair x a) = [] ↔ ¬yes x a := by
  refine ⟨fun empty hit => nonempty (ok.2 x dx a hit).1 empty,fun no => ?_⟩
  by_contra packet
  exact no ((projection x a).mp ⟨_,ok.1 x a packet⟩)

/-- Even an unrestricted correct function has exactly one positive
address where the printed counts violate the shared-rung equations. -/
theorem unique_failure {D : W → Prop} {f : W → W} (ok : Correct D f)
    {x : W} (dx : D x) (n : ℕ) (I : Interval) :
    ∃! a, yes x a ∧ ¬markedLaw (sent a (f (pair x a))) n I.alarm I.stopwatch := by
  obtain ⟨h,m,uniq⟩ := Thread.max_unique x
  have y := (terminal m).1
  refine ⟨h,⟨y,sent_law m (ok.2 _ dx _ y).1 n I⟩,fun a p => ?_⟩
  exact uniq a ((failure_iff_best (ok.2 _ dx _ p.1) n I).mp p.2)

/-- A single TM and a single polynomial bound on all strings. Its
prescribed stop depends only on the source length and the common start,
and applies to both YES and NO at every legal address. -/
def RunsOn (D : W → Prop) (f : W → W) :=
  f ∈ FP ∧ Correct D f ∧
  ∃ (k d : ℕ) (M : TM k),
    (∀ z : W, M.ProducesInTime z (f z) ((z.length+2)^d)) ∧
    ∀ x a, a.length=Shores.span x → ∀ s : ℕ,
      let I := commonStop s d x
      let z := pair x a
      Preset.Machine.atBell M z (f z) I.alarm=true ∧
      Preset.Machine.atBell M z (f z) I.stopwatch=true

theorem timed {D : W → Prop} {f : W → W} (ff : f ∈ FP) (ok : Correct D f) :
    RunsOn D f := by
  refine ⟨ff,ok,?_⟩
  obtain ⟨e,k,M,T,time,growth⟩ := ff
  obtain ⟨d,_,cap⟩ := PNP.ClockBridge.shifted_clock growth
  refine ⟨k,d,M,fun z => TM.ProducesInTime.mono (cap _) (time.producesInTime z),
    fun x a len s => ?_⟩
  let I := commonStop s d x
  have lim : T (pair x a).length ≤ I.alarm := by
    apply (cap _).trans
    change _ ≤ s+limit d x-s
    rw [Nat.add_sub_cancel_left,pair_length,len];exact le_rfl
  have on := (Preset.Machine.guaranteed M time _ lim).1
  exact ⟨on,I.totals ▸ on⟩

private def proposed (H : W → W) (z : W) := pack (pairSnd z) (H (pairFst z))
private def reply (H : W → W) (z : W) :=
  if validPacket (pairFst z) (pairSnd z) (proposed H z) then proposed H z else []

theorem from_maxima {D : W → Prop} {H : W → W}
    (fh : H ∈ FP) (hi : ∀ x, D x → best x (H x)) : ∃ f, RunsOn D f := by
  have fp : proposed H ∈ FP := pack_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP fh)
  have fr : reply H ∈ FP := (valid_fp pairFst_mem_FP pairSnd_mem_FP fp).ite_mem_FP
    fp (constFn_mem_FP [])
  refine ⟨reply H,timed fr ⟨?_,?_⟩⟩
  · intro x a
    simp only [reply,pairFst_pair,pairSnd_pair]
    split
    · intro _; assumption
    · exact fun ne => (ne rfl).elim
  · intro x dx a y
    have p := all_by_max (hi x dx) y
    simp only [reply,proposed,pairFst_pair,pairSnd_pair,ite_eq_left p.1]
    exact p

/-- Hard-code the maxima only for the finite set S. No effective
polynomial bound for constructing these machines from S is asserted. -/
theorem finite_batch (S : Finset W) : ∃ f, RunsOn (fun x => x ∈ S) f := by
  let H := fun x => (Thread.max_unique x).exists.choose
  apply from_maxima (ite_mem_finset_mem_FP H S)
  intro x mem
  rw [ite_eq_left mem]
  exact (Thread.max_unique x).exists.choose_spec

theorem bounded_batch (N : ℕ) : ∃ f, RunsOn (fun x => x.length ≤ N) f := by
  have h := finite_batch (keySet N (fun _ => True))
  simpa only [mem_keySet,and_true] using h

theorem uniform : (∃ f, RunsOn (fun _ => True) f) ↔ P=NP := by
  constructor
  · rintro ⟨f,ff,ok,_⟩
    exact search.2.mp ⟨f,ff,fun x => ok.2 x trivial⟩
  · intro eq
    obtain ⟨H,fh,all⟩ := Boundary.selector_iff.mpr eq
    exact from_maxima fh fun x _ => (Boundary.one_word x _).mp (all x)

/-- Requiring even one terminal with a conserving trace from a
globally correct polynomial machine would already imply separation.
The reverse implication is vacuous when no such machine exists. -/
theorem force_iff :
    (∀ f, RunsOn (fun _ => True) f →
      ∃ (x h : W) (n : ℕ) (I : Interval), best x h ∧
        markedLaw (sent h (f (pair x h))) n I.alarm I.stopwatch) ↔ P≠NP := by
  constructor
  · intro force eq
    obtain ⟨f,run⟩ := uniform.mpr eq
    obtain ⟨x,h,n,I,top,law⟩ := force f run
    exact sent_law top (run.2.1.2 _ trivial _ (terminal top).1).1 n I law
  · exact fun sep f run => (sep (uniform.mp ⟨f,run⟩)).elim
end
end BarrierRoundTrip.Positive.Lap
#print axioms BarrierRoundTrip.Positive.Lap.failure_iff_best
#print axioms BarrierRoundTrip.Positive.Lap.failure_iff_k15
#print axioms BarrierRoundTrip.Positive.Lap.reject_iff
#print axioms BarrierRoundTrip.Positive.Lap.unique_failure
#print axioms BarrierRoundTrip.Positive.Lap.timed
#print axioms BarrierRoundTrip.Positive.Lap.finite_batch
#print axioms BarrierRoundTrip.Positive.Lap.bounded_batch
#print axioms BarrierRoundTrip.Positive.Lap.uniform
#print axioms BarrierRoundTrip.Positive.Lap.force_iff
