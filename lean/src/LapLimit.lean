import LapProbe

/-! An unconditional obstruction to finite observation. Even a finite
batch chosen adaptively from answers can be passed, provided the choice
settles after finitely many answers on the ideal solver. The separate
program can access the full input, and works on every maximal address. -/
namespace BarrierRoundTrip.Positive.Lap
open Complexity
open Stars (W)
open Thread (best)
open Together (Interval)
open scoped Classical
noncomputable section

def highest (x : W) : W := (Thread.max_unique x).exists.choose
theorem maximum (x : W) : best x (highest x) := (Thread.max_unique x).exists.choose_spec

/-- If the table fails, use a valid diagonal packet when possible.
This guarantees sound positive outputs globally, including outside S. -/
def answerWith (H : W → W) (z : W) : W :=
  let x := pairFst z
  let a := pairSnd z
  if validPacket x a (pack a (H x)) then pack a (H x)
  else if Thread.candidate x a then self z else []

def ideal : W → W := answerWith highest

theorem answer_fp {H : W → W} (fp : H ∈ FP) : answerWith H ∈ FP := by
  have code := pack_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP fp)
  exact (valid_fp pairFst_mem_FP pairSnd_mem_FP code).ite_mem_FP code
    ((Thread.candidate_fp pairFst_mem_FP pairSnd_mem_FP).ite_mem_FP self_fp (constFn_mem_FP []))

theorem at_top (H : W → W) {x h : W} (top : best x h) :
    exhaustive x h (answerWith H (pair x h)) := by
  simp only [answerWith,pairFst_pair,pairSnd_pair,ite_eq_left top.1]
  split
  · next p => exact (characterized p).mpr (Or.inr top)
  · exact (full_self _ _).mpr top

theorem on_set {D : W → Prop} {H : W → W} (ok : ∀ x, D x → best x (H x)) :
    Correct D (answerWith H) := by
  constructor
  · intro x a
    simp only [answerWith,pairFst_pair,pairSnd_pair]
    split
    · exact fun _ => by assumption
    · split
      · exact fun _ => (self_test _ _).mpr (by assumption)
      · exact fun ne => (ne rfl).elim
  · intro x dx a y
    have e := all_by_max (ok x dx) y
    simp only [answerWith,pairFst_pair,pairSnd_pair,ite_eq_left e.1]
    exact e

theorem correct_ideal : Correct (fun _ => True) ideal := on_set fun x _ => maximum x

def fixedAtTop (f : W → W) : Prop :=
  ∀ x h, best x h → exhaustive x h (f (pair x h))

theorem simulate (S : Finset W) :
    ∃ f, RunsOn (fun x => x ∈ S) f ∧ fixedAtTop f ∧
      ∀ z, pairFst z ∈ S → f z = ideal z := by
  let H := fun x => if x ∈ S then highest x else []
  have fp : H ∈ FP := ite_mem_finset_mem_FP highest S
  have ok (x : W) (hx : x ∈ S) : best x (H x) := by
    rw [show H x = highest x by simp [H,hx]]
    exact maximum x
  refine ⟨answerWith H,timed (answer_fp fp) (on_set ok),
    fun _ _ top => at_top H top,fun z sub => ?_⟩
  simp only [ideal,answerWith,H,ite_eq_left sub]

/-- Only local finite dependence at ONE oracle is used. Agreement on
the queried words fixes the returned batch, not necessarily the runtime. -/
def stableAtIdeal (select : (W → W) → Finset W) : Prop :=
  ∃ T : Finset W, ∀ g : W → W, (∀ z ∈ T, g z = ideal z) → select g = select ideal

/-- No uniform upper bound on the number of queries is needed.
The finite set T may depend on the entire run against ideal. -/
theorem evade (select : (W → W) → Finset W) (fin : stableAtIdeal select) :
    ∃ f, RunsOn (fun x => x ∈ select f) f ∧ fixedAtTop f ∧
      (∀ x ∈ select f, x ∉ missed f) ∧
      ∀ x h, best x h → ∀ n (I : Interval),
        ¬markedLaw (sent h (f (pair x h))) n I.alarm I.stopwatch := by
  obtain ⟨T,lock⟩ := fin
  let S := T.image pairFst ∪ select ideal
  obtain ⟨f,run,top,eq⟩ := simulate S
  have same := lock f fun z hz => eq z (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
  have sub : select f ⊆ S := by
    rw [same]
    exact Finset.subset_union_right
  have ok : Correct (fun x => x ∈ select f) f :=
    ⟨run.2.1.1,fun x hx => run.2.1.2 x (sub hx)⟩
  refine ⟨f,timed run.1 ok,top,fun x hx bad => ?_,
    fun x h m n I => sent_law m (top x h m).1 n I⟩
  obtain ⟨yesAt,no⟩ := (missed_iff f x).mp bad
  exact no (ok.2 x hx _ ((probe_yes _).mpr yesAt)).1

/-- A selector valid only on polynomial solvers need not settle at
ideal. That qualification is necessary for the preceding theorem. -/
theorem unrestricted :
    (∃ select : (W → W) → Finset W, ∀ f ∈ FP, ∃ x ∈ select f, x ∈ missed f) ↔ P≠NP := by
  rw [← separates]
  constructor
  · rintro ⟨sel,cert⟩ f fp
    obtain ⟨x,_,m⟩ := cert f fp
    exact ⟨x,m⟩
  · intro sep
    let pick := fun f : W → W => if fp : f ∈ FP then {(sep f fp).choose} else (∅ : Finset W)
    refine ⟨pick,fun f fp => ⟨(sep f fp).choose,?_,(sep f fp).choose_spec⟩⟩
    simp [pick,fp]

end
end BarrierRoundTrip.Positive.Lap
#print axioms BarrierRoundTrip.Positive.Lap.correct_ideal
#print axioms BarrierRoundTrip.Positive.Lap.simulate
#print axioms BarrierRoundTrip.Positive.Lap.evade
#print axioms BarrierRoundTrip.Positive.Lap.unrestricted
