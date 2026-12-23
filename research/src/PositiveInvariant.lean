import PositiveConclusion

/-! Stronger comparison: keep the WHOLE public packet, including its
required list, fixed in both presentations. The extra label in the
alternate implementation is a hidden proof path only. It is not an
extra printed ticket. Do not interchange the two counting conventions. -/
namespace BarrierRoundTrip.Positive
open Complexity
open Stars (W)
open Thread (best ports)
open Together (Interval)
open scoped Classical
noncomputable section

def internal (d : Bool) (x a w : W) (s t : Bool) :=
  validPacket x a w ∧ admits d x a s t (pairFst w)
def publicIO (d : Bool) (x a w : W) := ∀ s, ∃ t, internal d x a w s t

theorem fixed_side (d : Bool) (x a w : W) (s : Bool) :
    (∃ t, internal d x a w s t) ↔ validPacket x a w := by
  constructor
  · rintro ⟨t,q,_⟩;exact q
  · intro q;exact ⟨false,q,(base_witness _ _ _ _ _).mpr q.1⟩

theorem fixed_IO (d : Bool) : publicIO d=validPacket := by
  funext x a w
  exact propext ⟨fun h => (fixed_side d x a w false).mp (h false),
    fun o s => (fixed_side d x a w s).mpr o⟩

theorem internal_fp (d s t : Bool) {x a w : W → W}
    (fx : x ∈ FP) (fa : a ∈ FP) (fw : w ∈ FP) :
    FPPred (fun z => internal d (x z) (a z) (w z) s t) :=
  (valid_fp fx fa fw).and (test fx fa (mem_FP_comp fw pairFst_mem_FP)
    (FPPred.const ((d && s && t)=true)))

/-- At every port the existence of a packet along the hidden path is
exactly the raw 3-CNF extension on the compiled board. -/
theorem all_paths {x y a : W} (b : compiled x y) (p : a ∈ ports x) (d s t : Bool) :
    (∃ w, internal d x a w s t) ↔ Stars.live y (port d s t a) := by
  rw [b.2.2 _ (Thread.allowed.mp p)]
  constructor
  · rintro ⟨w,_,ok⟩;exact ⟨_,ok⟩
  · rintro ⟨z,hit⟩
    exact ⟨pack a z,(packed x a z).mpr hit.1,by rw [(code a z).1];exact hit⟩

theorem actual_output {x h : W} (m : best x h) :
    let w := self (pair x h)
    (∀ d, publicIO d x h w) ∧
    (∀ s t, internal true x h w s t ↔ listed h w s t) ∧
    (∀ s t, internal false x h w s t) ∧
    ¬listed h w true true := by
  have p := (self_test _ _).mpr m.1
  have a := ((terminal m).2.1 _).mp p.1
  refine ⟨fun d => ?_,fun s t => ?_,fun s t => ?_,?_⟩
  · rw [fixed_IO];exact p
  · exact (and_iff_right p).trans (complete_list p s t).symm
  · exact ⟨p,p.1,by simp⟩
  · intro hit
    have bad := (mandatory p).2.2.2.mp hit
    rw [a] at bad;exact lt_irrefl _ bad

/-- No test depending only on the externally valid input/output
relation can characterize lossless transport of all internal paths.
It can, of course, inspect the hidden geometry if that is also given. -/
theorem no_extensional_rule {x y : W} (b : compiled x y) (n : ℕ) (I : Interval) :
    ¬ ∃ R : (W → W → W → Prop) → Prop, ∀ d,
      R (publicIO d) ↔ markedLaw (allCounts x y d) n I.alarm I.stopwatch := by
  rintro ⟨R,all⟩
  have h := same_stop b n I
  have first := (all false).mpr h.2.2.1
  rw [fixed_IO false,← fixed_IO true] at first
  exact h.2.1 ((all true).mp first)

/-- If the stronger rule counts only the labels that were physically
required on the OUTSIDE, the three-label packet cannot be reinterpreted
as a four-label packet. Even the simple direct program violates the
proposed implication from validity to conservation. -/
theorem endpoint :
    NPComplete task ∧ (∀ d, publicIO d=validPacket) ∧
    (∀ n I, ¬∀ x a w, validPacket x a w →
      markedLaw (sent a w) n (Interval.alarm I) (Interval.stopwatch I)) ∧
    ∃ g ∈ FP, (∀ x, compiled x (g x)) ∧
      ∀ x n (I : Interval),
        (∃! h, yes x h ∧ parity (g x) h true=true) ∧
        ¬∃ R : (W → W → W → Prop) → Prop, ∀ d,
          R (publicIO d) ↔ markedLaw (allCounts x (g x) d) n I.alarm I.stopwatch := by
  obtain ⟨g,fp,b⟩ := build
  refine ⟨complete,fixed_IO,refutes_local_rule,g,fp,b,fun x n I => ⟨?_,no_extensional_rule (b x) n I⟩⟩
  obtain ⟨h,m,_⟩ := Thread.max_unique x
  refine ⟨h,⟨(terminal m).1,(unpaired (b x) m).2.1⟩,fun a p => ?_⟩
  have valid := Thread.allowed.mpr ((accepts m a).mp p.1).1
  have on := p.2
  rw [kernel (b x) m valid,Bool.true_and,decide_eq_true_iff] at on
  exact on

end
end BarrierRoundTrip.Positive
#print axioms BarrierRoundTrip.Positive.fixed_IO
#print axioms BarrierRoundTrip.Positive.internal_fp
#print axioms BarrierRoundTrip.Positive.all_paths
#print axioms BarrierRoundTrip.Positive.actual_output
#print axioms BarrierRoundTrip.Positive.no_extensional_rule
#print axioms BarrierRoundTrip.Positive.endpoint
