import RRegistry

/-! Distinguish preserving the last external address from making
every internal second comparison exact. The former has an unconditional
uniform realisation and the latter has the full collapse strength. -/
namespace KnotRoundTrip.Next.Register
open Complexity BarrierRoundTrip
open Edge (W)
open Thread (Public Built ports allowed marked)
open Plain (sound price)
open scoped Classical
noncomputable section

def exactSecond (x y : W) (d : W → Bool) :=
  ∀ a∈ports x, Turn.second y d a=0

theorem characterization (x y : W) (d : W → Bool) :
    exactSecond x y d ↔ Plain.matching x y d := by
  apply forall_congr'
  intro a
  apply forall_congr'
  intro _
  rw [Turn.second,Turn.first]
  cases d a <;> cases marked y a <;> decide

theorem criterion {g : W → W} (fp : g∈FP) (b : ∀ x, Built x (g x)) :
    (∃ d, Public d ∧ ∀ x, exactSecond x (g x) (d x)) ↔ P=NP := by
  rw [← Plain.precise_iff fp b]
  constructor
  · rintro ⟨d,f,h⟩
    refine ⟨d,f,fun x => ?_⟩
    obtain ⟨ok,e⟩ := (Plain.tight (b x) _).mpr ((characterization _ _ _).mp (h x))
    exact ⟨ok,by rw [e];decide⟩
  rintro ⟨d,f,h⟩
  refine ⟨d,f,fun x => (characterization _ _ _).mpr ((Plain.tight (b x) _).mp ?_)⟩
  obtain ⟨ok,t⟩ := h x
  exact ⟨ok,by rw [Plain.amount (b x)] at t ⊢;omega⟩

theorem external {x y : W} (b : Built x y) :
    Plain.back ∈ FP ∧ Plain.down Plain.easy ∈ FP ∧
    (∀ a∈ports x, Plain.back (Plain.down Plain.easy (pair y a))=pair y a) ∧
    sound x y (fun _ => true) ∧ ¬exactSecond x y (fun _ => true) := by
  obtain ⟨q,p⟩ := Top.never_three b
  refine ⟨Plain.back_fp,Plain.down_fp Plain.easy_fp,fun a m =>
    (Plain.bypass b.1 ((b.2.1 a).mpr (allowed.mp m))).2,q,?_⟩
  intro e
  have t := ((Plain.tight b _).mpr ((characterization _ _ _).mp e)).2
  exact (by decide : ¬(5:ℕ)≤1) (p.trans_eq t)

def ideal (x a : W) := decide (Thread.best x a)
theorem exhaustive {x y : W} (b : Built x y) :
    sound x y (ideal x) ∧ price x y (ideal x)=1 ∧ exactSecond x y (ideal x) ∧
    Top.loop x y (ideal x)=0 ∧
    (ports x).card=2^(2*x.length+6) := by
  have eq : Plain.matching x y (ideal x) := by
    intro a _
    simp [ideal,marked,Thread.missing b]
  obtain ⟨s,p⟩ := (Plain.tight b _).mpr eq
  refine ⟨s,p,(characterization _ _ _).mpr eq,?_,Plain.size_of_ports _⟩
  rw [Top.loop,Turn.variation b s,p];decide

theorem test_best (x a : W) : ideal x a=true ↔
    Thread.candidate x a ∧ (∀ w∈ports x, Thread.candidate x w → w≤a) := by
  rw [ideal,decide_eq_true_iff]
  exact ⟨fun m => ⟨m.1,fun w _ => m.2 w⟩,
    fun h => ⟨h.1,fun w c => h.2 w (allowed.mpr c.1) c⟩⟩

end
end KnotRoundTrip.Next.Register
