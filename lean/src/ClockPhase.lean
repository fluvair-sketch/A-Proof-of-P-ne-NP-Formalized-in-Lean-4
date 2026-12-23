import ClockCode

/-! Exact calibration and a reproducible single-port contradiction.
The sampling times are constants selected BEFORE the formula. The
full word admits a fixed conversion. The single 13b readout in one
direction can no longer do this, even on one board. -/
namespace BarrierRoundTrip.Preset
open Complexity
open Stars (W vertex live)
open Thread (Built Strong ports allowed marked)
open Weave.OddCube (Corner Filling origin)
open Weave.Cauchy (encode half)
open scoped Classical
noncomputable section

def experiment : Window := ⟨0,2,5,by decide,by decide⟩
def next : Window := ⟨0,3,5,by decide,by decide⟩
def even : Window := ⟨0,2,6,by decide,by decide⟩

theorem orig {x y : W} (ok : Built x y) (a : W) (b : Bool) :
    verdict y a b origin = (marked y a && b) := by
  obtain ⟨h,u,_⟩ := Thread.unique ok
  rw [verdict,word_form ok u,marked,Thread.singleton ok u]
  by_cases e : a=h
  · simp only [e,ite_true,decide_true,Bool.true_and]
    cases b <;> decide
  · simp [e]
    decide

theorem phase_law {x y : W} (ok : Built x y) (a : W) (w : Window) (i : Corner) :
    (alarmBit y a w i ^^ elapsedBit y a w i)=(marked y a && w.shift) := by
  obtain ⟨h,u,_⟩ := Thread.unique ok
  apply Bool.eq_iff_iff.mpr
  rw [show ∀ l r : Bool, (l ^^ r)=true ↔ l≠r by decide,exact ok u,
    Bool.and_eq_true,marked,decide_eq_true_iff,Thread.singleton ok u,Window.shift,
    oddBit,decide_eq_true_iff]

theorem two_instants {x y : W} (ok : Built x y) (a : W) :
    alarmBit y a experiment origin = marked y a ∧
    elapsedBit y a experiment origin = false ∧
    alarmBit y a next origin = false ∧ elapsedBit y a next origin = marked y a ∧
    (∀ i, alarmBit y a even i = elapsedBit y a even i) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [alarmBit,orig ok,show oddBit experiment.remaining=true by decide,Bool.and_true]
  · rw [elapsedBit,orig ok,show oddBit experiment.elapsed=false by decide,Bool.and_false]
  · rw [alarmBit,orig ok,show oddBit next.remaining=false by decide,Bool.and_false]
  · rw [elapsedBit,orig ok,show oddBit next.elapsed=true by decide,Bool.and_true]
  · intro i
    rw [alarmBit,elapsedBit,show oddBit even.remaining = oddBit even.elapsed by decide]

theorem assigned {x y h : W} (ok : Built x y) (u : Shores.hole y h) :
    word y h (oddBit experiment.remaining) origin = 0x6ea ∧
    word y h (oddBit experiment.elapsed) origin = 0x6eb ∧
    (∀ i, alarmBit y h experiment i ≠ elapsedBit y h experiment i) ∧
    (∀ a, a ≠ h → ∀ i, alarmBit y a experiment i = elapsedBit y a experiment i) := by
  refine ⟨?_,?_,fun i => (exact ok u _ _ i).mpr ⟨rfl,by decide⟩,
    fun a ne i => Classical.byContradiction fun off => ne ((exact ok u _ _ i).mp off).1⟩
  · rw [word_form ok u,ite_eq_left rfl];decide
  · rw [word_form ok u,ite_eq_left rfl];decide

theorem present_word {x y h : W} (ok : Built x y) (u : Shores.hole y h)
    (a : W) (b : Bool) (i : Corner) : word y a b i ≠ 0 ↔ a=h := by
  rw [word_form ok u]
  by_cases e : a=h
  · rw [ite_eq_left e]
    refine iff_of_true (fun nil => ?_) e
    have zero : half Cut.blank i=0 := (CauchyDrop.zero_iff _).mpr (fun _ => rfl)
    have impossible := (CauchyDrop.at_every_row i).mp (nil.trans zero.symm)
    exact (admissible b).2 ⟨false,fun j => congrFun impossible j⟩
  · simp [e]

def convert (b : Bool) (v : BitVec 12) : BitVec 12 :=
  if v=0 then 0 else v ^^^ (if b then 1 else 0)

/-- One conversion on all actual words, independent of the address,
truth, instance, or corner. Its inverse uses the very same shift. -/
theorem calibrated_word {x y : W} (ok : Built x y) (w : Window) (a : W) (i : Corner) :
    convert w.shift (word y a (oddBit w.elapsed) i) =
      word y a (oddBit w.remaining) i ∧
    convert w.shift (word y a (oddBit w.remaining) i) =
      word y a (oddBit w.elapsed) i := by
  obtain ⟨h,u,_⟩ := Thread.unique ok
  by_cases e : a=h
  · have one := (present_word ok u a (oddBit w.elapsed) i).mpr e
    have two := (present_word ok u a (oddBit w.remaining) i).mpr e
    have diff : (word y a (oddBit w.remaining) i ^^^ word y a (oddBit w.elapsed) i) =
        if w.shift then 1 else 0 := by
      rw [response ok u,w.phase]
      simp [e]
    unfold convert
    rw [ite_eq_right one,ite_eq_right two,← diff]
    generalize word y a (oddBit w.remaining) i = l
    generalize word y a (oddBit w.elapsed) i = r
    constructor
    · rw [BitVec.xor_comm r,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
    · rw [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]
  · simp [word_form ok u,e,convert]

/-- This is a genuine local inconsistency if conversion is required
to use *only the final scalar*. Even free common side data do not help. -/
theorem no_bit_map {x y h : W} (ok : Built x y) (u : Shores.hole y h)
    {U : Type} (common : U) (D : U → Bool → Bool) :
    ∃ a ∈ ports x, D common (elapsedBit y a experiment origin) ≠
      alarmBit y a experiment origin := by
  by_contra! same
  have first := same h (allowed.mpr ((ok.2.1 _).mp u.1))
  have p := Thread.partner ok u
  have second := same (Thread.flip h) (allowed.mpr ((ok.2.1 _).mp p.1))
  rw [(two_instants ok _).1,(two_instants ok _).2.1,marked,decide_eq_true u] at first
  rw [(two_instants ok _).1,(two_instants ok _).2.1,marked,
    decide_eq_false (fun bad => bad.2 p.2)] at second
  exact Bool.false_ne_true (second.symm.trans first)

theorem no_level_two {x y h : W} (ok : Strong x y) (u : Shores.hole y h)
    (D : Thread.Summary → Bool → Bool) :
    ∃ a ∈ ports x, D (Thread.reports 2 y a) (elapsedBit y a experiment origin) ≠
      alarmBit y a experiment origin := by
  by_contra! same
  have ph := allowed.mpr ((ok.1.2.1 _).mp u.1)
  have first := same h ph
  have p := Thread.partner ok.1 u
  have second := same (Thread.flip h) (allowed.mpr ((ok.1.2.1 _).mp p.1))
  have e : Thread.reports 2 y h=Thread.reports 2 y (Thread.flip h) :=
    congrArg Prod.snd (Thread.partners_indistinguishable ok ph)
  rw [(two_instants ok.1 _).1,(two_instants ok.1 _).2.1,marked,decide_eq_true u,e] at first
  rw [(two_instants ok.1 _).1,(two_instants ok.1 _).2.1,marked,
    decide_eq_false (fun bad => bad.2 p.2)] at second
  exact Bool.false_ne_true (second.symm.trans first)

end
end BarrierRoundTrip.Preset
#print axioms BarrierRoundTrip.Preset.phase_law
#print axioms BarrierRoundTrip.Preset.two_instants
#print axioms BarrierRoundTrip.Preset.assigned
#print axioms BarrierRoundTrip.Preset.calibrated_word
#print axioms BarrierRoundTrip.Preset.no_bit_map
#print axioms BarrierRoundTrip.Preset.no_level_two
