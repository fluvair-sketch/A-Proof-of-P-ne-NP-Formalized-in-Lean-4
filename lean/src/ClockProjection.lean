import ClockCut

/-! An actual interchange of the existential projection and the
difference of *two prescribed consecutive ticks*. All decisions here
are on ordinary binary words. No first-hit latches, K15 modulation,
clock phases or runtime assumptions enter this result. -/
namespace BarrierRoundTrip.Boundary
open Complexity
open Thread (candidate best Built marked)
open Shores (SAT3 repeated span)
open Stars (W)
open scoped Classical
noncomputable section

abbrev Pool := W → Prop
def all : Pool := fun _ => True
def line (x : W) (R : Pool) (a b : W) (i : Bool) :=
  a.length=span x ∧ candidate x b ∧ R b ∧ tick a i ≤ tick b false
def projection (x : W) (R : Pool) (a : W) (i : Bool) := ∃ b, line x R a b i

/-- Every candidate defines one threshold b0. Its value is still
true at b0 and already false at b1. -/
def change (p : Bool → Prop) := (decide (p false) ^^ decide (p true))=true
def localChange (x : W) (R : Pool) (a : W) := ∃ b, change (line x R a b)
def globalChange (x : W) (R : Pool) (a : W) := change (projection x R a)
def conflict (x a : W) := localChange x all a ≠ globalChange x all a

theorem drop (p : Bool → Prop) (mon : p true → p false) :
    change p ↔ p false ∧ ¬p true := by
  by_cases yes : p true
  · simp [change,yes,mon yes]
  · simp [change,yes]

theorem monotone (x : W) (R : Pool) (a b : W) :
    line x R a b true → line x R a b false :=
  fun h => ⟨h.1,h.2.1,h.2.2.1,(successive a).le.trans h.2.2.2⟩

theorem own (x : W) (R : Pool) (a b : W) :
    change (line x R a b) ↔ candidate x b ∧ R b ∧ a=b := by
  rw [drop _ (monotone _ _ _ _)]
  constructor
  · rintro ⟨⟨len,c,r,le⟩,no⟩
    have q := rules (len.trans c.1.symm)
    exact ⟨c,r,le_antisymm (q.1.mp le) (le_of_not_gt fun lt => no ⟨len,c,r,q.2.mpr lt⟩)⟩
  · rintro ⟨c,r,rfl⟩
    exact ⟨⟨c.1,c,r,le_rfl⟩,fun bad => not_le_of_gt (successive _) bad.2.2.2⟩

theorem before (x : W) (R : Pool) (a : W) :
    localChange x R a ↔ candidate x a ∧ R a := by
  simp only [localChange,own]
  exact ⟨fun ⟨b,c,r,e⟩ => e.symm ▸ And.intro c r,fun h => ⟨a,h.1,h.2,rfl⟩⟩

/-- Removing all but the maximum preserves every answer at every
sample, including samples at addresses that are not candidates. -/
theorem envelope {x h : W} (m : best x h) (a : W) (i : Bool) :
    projection x all a i ↔ a.length=span x ∧ tick a i ≤ tick h false := by
  constructor
  · rintro ⟨b,len,c,_,ok⟩
    exact ⟨len,ok.trans ((rules (c.1.trans m.1.1.symm)).1.mpr (m.2 b c))⟩
  · rintro ⟨len,ok⟩;exact ⟨h,len,m.1,trivial,ok⟩

theorem after {x h : W} (m : best x h) (a : W) :
    globalChange x all a ↔ a=h := by
  have e : projection x all a = line x all a h := by
    funext i;apply propext
    rw [envelope m,line,all]
    simp [m.1]
  rw [globalChange,e,own];simp [m.1,all]

theorem only_exception (x a : W) : globalChange x all a ↔ single x a := by
  obtain ⟨h,m,uniqueH⟩ := Thread.max_unique x
  rw [after m,boundary]
  exact ⟨fun e => e.symm ▸ m,uniqueH _⟩

theorem interchanges (x a : W) :
    (localChange x all a ↔ candidate x a) ∧
    (globalChange x all a ↔ best x a) ∧
    ((decide (localChange x all a) ^^ decide (globalChange x all a))=true ↔ further x a) := by
  have f : localChange x all a ↔ candidate x a := by rw [before,all,and_true]
  refine ⟨f,(only_exception _ _).trans (boundary _ _),?_⟩
  have sub := fun h : further x a => (inclusion _ _).2.1.mp ((inclusion _ _).2.2 h)
  by_cases h : further x a
  · have g : ¬globalChange x all a := fun p => ((only_exception x a).mp p).2 h
    simp [h,f,sub h,g]
  · have g : globalChange x all a ↔ localChange x all a := by
      rw [only_exception,single,(inclusion _ _).2.1,f]
      exact and_iff_left h
    simp [g,h]

theorem conflict_iff (x a : W) : conflict x a ↔ further x a := by
  rw [← (interchanges x a).2.2,conflict]
  generalize localChange x all a = p
  generalize globalChange x all a = q
  by_cases a : p <;> by_cases b : q <;> simp [a,b]

/-- No appeal to an arbitrary class of decoders. The exchange failure
on ONE public language, already at two fixed ticks of address zero. -/
def disagreement : Language := {z | conflict (pairFst z) (pairSnd z)}
theorem complete_gap : NPComplete disagreement := by
  have eq : disagreement=later := by
    ext z; exact conflict_iff _ _
  rw [eq];exact complete

theorem sample (x : W) :
    localChange x all (repeated x false) ∧
      (globalChange x all (repeated x false) ↔ x ∉ SAT3) ∧
      (conflict x (repeated x false) ↔ x ∈ SAT3) := by
  refine ⟨(interchanges x _).1.mpr (Thread.fallback x),?_,(conflict_iff _ _).trans (zero x).2⟩
  rw [only_exception,single,and_iff_right (zero x).1,(zero x).2]

theorem same_cut {x y h : W} (b : Built x y) (u : Shores.hole y h) (a : W) :
    (globalChange x all a ↔ Plain.spare y a) ∧
    (globalChange x all a ↔ a=h) ∧
    (conflict x a ↔ candidate x a ∧ Stars.live y a) ∧
    (∀ i, (Preset.alarmBit y a Preset.experiment i ^^ Preset.elapsedBit y a Preset.experiment i)
       = decide (globalChange x all a)) := by
  refine ⟨(only_exception _ _).trans (remaining b _).2.1,
    after ((Thread.missing b h).mp u) a,(conflict_iff _ _).trans (remaining b _).1,fun i => ?_⟩
  rw [Preset.phase_law b,show Preset.experiment.shift=true by decide,Bool.and_true,marked]
  exact decide_eq_decide.mpr ((only_exception x a).trans (remaining b a).2.2).symm

/-- Exactly on the vacancy the two orders AGREE. The one-unit
discrepancy between the inclusive and strict tests is their shared
boundary, not itself a counterexample to commuting projection. -/
theorem at_hole {x y h : W} (b : Built x y) (u : Shores.hole y h) :
    localChange x all h ∧ globalChange x all h ∧ ¬conflict x h ∧ initial x h ∧ ¬further x h := by
  have p := (boundary _ _).mpr ((Thread.missing b h).mp u)
  exact ⟨(interchanges _ _).1.mpr ((inclusion _ _).2.1.mp p.1),
    (only_exception _ _).mpr p,mt (conflict_iff _ _).mp p.2,p⟩

end
end BarrierRoundTrip.Boundary
#print axioms BarrierRoundTrip.Boundary.own
#print axioms BarrierRoundTrip.Boundary.envelope
#print axioms BarrierRoundTrip.Boundary.interchanges
#print axioms BarrierRoundTrip.Boundary.complete_gap
#print axioms BarrierRoundTrip.Boundary.sample
#print axioms BarrierRoundTrip.Boundary.same_cut
#print axioms BarrierRoundTrip.Boundary.at_hole
