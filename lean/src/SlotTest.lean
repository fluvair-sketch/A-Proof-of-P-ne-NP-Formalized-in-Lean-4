import SlotPatch
import ClockCut

/-! Any retraction of the two-slot geometry, even one not given
by a discrete choice of standard maps, reveals an input-dependent
bit at a single point with a fixed gap of one half. -/
namespace KnotRoundTrip.Next.SlotSpace
open Complexity BarrierRoundTrip Finset
open Elevator.Middle (W)
open unitInterval
open scoped Classical
noncomputable section
open Reverse (slots firstSet lastSet selected)
open Register (Gate)
open Thread (Public Built best)
open Plain (sound)

def focus := Spot.Ordered.Screen.arc false (⟨1/2,by constructor <;> norm_num⟩ : I)

theorem test_point : focus∈oval ∧ focus.im= -(1/2) := by
  exact ⟨.inr ⟨_,rfl⟩,by norm_num [focus,Spot.Ordered.Screen.arc,Spot.Ordered.arch]⟩
theorem above {p : ℂ} (h : p∈upper) : 0≤p.im := by
  obtain ⟨t,rfl⟩ := h
  rw [Spot.Ordered.Screen.arc,Spot.Ordered.Screen.xy_im]
  have q := (Spot.Ordered.arch_bounds true t).1
  simpa only [Bool.not_true,show Spot.Ordered.arch false t=0 from rfl,sub_zero] using q

abbrev Reader := W → W → ℂ → ℂ
def realizer (C : W → W) (D : Gate) (R : Reader) :=
  ∀ x a, a∈firstSet D x →
    retracts (arcs (slots D x (C x) true false) a) (arcs (slots D x (C x) true true) a)
      (R x a)
def closeRead (D : Gate) (R : Reader) (r : W → W → ℝ) :=
  ∀ x a, a∈firstSet D x → |r x a-(R x a focus).im|<1/4
def signal (r : W → W → ℝ) : Gate := fun x a => decide (r x a< -(1/4))
def sampled (R : Reader) := fun x a => (R x a focus).im
def feasible (C : W → W) (D : Gate) :=
  ∃ R r, realizer C D R ∧ closeRead D R r ∧ Public (signal r)

variable {C : W → W} {D : Gate} {R : Reader} {r : W → W → ℝ}
theorem precise_read (D : Gate) (R : Reader) : closeRead D R (sampled R) :=
  fun x a _ => by norm_num [sampled]

theorem gap (c : ∀ x, Positive.compiled x (C x)) (p : realizer C D R)
    {x a : W} (q : a∈firstSet D x) :
    (best x a → 0≤(R x a focus).im) ∧ (¬best x a → R x a focus=focus) := by
  obtain ⟨l,v⟩ := available (c x) D _ q
  have h := p x a q
  rw [l,v] at h
  have w : a∈lastSet D x ↔ ¬best x a :=
    Reverse.last_mem.trans ((Reverse.active D x a).trans (and_iff_right (Reverse.first_mem.mp q)))
  constructor
  · intro t
    rw [ite_eq_right (mt w.mp (not_not.mpr t))] at h
    exact above (h.2.2.1 test_point.1)
  intro t
  rw [ite_eq_left (w.mpr t)] at h
  exact h.2.2.2 _ test_point.1

theorem measured (c : ∀ x, Positive.compiled x (C x)) (p : realizer C D R)
    (u : closeRead D R r) {x a : W} (q : a∈firstSet D x) :
    signal r x a=true ↔ ¬best x a := by
  obtain ⟨l,v⟩ := gap c p q
  have k := abs_lt.mp (u x a q)
  rw [signal,decide_eq_true_eq]
  constructor
  · intro t e;linarith [l e,k.1]
  intro e
  rw [v e,test_point.2] at k;linarith [k.2]

theorem std_reader (c : ∀ x, Positive.compiled x (C x)) (D : Gate) :
    ∃ R, realizer C D R ∧ ∀ x a, signal (sampled R) x a=true ↔ ¬best x a := by
  let H : Reader := fun x a => map (decide (¬best x a))
  refine ⟨H,fun x a h => (choice (c _) D a h _).mpr decide_eq_true_iff,?_⟩
  intro x a
  by_cases h : best x a
  · have y : H x a=fold := by simp [H,h];rfl
    rw [signal,sampled,y,decide_eq_true_eq]
    have v := above (retract.2.1 test_point.1)
    exact iff_of_false (by linarith) (not_not.mpr h)
  have y : H x a=id := by simp [H,h];rfl
  rw [signal,sampled,y,decide_eq_true_eq,id_eq,test_point.2]
  exact iff_of_true (by norm_num) h

end
end KnotRoundTrip.Next.SlotSpace
