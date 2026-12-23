import CalibratePoint

/-! A single unavoidable unit: it is paid either by a changed
answer at the fixed address or by an actual discarded live address.
There is no premise that the two replies have to agree. -/
namespace KnotRoundTrip.Next.Calibration
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best Built Public ports)
open Plain (price sound discarded)
open Register (Gate exactSecond)
open NameSwap (panel)
open Spot (on)
open scoped Classical
noncomputable section
variable {w z x y a : W} {D E : Gate} {g : W → W}

def initial (g : W → W) (D : Gate) :=
  ∀ w, let z := panel w
    sound (warm z) (g (warm z)) (D z)
def safe (g : W → W) (E : Gate) :=
  ∀ w, let z := panel w
    sound (cold z) (g (cold z)) (E z)
def changed (D E : Gate) (z : W) := D z (tag z)≠E z (tag z)
def loss (g : W → W) (E : Gate) (z : W) :=
  tag z∈discarded (cold z) (g (cold z)) (E z)
def unit (p : Prop) := if p then (1:ℕ) else 0
def old : Gate := Spot.choose tag

theorem known : Public old := Spot.public_choice tag_fp
theorem always (b : ∀ x, Built x (g x)) (w : W) :
    let z := panel w
    sound (warm z) (g (warm z)) (old z) ∧ price (warm z) (g (warm z)) (old z)=1 ∧
    exactSecond (warm z) (g (warm z)) (old z) := by
  let z := panel w
  have h : Plain.matching (warm z) (g (warm z)) (old z) := by
    intro a _
    rw [old,Spot.choose,Thread.marked]
    exact decide_eq_decide.mpr ((Thread.singleton (b _) ((Thread.missing (b _) _).mpr
      (upper w)) _).symm)
  obtain ⟨p,t⟩ := (Plain.tight (b _) _).mpr h
  exact ⟨p,t,(Register.characterization _ _ _).mpr h⟩

theorem before (b : ∀ x, Built x (g x)) (p : initial g D) (w : W) :
    D (panel w) (tag (panel w))=true :=
  Plain.says_no (b _) ((Thread.missing (b _) _).mpr (upper w)) _ (p w)
theorem after (b : ∀ x, Built x (g x)) (s : safe g E) (w : W) (h : w∉SAT.language) :
    E (panel w) (tag (panel w))=true :=
  Plain.says_no (b _) ((Thread.missing (b _) _).mpr ((first_truth w).mpr h)) _ (s w)

theorem lives (b : ∀ x, Built x (g x)) (w : W) :
    let z := panel w
    Stars.live (g (cold z)) (tag z) ↔ w∈SAT.language := by
  have c := (present w).2.2.2.1
  exact ((b _).2.2 _ (((b _).2.1 _).mpr c.1)).trans ((not_congr (first_truth w)).trans not_not)

theorem forgotten (b : ∀ x, Built x (g x)) (E : Gate) (w : W) :
    let z := panel w
    loss g E z ↔ E z (tag z)=true ∧ w∈SAT.language := by
  have l := lives b w
  have p := Thread.allowed.mpr (present w).2.2.2.1.1
  exact Finset.mem_filter.trans ((and_iff_right p).trans (and_congr_right fun _ => l))

theorem paid (b : ∀ x, Built x (g x)) (p : initial g D) (s : safe g E) (w : W) :
    let z := panel w
    unit (changed D E z)+unit (loss g E z)=Elevator.Screen.minimum (Elevator.Screen.base w) ∧
    (changed D E z ∨ loss g E z ↔ Spot.exceptional true z 0) ∧
    ¬(changed D E z ∧ loss g E z) ∧
    (loss g E z → 3≤price (cold z) (g (cold z)) (E z) ∧
      ¬exactSecond (cold z) (g (cold z)) (E z)) := by
  have m : loss g E (panel w) ↔ E (panel w) (tag (panel w))=true ∧ w∈SAT.language :=
    forgotten b E w
  have a : Spot.exceptional true (panel w) 0 ↔ w∈SAT.language :=
    (Spot.identified _ _ _).trans ((and_iff_right rfl).trans (Spot.panel_on w))
  have f := before b p w
  have e : Elevator.Screen.minimum (Elevator.Screen.base w)=unit (w∈SAT.language) := by
    rw [Elevator.Screen.exact_price,←Elevator.Screen.holds]
    by_cases t : (Elevator.Screen.base w).Satisfiable <;> simp [unit,t]
  let z := panel w
  have r (h : loss g E z) :
      3≤price (cold z) (g (cold z)) (E z) ∧ ¬exactSecond (cold z) (g (cold z)) (E z) := by
    have t := (Turn.folded (d:=E z) (b (cold z))).2.2.2.1.mpr ⟨_,h⟩
    refine ⟨t,fun u => ?_⟩
    have j := ((Plain.tight (b _) _).mpr ((Register.characterization _ _ _).mp u)).2
    omega
  refine ⟨?_,?_,?_,r⟩ <;> rw [m] <;> unfold changed <;> rw [f]
  · rw [e]
    by_cases t : w∈SAT.language
    · cases E (panel w) (tag (panel w)) <;> simp [unit,t]
    simp [unit,t,after b s w t]
  · rw [a]
    by_cases t : w∈SAT.language
    · cases E (panel w) (tag (panel w)) <;> simp [t]
    simp [t,after b s w t]
  cases E (panel w) (tag (panel w)) <;> simp

theorem no_update (b : ∀ x, Built x (g x)) (p : initial g D) (s : safe g E)
    (h : w∈SAT.language) (e : ¬changed D E (panel w)) :
    let z := panel w
    loss g E z ∧ 3≤price (cold z) (g (cold z)) (E z) ∧ ¬exactSecond (cold z) (g (cold z)) (E z) := by
  have q := paid b p s w
  have t := (q.2.1.mpr ((Spot.identified _ _ _).mpr ⟨rfl,(Spot.panel_on _).mpr h⟩)).resolve_left e
  exact ⟨t,q.2.2.2 t⟩
end
end KnotRoundTrip.Next.Calibration
