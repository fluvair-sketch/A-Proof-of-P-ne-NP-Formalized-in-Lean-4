import OpenStars
import CutAlgebra

/-! Actual separation of two routes BEFORE existential projection.
The test uses only bit 6 of the prefix on the public wire. The row
index and the truth bit are not passed to the filter. -/
namespace BarrierRoundTrip.Cut
open Complexity LivePairs FixedTests SecondExchange
open Weave.OddCube (Corner Filling Odd add origin conv)
open Pinned (switch)
open PanelFormula (candidate)
open scoped Classical
noncomputable section
abbrev W := List Bool

/-- true selects the off-diagonal route. Indices start at zero. -/
def tag (p : W) := !((p[6]?).getD false)

theorem tag_public : FPPred (fun p => tag p = true) := by
  have bit := FPPred.getBit id_mem_FP (UnaryFn.const 6)
  exact bit.not.of_iff fun p => by simp [tag]

def lane (b : Bool) (q : Query) (A : Panel 7) (r : Filling) : Filling :=
  fun i => decide (∃ j : Corner, r j = true ∧ tag (A (e i) (e j)) = b ∧
    yes (cell q A (e i) (e j)))

theorem before_merge (q : Query) (A : Panel 7) (r : Filling) :
    transport q A r = union (lane false q A r) (lane true q A r) := by
  funext i
  apply Bool.eq_iff_iff.mpr
  change SecondExchange.projected q (A (e i)) r = true ↔ _
  rw [SecondExchange.projected,decide_eq_true_eq,union,Bool.or_eq_true,lane,lane,
    decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨j,h,y⟩
    cases t : tag (A (e i) (e j))
    · exact Or.inl ⟨j,h,t,y⟩
    · exact Or.inr ⟨j,h,t,y⟩
  · rintro (⟨j,h,_,y⟩|⟨j,h,_,y⟩) <;> exact ⟨j,h,y⟩

def Routes (q : Query) (A : Panel 7) (H : Prop) :=
  (∀ i j : Corner, yes (cell q A (e i) (e j)) ↔ j=i ∨ j=mate i ∧ H) ∧
  (∀ i, tag (A (e i) (e i)) = false) ∧ (∀ i, tag (A (e i) (e (mate i))) = true)

theorem straight {q : Query} {A : Panel 7} {H : Prop} (h : Routes q A H) (r : Filling) :
    lane false q A r = r := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [lane,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,t,hit⟩
    rcases (h.1 i j).mp hit with e|⟨e,_⟩
    · exact e ▸ hj
    · subst j;rw [h.2.2] at t;contradiction
  · exact fun ok => ⟨i,ok,h.2.1 i,(h.1 i i).mpr (Or.inl rfl)⟩

theorem crossing {q : Query} {A : Panel 7} {H : Prop} (h : Routes q A H) (r : Filling) :
    lane true q A r = if H then J r else blank := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [lane,decide_eq_true_eq]
  constructor
  · rintro ⟨j,hj,t,hit⟩
    rcases (h.1 i j).mp hit with e|⟨e,hH⟩
    · subst j;rw [h.2.1] at t;contradiction
    · rw [ite_eq_left hH,J,← e]
      exact hj
  · intro hit
    by_cases hH : H
    · rw [ite_eq_left hH] at hit
      exact ⟨mate i,hit,h.2.2 i,(h.1 _ _).mpr (Or.inr ⟨rfl,hH⟩)⟩
    · rw [ite_eq_right hH] at hit
      exact (Bool.false_ne_true hit).elim

theorem corners (i j : Corner) :
    (add i j = origin ↔ j=i) ∧ (add i j = switch ↔ j=mate i) :=
  (by decide : ∀ i j : Corner,
    (add i j = origin ↔ j=i) ∧ (add i j = switch ↔ j=mate i)) i j

theorem address (φ : SAT.CNF) (m : ℕ) (small : m ≤ φ.encode.length)
    (a : W) (len : a.length=m) :
    Routes (Static.root φ m) (Static.main a) (Stars.live (Static.pack φ m) a) := by
  subst m
  rw [Stars.support φ a.length small a rfl]
  unfold Routes Static.main Static.rows Pinned.make cell
  simp only [Equiv.symm_apply_apply]
  refine ⟨fun i j => (Static.live_main φ a small _).trans ?_,?_,?_⟩
  · rw [(corners i j).1,(corners i j).2]
  · intro i;rw [(corners i i).1.mpr rfl];rfl
  · intro i;rw [(corners i (mate i)).2.mpr rfl];rfl

theorem pinned (φ : SAT.CNF) (three : φ.Is3CNF) :
    Routes (Pinned.root φ) Pinned.mainPanel φ.Satisfiable := by
  unfold Routes Pinned.mainPanel Pinned.make cell
  simp only [Equiv.symm_apply_apply]
  refine ⟨fun i j => (Pinned.live_main φ three _).trans ?_,?_,?_⟩
  · rw [(corners i j).1,(corners i j).2]
  · intro i;rw [(corners i i).1.mpr rfl];rfl
  · intro i;rw [(corners i (mate i)).2.mpr rfl];rfl

/-- Raw access to the bit matters. Even after fixing the address, the
complete native level-two signature need not determine this bit. -/
theorem tag_hidden (φ : SAT.CNF) (a : W) (even : a.length%2=0) :
    ¬∃ d : List ℕ → Bool, ∀ i j : Corner,
      d (view 2 (cell (Static.root φ a.length) (Static.main a) (e i) (e j))) =
        tag (Static.main a (e i) (e j)) := by
  rintro ⟨d,ok⟩
  have g := Static.geometry Static.first φ a even
  have same := g.2.2.2 (e origin) (e switch) (e origin)
  have eq := (ok origin origin).symm.trans ((congrArg d same).trans (ok switch origin))
  simp only [Static.main,Static.rows,Pinned.make,Equiv.symm_apply_apply] at eq
  exact Bool.false_ne_true eq

end
end BarrierRoundTrip.Cut
#print axioms BarrierRoundTrip.Cut.tag_public
#print axioms BarrierRoundTrip.Cut.before_merge
#print axioms BarrierRoundTrip.Cut.address
#print axioms BarrierRoundTrip.Cut.pinned
#print axioms BarrierRoundTrip.Cut.tag_hidden
