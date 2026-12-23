import ClockWeave

/-! Use the anomaly as the input filling of the actual eight-slot
transport, not just a time stamp attached to an independent board.
The two instruments inject different fillings exactly on the one
exceptional fibre after its last positive companion has returned. -/
namespace BarrierRoundTrip.Timing
open Complexity LivePairs SecondExchange FixedTests
open Weave.OddCube (Corner Filling)
open Weave.Cauchy (encode encode_injective)
open Stars (W vertex live edge)
open Thread (Built ports allowed)
open scoped Classical
noncomputable section

def pulse (b : Bool) : Filling := if b then K15Code.f else Cut.blank
def observable (k : ℕ) (q : Query) (A : Panel 7) (r : Filling) :=
  ∃ d : List ℕ → Bool, ∀ i, d (obs k (packed q) (A (e i))) = transport q A r i

theorem fires {k : ℕ} {q : Query} {A : Panel 7} (sq : Square k q A) (b : Bool) :
    observable k q A (pulse b) ↔ b=false := by
  rw [observable,readable_iff sq]
  cases b
  · exact iff_of_true ⟨false,fun _ => rfl⟩ rfl
  · exact iff_of_false k15_varies (by decide)

theorem board {y h : W} (ok : Shores.linked y) (u : Shores.hole y h) :
    Square 2 (Static.base y) (Static.main h) := by
  have geometry := (ok _ u.1).1.2.1
  have real : Realizes (Static.base y) (Static.main h) := by
    intro i
    refine ⟨geometry.1 i,fun j => ?_⟩
    obtain ⟨a,rfl⟩ := e.surjective i
    obtain ⟨b,rfl⟩ := e.surjective j
    change yes (cell (Static.base y) (Static.main h) (e a) (e b)) ↔ e b=e a
    rw [(ok _ u.1).2.2.1.1,e.injective.eq_iff]
    simp [u.2]
  exact ⟨real,geometry.2⟩

def contrast (k : ℕ) (q : Query) (A : Panel 7) (s t : Bool) :=
    transport q A (pulse s) = K15Code.f ∧
    transport q A (pulse t) = Cut.blank ∧
    encode (transport q A (pulse s)) ≠ encode (transport q A (pulse t)) ∧
    ¬observable k q A (pulse s) ∧ observable k q A (pulse t)

theorem hit {k : ℕ} {q : Query} {A : Panel 7} (sq : Square k q A)
    {s t : Bool} (yes : s=true) (no : t=false) : contrast k q A s t := by
  subst s;subst t
  have different : K15Code.f ≠ Cut.blank := Ne.symm (Plain.nonzero odd_k15)
  refine ⟨?_,?_,?_,fun obs => (by decide : true≠false) ((fires sq _).mp obs),(fires sq _).mpr rfl⟩
  · rw [transport_id _ _ sq.1];rfl
  · rw [transport_id _ _ sq.1];rfl
  · rw [transport_id _ _ sq.1];exact fun eq => different (encode_injective eq)

/-- This is unconditional. Whenever the program stages are fair it
is attained on every input at the latest first positive hit. -/
theorem native_square {x y h : W} (S : Search y) (b : Built x y) (u : Shores.hole y h)
    (T : ℕ) :
    contrast 2 (Static.base y) (Static.main h) ((S.run b).before h T)
      ((S.run b).between h T) ↔ S.finish x ≤ T := by
  have sq := board b.1 u
  have law := S.one_probe b u T
  rw [← S.by_finish]
  constructor
  · intro valid
    apply law.1.mp
    have neq : (S.run b).before h T ≠ false :=
      fun off => valid.2.2.2.1 ((fires sq _).mpr off)
    simpa using neq
  · exact fun ready => hit sq (law.1.mpr ready) law.2.2.1

/-- The same bit, inserted on the second exchange of the LAST live
fibre on the SAME formula, carries the obstruction to level k.
An arbitrary common clock record or advice cannot break a tied row. -/
theorem lift {M : OneStream.Menus} {c : OneStream.cofinal M}
    {A : Query → Panel 7} {x y a h : W} {k N : ℕ} {b : Built x y}
    (z : Stage.coupled A M c k N x y b h a) (t : ℕ) :
    let S := Stage.sweep c y
    let R := S.run b
    let q := Stage.query y a
    (contrast k q (A q) (R.before h t) (R.between h t) ↔ S.yes a t=true) ∧
    (S.finish x ≤ t →
      ∀ (U : Type) (shared : U) (D : U → List ℕ → Bool),
        ∃ i, D shared (obs k (packed q) (A q (e i))) ≠
          transport q (A q) (pulse (R.before h t)) i) := by
  let S := Stage.sweep c y
  let R := S.run b
  have u := (Plain.spare_iff b.1 _).mp z.1
  have sq := z.2.2.2.2.2.2.2.2.1
  have l : S.last x a := z.2.2.1
  have toTime : R.before h t=true ↔ S.finish x ≤ t :=
    (S.one_probe b u t).1.trans (S.by_finish _ _)
  have after := fun ready => hit sq (toTime.mpr ready) (S.one_probe b u t).2.2.1
  constructor
  · refine ⟨fun p => (S.last_iff l t).mpr (toTime.mp ?_),fun pos => after ((S.last_iff l t).mp pos)⟩
    have ne : R.before h t ≠ false :=
      fun off => p.2.2.2.1 ((fires sq _).mpr off)
    simpa using ne
  · intro ready U shared D
    by_contra! agree
    exact (after ready).2.2.2.1 ⟨D shared,agree⟩

end
end BarrierRoundTrip.Timing
#print axioms BarrierRoundTrip.Timing.fires
#print axioms BarrierRoundTrip.Timing.board
#print axioms BarrierRoundTrip.Timing.native_square
#print axioms BarrierRoundTrip.Timing.lift
