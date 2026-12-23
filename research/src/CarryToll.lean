import CarrySquare

/-! The smallest uniform integer error compatible with recording
the actual exchange of two fixed certificates is exactly two.
This is a defect of an extra assignment of braid exponents. It
does not measure machine running time or either arithmetic bill. -/
namespace KnotRoundTrip.Next.Coherence
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle (W)
open Spot (wire forget k15)
open Spot.Ordered (code)
open scoped Classical
noncomputable section
open Spot.Ordered (sample ticket)
def selected (z : W) (b : Bool) := sample z (if b then 2 else 1)
theorem distinct (z : W) : selected z false≠selected z true :=
  (Spot.Ordered.inject z).ne (by decide : 1≠2)
def permutes (z : W) (f : Op) (b : Bool) :=
  ∀ a, run f z (selected z a)=selected z (a ^^ b)

def records (d : Bool) (z : W) (L : Label ℤ) :=
  ∀ f, endo d f → ∀ b, permutes z f b → B2.lifts b (L false false f)
def liftAt (z : W) : Label ℤ := fun s t f =>
  if s=false ∧ t=false ∧ run f z (selected z false)=selected z true then 1 else 0
def fits (d : Bool) (z : W) (δ : ℤ) :=
  ∃ L, L false false stay=0 ∧ records d z L ∧ error d L δ

theorem prescribed {w : W} (p : 8≤w.length) (d : Bool) :
    permutes (Spot.Free.board w) (flip d) true := by
  have t := on_set p d
  intro a;cases a
  · exact t.2.1
  exact t.2.2.1

theorem lift_base (z : W) : liftAt z false false stay=0 := by
  simp [liftAt,use_stay,distinct]

theorem lift_correct (z : W) (d : Bool) : records d z (liftAt z) := by
  intro f _ b e
  have h := e false
  rw [Bool.false_xor] at h
  cases b
  · simp [B2.lifts,liftAt,h,distinct]
  simp [B2.lifts,liftAt,h]

theorem affordable (z : W) (d : Bool) {δ : ℤ} (q : 2≤δ) : error d (liftAt z) δ := by
  have between (a b f) : 0≤liftAt z a b f ∧ liftAt z a b f≤1 := by
    unfold liftAt;split <;> decide
  intro a b c f g h _ _ _ _
  have p := between a b f
  have r := between b c g
  have s := between a c h
  rw [abs_le];constructor <;> omega

theorem minimum {w : W} (l : 8≤w.length) (d : Bool) (δ : ℤ) :
    fits d (Spot.Free.board w) δ ↔ 2≤δ := by
  constructor
  · rintro ⟨L,i,c,p⟩
    have s := c _ (acts d) true (prescribed l d)
    exact (toll p i s).1
  exact fun h => ⟨_,lift_base _,lift_correct _ _,affordable _ _ h⟩

theorem stable (d : Bool) {w : W} (l : 8≤w.length) :
    let z := Spot.Free.board w
    iso d (flip d) ∧ can d z ∧ permutes z (flip d) true ∧
    run (flip d) z ticket=ticket ∧
    (∀ i, valid d z (selected z i) ∧
      k15 (run (flip d) z (selected z i))=k15 (selected z i)) ∧
    (∀ δ, fits d z δ ↔ 2≤δ) ∧
    ∀ L, records d z L → ∃ n, B2.links (L false false (flip d)+L false false (flip d)) n ∧
      n%2=1 ∧ n≠0 := by
  have c := on_set l d
  refine ⟨actual_iso d,c.1,prescribed l d,c.2.2.2.1,?_,minimum l d,?_⟩
  · intro i
    have v : valid d (Spot.Free.board w) (selected (Spot.Free.board w) i) := by
      cases i
      · exact c.1.1
      exact c.1.2.1
    exact ⟨v,(tested (acts d) v).2.2.2⟩
  intro L r
  have t := B2.same_lift (r _ (acts d) true (prescribed l d))
  exact ⟨_,t.2.1,t.2.2.1,t.2.2.2.1⟩

end
end KnotRoundTrip.Next.Coherence
