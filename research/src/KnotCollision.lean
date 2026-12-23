import KnotFoxProbe

/-! An explicit test of the proposed sign convention. If the bits of
the packed query themselves are read as crossings, three basic closed
braid statistics are already forced by a fixed level of the ORIGINAL
signature. This result is conditional on that coding convention only. -/
namespace KnotRoundTrip.Collision
open Complexity LivePairs
open PNP.TriangleSimulation (Word signature)
open scoped Classical

def raw (u : Query) : Word := pair u.1 u.2
def turn (u : Query) := B2.exp (raw u)

theorem counts (w : Word) :
    B2.exp w=(w.count true : ℤ)-(w.count false : ℤ) := by
  induction w with
  | nil => rfl
  | cons x w h =>
    rw [B2.exp,h,List.count_cons,List.count_cons]
    cases x <;> simp [B2.step] <;> omega

theorem visible {k : ℕ} (hi : 6≤k) {u v : Query} (h : view k u=view k v) :
    turn u%2=turn v%2 ∧ turn u%3=turn v%3 ∧ turn u%4=turn v%4 := by
  have s : signature k (raw u)=signature k (raw v) := h
  have x := Scan.counts (m:=3) (by omega : 3+2≤k) s true
  have y := Scan.counts (m:=3) (by omega : 3+2≤k) s false
  have a := Scan.counts (m:=4) hi s true
  have b := Scan.counts (m:=4) hi s false
  rw [turn,turn,counts,counts]
  omega

def matched (u v : Query) :=
  (∀ b : Bool, u.2.count b%2=v.2.count b%2) ∧
  (B2.same (turn u) ↔ B2.same (turn v)) ∧
  (B2.coloured (turn u) ↔ B2.coloured (turn v)) ∧
  ∀ a b, B2.links (turn u) a → B2.links (turn v) b → a%2=b%2

theorem inherited {k : ℕ} (hi : 6≤k) {u v : Query} (h : view k u=view k v) :
    matched u v := by
  obtain ⟨e2,e3,e4⟩ := visible hi h
  refine ⟨Scan.raw_parity (by omega) h,?_,?_,?_⟩
  · rw [B2.same,B2.same,e2]
  · rw [B2.fox_test,B2.fox_test,e3]
  · intro a b ca cb
    unfold B2.links at ca cb
    omega

theorem final :
    (PNP.ArithmeticTransfer.SourceTransfer ↔
      ∀ k≥6, ∃ p : LivePairs.Pair, opp p ∧ same k p ∧ matched p.1 p.2) ∧
    ((∀ k≥6, ∃ p : LivePairs.Pair, opp p ∧ same k p ∧ matched p.1 p.2) ↔ P≠NP) := by
  have e : PNP.ArithmeticTransfer.SourceTransfer ↔
      ∀ k≥6, ∃ p : LivePairs.Pair, opp p ∧ same k p ∧ matched p.1 p.2 := by
    rw [levels]
    constructor
    · intro all k hi
      obtain ⟨p,a,b⟩ := all k
      exact ⟨p,a,b,inherited hi b⟩
    · intro all k
      obtain ⟨p,a,b,_⟩ := all (max k 6) (le_max_right _ _)
      exact ⟨p,a,lower (le_max_left k 6) b⟩
  exact ⟨e,e.symm.trans BarrierRoundTrip.Positive.Lap.r1_strength⟩

end KnotRoundTrip.Collision
