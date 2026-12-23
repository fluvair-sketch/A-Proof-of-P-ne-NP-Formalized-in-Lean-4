import Boundary

/-!
# Two vertex questions before the next expansion suffice to close the exit

First request both layer-2 columns (index 1 below). Their two unused
outgoing slots are committed as zero. At any later stage the three original
columns cannot all agree between two legal histories. Five questions in
all suffice in the raw two-history game, not necessarily in the separate
private-check variant.
-/
namespace Seal
open DoubleRail MagicGrid

def closed (X : Board) := ∀ a b, X.link 2 a b = false

theorem remains {A X : Board} (bound : bounded 2 A)
    (h : ∀ j, DoubleRail.read A (.level 1 j) = DoubleRail.read X (.level 1 j)) : closed X := by
  intro a b
  cases b
  · exact (congrArg DoubleRail.Reading.r0 (h a)).symm.trans (bound.2 2 le_rfl a false)
  · exact (congrArg DoubleRail.Reading.r1 (h a)).symm.trans (bound.2 2 le_rfl a true)

/-- No restriction on the number of layers added after the first two reads. -/
theorem five (X Y : Board)
    (px : ∀ j, X.link 0 true j = false) (py : ∀ j, Y.link 0 true j = false)
    (l : legal false X) (r : legal true Y) (cap : closed Y)
    (term : ∀ j, DoubleRail.read X (.level 1 j) = DoubleRail.read Y (.level 1 j)) :
    ∃ j, DoubleRail.read X (.base (true,j)) ≠ DoubleRail.read Y (.base (true,j)) := by
  by_contra bad
  have col (j : Idx) : DoubleRail.read X (.base (true,j)) = DoubleRail.read Y (.base (true,j)) :=
    Classical.byContradiction fun h => bad ⟨j,h⟩
  have cells : X.core=Y.core := by
    funext i j
    exact congrFun (congrArg DoubleRail.Reading.triple (col j)) i
  have h0 : Boundary.cut X 0 = Boundary.cut Y 0 := by
    have a : X.link 0 false false = Y.link 0 false false := congrArg DoubleRail.Reading.r0 (col 2)
    have b : X.link 0 false true = Y.link 0 false true := congrArg DoubleRail.Reading.r1 (col 2)
    rw [Boundary.cut,Boundary.cut,a,b,px,px,py,py]
  have h1 : X.link 1 = Y.link 1 := by
    funext a b
    cases a
    · exact congrArg DoubleRail.Reading.l0 (term b)
    · exact congrArg DoubleRail.Reading.l1 (term b)
  have eql : Boundary.total X 2 = Boundary.total Y 2 := by
    rw [Boundary.total,Boundary.total,Boundary.total,Boundary.total,Boundary.total,Boundary.total,
      cells,h0]
    unfold Boundary.cut
    rw [h1]
  have stop : Boundary.cut Y 2 = false := by
    simp only [Boundary.cut,cap false false,cap false true,cap true false,cap true true];rfl
  have odd := Boundary.right Y py r 1
  change Boundary.total Y (2+1) = true at odd
  rw [Boundary.total,stop,Bool.xor_false] at odd
  exact Bool.false_ne_true (((Boundary.left X l 1).symm.trans eql).trans odd)
end Seal
