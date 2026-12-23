import TwinSheet

/-! # A local transition with no free successor choice

The operation joins the old X port to the new Y port. On legal pairs,
fixing the cross readings and the exterior uniquely determines the new
record. Static legality alone does NOT impose this operation.
-/
namespace Contact
open MagicGrid Rectangle TwinSheet

def result (P : Pairing) (e r : Cell) :=
  if showAt P e then shift P (mask r) (lawful r) else P

def joins (P Q : Pairing) (e r : Cell) :=
  locked P Q ∧ (∀ f, val (mask r) f = false → val P.X f = val Q.X f) ∧
  val P.X e = val Q.Y e

theorem delta (P : Pairing) (e r f : Cell) :
    val (result P e r).X f = (val P.X f ^^ (showAt P e && val (mask r) f)) ∧
    val (result P e r).Y f = (val P.Y f ^^ (showAt P e && val (mask r) f)) := by
  cases h : showAt P e
  · simp [result,h]
  · simpa [result,h] using act P (mask r) (lawful r) f

theorem kept (P : Pairing) (e r f : Cell) : showAt (result P e r) f = showAt P f := by
  unfold result
  split
  · exact stays _ _ _ _
  · rfl

theorem swapped (P : Pairing) {e r : Cell} (inside : val (mask r) e = true) :
    val (result P e r).Y e = val P.X e ∧ val (result P e r).X e = val P.Y e := by
  rw [(delta P e r e).2,(delta P e r e).1,inside,showAt]
  cases val P.X e <;> cases val P.Y e <;> exact ⟨rfl,rfl⟩

theorem valid (P : Pairing) {e r : Cell} (inside : val (mask r) e = true) :
    joins P (result P e r) e r := by
  refine ⟨fun f => (kept _ _ _ f).symm,?_,(swapped P inside).1.symm⟩
  intro f outside
  rw [(delta P e r f).1,outside];simp

theorem unique {P Q : Pairing} {e r : Cell} (covered : val (mask r) e = true)
    (h : joins P Q e r) : Q = result P e r := by
  have rigidAtR := rigid r (xor P.X Q.X) (cycle h.1) (by
    intro f out
    change (val P.X f ^^ val Q.X f) = false
    rw [h.2.1 f out,Bool.xor_self])
  have trigger : val (xor P.X Q.X) e = showAt P e := by
    rw [same_change h.1]
    change (val P.Y e ^^ val Q.Y e) = (val P.X e ^^ val P.Y e)
    rw [← h.2.2,Bool.xor_comm]
  have dx (f : Cell) : (val P.X f ^^ val Q.X f) = (showAt P e && val (mask r) f) := by
    have t : val (xor P.X Q.X) r = showAt P e := by
      have j := rigidAtR e
      rw [covered,Bool.and_true,trigger] at j;exact j.symm
    exact (rigidAtR f).trans (by rw [t])
  have dy (f : Cell) : (val P.Y f ^^ val Q.Y f) = (showAt P e && val (mask r) f) := by
    change val (xor P.Y Q.Y) f = _
    rw [← same_change h.1];exact dx f
  have cancel : ∀ a b c : Bool, (a ^^ b) = c → b = (a ^^ c) := by decide
  apply TwinSheet.ext
  · funext i j;exact (cancel _ _ _ (dx (i,j))).trans (delta P e r (i,j)).1.symm
  · funext i j;exact (cancel _ _ _ (dy (i,j))).trans (delta P e r (i,j)).2.symm

theorem exact (P : Pairing) {e r : Cell} (inside : val (mask r) e = true) :
    ∃! Q, joins P Q e r := ⟨_,valid P inside,fun _ h => unique inside h⟩

theorem page (P : Pairing) (e r : Cell) :
    sheet (result P e r) = (sheet P ^^ showAt P e) := by
  rw [sheet,sheet,(delta P e r anchor).1,common,Bool.and_true]

theorem reverse (P : Pairing) (e r : Cell) : result (result P e r) e r = P := by
  rw [result,kept]
  cases h : showAt P e <;> simp [result,h,twice]
end Contact
