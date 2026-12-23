import ReaderGraph
import ReturnTest

/-! # From conflicting image tests to paths in the proposed reader's graph -/

namespace ImagePath

open SolverImage ReaderGraph
open PNP.Transfer (Reader Correct)
open PNP.PrefixLanguage (Word Live)
open GateSelf (Site Wire)

/-- Follow the dead query's descent backwards, cross the given link, and
finish at the live query's top edge. No correctness assumption is needed. -/
private theorem bridge {r : Reader} {x p y q : Word}
    (dead : ¬ Live x p) (link : Path r (atQ r x p) (atQ r y q)) (live : Live y q) :
    Blocked r :=
  Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (dead_bot r dead))
    (Relation.EqvGen.trans _ _ _ link (live_top r live))

/-- Equal signatures give the very same vertex, hence a zero-step link. -/
private theorem link_of_key (r : Reader) {x p y q : Word}
    (same : key r.level x p = key r.level y q) : Path r (atQ r x p) (atQ r y q) := by
  have eq : atQ r x p = atQ r y q := congrArg Node.sig same
  rw [eq]
  exact Relation.EqvGen.refl _

/-- The retained right record has a dead left sibling; the erased one has
a live left sibling. Their common trial signature joins the two anchors. -/
theorem path_of_clash (r : PNP.Transfer.Reader) (h : SolverImage.Clash r.level) :
    ReaderGraph.Blocked r := by
  obtain ⟨x, p, w, y, q, z, hx, hy, same, kept, erased⟩ := h
  have dead := (survives hx).mp kept
  have live : Live y (q ++ [false]) := by
    by_contra no
    exact erased ((survives hy).mpr no)
  exact bridge dead (link_of_key r same) live

/-- A split directly connects the empty fiber to the occupied one. -/
theorem path_of_split (r : Reader) (h : ShadowSplit r.level) : Blocked r := by
  obtain ⟨x, p, y, q, same, ⟨w, hw⟩, empty⟩ := h
  have dead : ¬ Live y q := fun live => empty (has_back live)
  exact bridge dead (link_of_key r same.symm) hw.live

/-- The conflicting queries need not have equal signatures: a path suffices. -/
theorem path_of_disagreement {r : Reader} {x p y q : Word}
    (link : Path r (atQ r x p) (atQ r y q)) (diff : ¬ (Live x p ↔ Live y q)) :
    Blocked r := by
  by_cases hx : Live x p
  · have dead : ¬ Live y q := fun hy => diff (iff_of_true hx hy)
    exact bridge dead (Relation.EqvGen.symm _ _ link) hx
  · have live : Live y q := by
      by_contra hy
      exact diff (iff_of_false hx hy)
    exact bridge hx link live

/-- On one fixed formula, connected trial-zero queries cannot disagree on
whether the bypass changes an output unless the anchors are connected. -/
theorem key_link (r : Reader) {n k : ℕ} {s : Site n 1 k} {x : Word}
    (rep : Represents s x) (a b : Wire k)
    (link : Path r (atQ r x (mask a ++ [false])) (atQ r x (mask b ++ [false])))
    (diff : ¬ (Bad s a ↔ Bad s b)) : Blocked r := by
  apply path_of_disagreement link
  intro agree
  exact diff ((rep a).2.symm.trans (agree.trans (rep b).2))

/-- Among actual queries of a correct reader, connectivity is exactly
agreement on the existence of a witness extension. -/
theorem path_iff_live {r : Reader} (hr : Correct r) (x p y q : Word) :
    Path r (atQ r x p) (atQ r y q) ↔ (Live x p ↔ Live y q) := by
  constructor
  · intro link
    by_contra diff
    exact no_path hr (path_of_disagreement link diff)
  · intro agree
    by_cases hx : Live x p
    · exact Relation.EqvGen.trans _ _ _ (live_top r hx)
        (Relation.EqvGen.symm _ _ (live_top r (agree.mp hx)))
    · have hy : ¬ Live y q := fun live => hx (agree.mpr live)
      exact Relation.EqvGen.trans _ _ _ (dead_bot r hx)
        (Relation.EqvGen.symm _ _ (dead_bot r hy))

/-- Both components have actual query representatives: a full witness of
the empty formula and its one-bit overextension. -/
theorem two_classes {r : Reader} (hr : Correct r) :
    ¬ Path r (atQ r blank [false]) (atQ r blank [false, false]) ∧
    ∀ x p : Word,
      (Path r (atQ r x p) (atQ r blank [false]) ↔ Live x p) ∧
      (Path r (atQ r x p) (atQ r blank [false, false]) ↔ ¬ Live x p) := by
  have yes : Live blank [false] := (at_tip false).live
  have no : ¬ Live blank [false, false] := ((no_children_iff (one_bit false)).mpr rfl).1
  simp [path_iff_live hr, yes, no]

end ImagePath
