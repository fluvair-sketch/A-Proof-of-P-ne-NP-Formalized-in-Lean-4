import PrefixMotion

/-! # One fixed lift, one tape, every standard time

A joint lift is an ultrafilter on actual (query,word) pairs, carried by
legal packets. We never replace this filter when extending the tape. The
projection is equality of ultrafilters, not merely of their P profiles.
-/
namespace FixedSheet
open LivePairs LiveFork CheckedMenu FullExterior Filter PrefixMotion
open scoped Classical
noncomputable section
abbrev Row := Query × CheckedMenu.Word
abbrev Joint := Ultrafilter Row

def holds (h : Joint) (s : CheckedMenu.Word) :=
  ∀ᶠ r in (h : Filter Row), Follow.Ext (LiveFork.append r.1 s) r.2

def over (h : Joint) (u : Lift) := h.map Prod.fst = u ∧ holds h []

/-- The joint lift is not an additional premise for existence. -/
theorem lift {u : Lift} (live : positive u) : ∃ h, over h u := by
  have chooseOne (q : Query) : ∃ w, yes q → Follow.Ext q w := by
    by_cases a : yes q
    · obtain ⟨w,e⟩ := a;exact ⟨w,fun _ => e⟩
    · exact ⟨[],fun e => (a e).elim⟩
  choose pick valid using chooseOne
  let pack : Query → Row := fun q => (q,pick q)
  refine ⟨u.map pack,?_,?_⟩
  · rw [Ultrafilter.map_map];exact Ultrafilter.map_id' u
  · change ∀ᶠ q in (u : Filter Query), Follow.Ext (LiveFork.append q []) (pick q)
    exact (show ∀ᶠ q in (u : Filter Query), yes q from live).mono fun q a => by
      simpa [LiveFork.append] using valid q a

variable {u v : Lift} {h : Joint} {s t : CheckedMenu.Word}

theorem living (base : over h u) (hs : holds h s) : positive (push u s) := by
  rw [← base.1]
  change ∀ᶠ r in (h : Filter Row), yes (LiveFork.append r.1 s)
  exact hs.mono fun r p => ⟨r.2,p⟩

theorem moves (a : opposed u v) (base : over h u) (hs : holds h s) :
    opposed (push u s) (push v s) := (preserve _ a).mpr (living base hs)

theorem unfinished (a : opposed u v) (base : over h u) (hs : holds h s) :
    ∀ᶠ r in (h : Filter Row), ¬Complexity.SAT.ThreeSAT.Witness r.1.1 (r.1.2++s) := by
  have notDone := never_done (moves a base hs)
  rw [← base.1] at notDone
  exact notDone

theorem one_more (a : opposed u v) (base : over h u) (hs : holds h s) :
    ∃ b : Bool, holds h (s++[b]) := by
  apply (Ultrafilter.eventually_exists_iff (f:=h) (P:=fun b r =>
    Follow.Ext (LiveFork.append r.1 (s++[b])) r.2)).mp
  refine (hs.and (unfinished a base hs)).mono fun r hr => ?_
  obtain ⟨⟨ok,pre⟩,no⟩ := hr
  change r.1.2++s <+: r.2 at pre
  obtain ⟨rest,eq⟩ := pre
  cases rest with
  | nil =>
    rw [List.append_nil] at eq
    exact (no (eq.symm ▸ ok)).elim
  | cons b tail =>
    refine ⟨b,ok,tail,?_⟩
    change (r.1.2++(s++[b]))++tail=r.2
    simpa only [List.append_assoc,List.cons_append,List.nil_append] using eq

theorem determined (hs : holds h s) (ht : holds h t) (len : s.length=t.length) : s=t := by
  obtain ⟨r,⟨_,xs⟩,⟨_,xt⟩⟩ := (hs.and ht).exists
  change r.1.2++s <+: r.2 at xs
  change r.1.2++t <+: r.2 at xt
  have eq : r.1.2++s=r.1.2++t := by
    rw [List.prefix_iff_eq_take.mp xs,List.prefix_iff_eq_take.mp xt]
    simp only [List.length_append,len]
  exact List.append_cancel_left eq

def block (bits : ℕ → Bool) : ℕ → CheckedMenu.Word
  | 0 => []
  | n+1 => block bits n ++ [bits n]

theorem width (bits : ℕ → Bool) (n : ℕ) : (block bits n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [block,ih]

def walk (h : Joint) : ℕ → CheckedMenu.Word
  | 0 => []
  | n+1 => let s := walk h n; s ++ [decide (holds h (s++[true]))]

theorem carried (a : opposed u v) (base : over h u) (n : ℕ) : holds h (walk h n) := by
  induction n with
  | zero => exact base.2
  | succ n ih =>
    obtain ⟨b,p⟩ := one_more a base ih
    have forced : decide (holds h (walk h n ++ [true]))=b := by
      cases b with
      | false =>
        apply decide_eq_false;intro other
        have e := determined p other (by simp)
        simp at e
      | true => exact decide_eq_true p
    rw [walk,forced];exact p

def tape (h : Joint) (n : ℕ) := decide (holds h (walk h n ++ [true]))

theorem same_walk (h : Joint) (n : ℕ) : block (tape h) n=walk h n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [block,ih];rfl

/-- The quantifiers are for each opposed pair, for EACH fixed legal
joint lift over that very u, a unique stream, then ALL standard times. -/
theorem persistence (a : opposed u v) (base : over h u) :
    ∃! bits : ℕ → Bool, ∀ n, holds h (block bits n) ∧
      opposed (push u (block bits n)) (push v (block bits n)) := by
  have initial (n : ℕ) : holds h (block (tape h) n) := by
    rw [same_walk];exact carried a base n
  refine ⟨tape h,fun n => ⟨initial n,moves a base (initial n)⟩,?_⟩
  intro other ok
  have sameAt (n : ℕ) := determined (ok n).1 (initial n) (by rw [width,width])
  funext n
  have e := sameAt (n+1)
  rw [block,block,sameAt n] at e
  simpa using e
end
end FixedSheet
