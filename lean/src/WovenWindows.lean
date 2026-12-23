import ObservationAxis

/-! # The same admissible pair throughout each moving window

We choose a pair ultrafilter before the sheet, observation level, clock,
and horizon. In particular the two endpoints are not chosen from two
unrelated projected closures. Every candidate in old finite menus is
checked against the original prefix verifier at each time.
-/
namespace WovenWindows
open Filter LivePairs CheckedMenu FixedTests FullExterior PrefixMotion FixedSheet
open scoped Classical
noncomputable section

abbrev PairU := Ultrafilter LivePairs.Pair
abbrev Packet := LivePairs.Pair × Word

def plus (s : Word) (p : LivePairs.Pair) := LiveFork.append p.1 s
def minus (s : Word) (p : LivePairs.Pair) := LiveFork.append p.2 s

theorem original {U : PairU} (p : Paired U) : opposed (U.map Prod.fst) (U.map Prod.snd) := by
  refine ⟨?_,?_,?_⟩
  · funext T;apply decide_eq_decide.mpr
    obtain ⟨k,c⟩ := (test_iff _).mp T.property
    change (∀ᶠ a in (U : Filter LivePairs.Pair), packed a.1 ∈ T.val) ↔
      (∀ᶠ a in (U : Filter LivePairs.Pair), packed a.2 ∈ T.val)
    exact eventually_congr ((p.fixed k).mono fun a e => decide_eq_decide.mp
      (c.constant_on_types (u:=packed a.1) (v:=packed a.2) e))
  · change ∀ᶠ a in (U : Filter LivePairs.Pair), yes a.1
    exact p.split.mono fun _ h => h.1
  · change ¬ ∀ᶠ a in (U : Filter LivePairs.Pair), yes a.2
    intro h;obtain ⟨_,a,b⟩ := (p.split.and h).exists;exact a.2 b

variable {U : PairU} {h : Joint}

theorem agreement (p : Paired U) (s : Word) (k : ℕ) :
    ∀ᶠ a in (U : Filter LivePairs.Pair), view k (plus s a)=view k (minus s a) := by
  obtain ⟨m,back⟩ := LiveFork.change s k
  exact (p.fixed m).mono fun _ e => back _ _ e

theorem fresh (p : Paired U) (s : Word) (old : Finset Query) :
    ∀ᶠ a in (U : Filter LivePairs.Pair), plus s a ∉ old ∧ minus s a ∉ old := by
  obtain ⟨k,iso⟩ := FiniteSplit.isolate_finset old
  refine (p.split.and (agreement p s k)).mono ?_
  rintro a ⟨pair,eq⟩
  have diff : plus s a ≠ minus s a := by
    intro e
    have one := congrArg Prod.fst e
    have two := congrArg Prod.snd e
    change a.1.1=a.2.1 at one
    change a.1.2++s=a.2.2++s at two
    have two : a.1.2=a.2.2 := List.append_cancel_right two
    exact pair.2 ((show a.1=a.2 from Prod.ext one two) ▸ pair.1)
  exact ⟨fun x => diff (iso _ x _ eq.symm).symm,fun y => diff (iso _ y _ eq)⟩

/-- All four clauses concern the same finite positive row, its same
legal word, the paired negative row, and the same old program menu. -/
def window (h : Joint) (k N : ℕ) (old : Finset Query) (S : Finset Program) (a : Packet) :=
  ∀ i ≤ N, let x := plus (walk h i) a.1; let y := minus (walk h i) a.1
           Follow.Ext x a.2 ∧ ¬yes y ∧ view k x = view k y ∧ x ∉ old ∧ y ∉ old ∧ miss S x

theorem joint (p : Paired U) (base : over h (U.map Prod.fst))
    (k N : ℕ) (old : Finset Query) (S : Finset Program)
    {D : Set LivePairs.Pair} (inside : D ∈ U) {Z : Set FixedSheet.Row} (request : Z ∈ h) :
    ∃ a : Packet, a.1 ∈ D ∧ (a.1.1,a.2) ∈ Z ∧ window h k N old S a := by
  have onSheet : ∀ᶠ r in (h : Filter FixedSheet.Row), ∀ i ∈ Finset.range (N+1),
      Follow.Ext (LiveFork.append r.1 (walk h i)) r.2 ∧ miss S (LiveFork.append r.1 (walk h i)) := by
    apply (eventually_all_finset _).mpr
    intro i _
    have ok := carried (original p) base i
    have bad := (TimeLimit.every_stage (moves (original p) base ok) (fun _ => S) 0).mono
      (fun _ e => e.2)
    rw [← base.1] at bad
    exact ok.and bad
  let Y : Set FixedSheet.Row := {r | r ∈ Z ∧ ∀ i ∈ Finset.range (N+1),
      Follow.Ext (LiveFork.append r.1 (walk h i)) r.2 ∧ miss S (LiveFork.append r.1 (walk h i))}
  have ys : Y ∈ h := (show ∀ᶠ r in (h : Filter FixedSheet.Row), r ∈ Z from request).and onSheet
  have roots : Prod.fst '' Y ∈ U.map Prod.fst := by
    rw [← base.1];exact (show ∀ᶠ r in (h : Filter FixedSheet.Row), r ∈ Y from ys).mono
      fun r e => ⟨r,e,rfl⟩
  have jointObs : ∀ᶠ a in (U : Filter LivePairs.Pair), ∀ i ∈ Finset.range (N+1),
      view k (plus (walk h i) a) = view k (minus (walk h i) a) ∧
      plus (walk h i) a ∉ old ∧ minus (walk h i) a ∉ old := by
    apply (eventually_all_finset _).mpr
    exact fun i _ => (agreement p _ _).and (fresh p _ _)
  have start : ∀ᶠ a in (U : Filter LivePairs.Pair), a ∈ D := inside
  have meet : ∀ᶠ a in (U : Filter LivePairs.Pair), a.1 ∈ Prod.fst '' Y := roots
  obtain ⟨a,⟨⟨mem,sg⟩,agree⟩,r,⟨wanted,ans⟩,root⟩ := (((start.and p.split).and jointObs).and meet).exists
  change r.1=a.1 at root
  rw [root] at ans
  refine ⟨(a,r.2),mem,?_,?_⟩
  · change (a.1,r.2) ∈ Z;rw [← root];exact wanted
  · intro i le
    have hi := Finset.mem_range.mpr (Nat.lt_succ_of_le le)
    obtain ⟨e,x,y⟩ := agree i hi
    exact ⟨(ans i hi).1,fun good => sg.2 (inherited good),e,x,y,(ans i hi).2⟩

/-- A diagonal contact supplies all finite demands with a fixed pair
coupling and sheet. The membership requests can be nested adaptively. -/
theorem source {D : Set LivePairs.Pair} (soundD : ∀ a ∈ D, opp a) (contact : JointLimit.Contact D) :
    ∃ U : PairU, ∃ h : Joint, Paired U ∧ over h (U.map Prod.fst) ∧ D ∈ U ∧
      ∀ k N old S, ∃ a : Packet, a.1 ∈ D ∧ window h k N old S a := by
  obtain ⟨U,d,p,_⟩ := JointLimit.common_direction soundD contact
  obtain ⟨h,base⟩ := FixedSheet.lift (original p).2.1
  refine ⟨U,h,p,base,d,fun k N old S => ?_⟩
  obtain ⟨a,mem,_,ok⟩ := joint p base k N old S d (show Set.univ ∈ h from Filter.univ_mem)
  exact ⟨a,mem,ok⟩
end
end WovenWindows
