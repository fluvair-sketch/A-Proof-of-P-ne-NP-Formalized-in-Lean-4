import FixedSheet

/-! # A single root sheet for a prescribed itinerary; common limits in time

The diagonal construction in `realize` keeps the exact root ultrafilter.
`at_time` uses the same time ultrafilter on the two sides and on records.
-/
namespace TapeLimit
open LivePairs FixedTests FullExterior PrefixMotion FixedSheet Filter
open scoped Classical
noncomputable section

variable {u v : Lift} {h : Joint}

def route (u : Lift) (b : ℕ → Bool) := ∀ n, positive (push u (block b n))

theorem nested (b : ℕ → Bool) {i j : ℕ} (le : i ≤ j) : block b i <+: block b j := by
  induction j, le using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ j _ ih => rw [block];exact ih.trans (List.prefix_append _ _)

theorem shorter {s t : CheckedMenu.Word} (pre : s <+: t) (yesT : holds h t) : holds h s := by
  refine yesT.mono fun r good => ⟨good.1,?_⟩
  have old : r.1.2++t <+: r.2 := good.2
  change r.1.2++s <+: r.2
  obtain ⟨a,e⟩ := pre
  exact (show r.1.2++s <+: r.1.2++t from ⟨a,by rw [List.append_assoc,e]⟩).trans old

/-- Reconstructing a single lift uses a free ultrafilter over the finite
horizons. No diagonal is interchanged with an infinite intersection. -/
theorem realize (u : Lift) (b : ℕ → Bool) : route u b ↔
    ∃ h : Joint, over h u ∧ ∀ n, holds h (block b n) := by
  constructor
  · intro live
    have each (n : ℕ) : ∃ j : Joint, j.map Prod.fst=u ∧ holds j (block b n) := by
      have pick (q : Query) : ∃ w, yes (LiveFork.append q (block b n)) →
          Follow.Ext (LiveFork.append q (block b n)) w := by
        by_cases a : yes (LiveFork.append q (block b n))
        · obtain ⟨w,e⟩ := a;exact ⟨w,fun _ => e⟩
        · exact ⟨[],fun e => (a e).elim⟩
      choose w ok using pick
      refine ⟨u.map (fun q => (q,w q)),?_,?_⟩
      · rw [Ultrafilter.map_map];exact Ultrafilter.map_id' u
      · exact (show ∀ᶠ q in (u : Filter Query), yes (LiveFork.append q (block b n)) from live n).mono ok
    choose j root spans using each
    obtain ⟨U,tail⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
    let k := U.bind j
    have projects : k.map Prod.fst=u := by
      apply Ultrafilter.ext;intro S
      change (∀ᶠ n in (U : Filter ℕ), S ∈ (j n).map Prod.fst) ↔ S ∈ u
      simp [root]
    have all (i : ℕ) : holds k (block b i) := by
      change ∀ᶠ n in (U : Filter ℕ), holds (j n) (block b i)
      exact ((eventually_ge_atTop i).filter_mono tail).mono fun n le => shorter (nested b le) (spans n)
    exact ⟨k,⟨projects,all 0⟩,all⟩
  · rintro ⟨h,base,all⟩ n;exact living base (all n)

/-- One standard packet simultaneously serves the whole prescribed
finite horizon in each set from the original joint lift. -/
theorem finite_record (a : opposed u v) (base : over h u) (n : ℕ)
    {S : Set FixedSheet.Row} (large : S ∈ h) :
    ∃ r ∈ S, ∀ i ≤ n, Follow.Ext (LiveFork.append r.1 (block (tape h) i)) r.2 ∧
      ¬Complexity.SAT.ThreeSAT.Witness r.1.1 (r.1.2 ++ block (tape h) i) := by
  have simultaneous : ∀ᶠ r in (h : Filter FixedSheet.Row), ∀ i ∈ Finset.range (n+1),
      Follow.Ext (LiveFork.append r.1 (block (tape h) i)) r.2 ∧
      ¬Complexity.SAT.ThreeSAT.Witness r.1.1 (r.1.2 ++ block (tape h) i) := by
    apply (eventually_all_finset _).mpr
    intro i _
    have ok : holds h (block (tape h) i) := by rw [same_walk];exact carried a base _
    exact ok.and (unfinished a base ok)
  obtain ⟨r,mem,all⟩ := ((show ∀ᶠ r in (h : Filter FixedSheet.Row), r ∈ S from large).and simultaneous).exists
  exact ⟨r,mem,fun i hi => all i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩

def shift (h : Joint) (s : CheckedMenu.Word) : Joint :=
  h.map (fun r => (LiveFork.append r.1 s,r.2))

theorem transfer (base : over h u) {s : CheckedMenu.Word} (ok : holds h s) :
    over (shift h s) (push u s) ∧ (shift h s).map Prod.snd=h.map Prod.snd := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [shift,Ultrafilter.map_map,push,← base.1,Ultrafilter.map_map];rfl
  · change ∀ᶠ r in (h : Filter FixedSheet.Row), Follow.Ext (LiveFork.append (LiveFork.append r.1 s) []) r.2
    simpa [LiveFork.append,holds] using ok
  · rw [shift,Ultrafilter.map_map];rfl

/-- Every joint ultralimit along the same times stays opposed. -/
theorem limit {I : Type} (U : Ultrafilter I) (a b : I → Lift) (live : ∀ i, opposed (a i) (b i)) :
    opposed (U.bind a) (U.bind b) := by
  refine ⟨?_,?_,?_⟩
  · funext T;apply decide_eq_decide.mpr
    change (∀ᶠ i in (U : Filter I), {q | packed q ∈ T.val} ∈ a i) ↔
      (∀ᶠ i in (U : Filter I), {q | packed q ∈ T.val} ∈ b i)
    exact eventually_congr (Eventually.of_forall fun i =>
      FullExterior.test (live i).1 T.val T.property)
  · change ∀ᶠ i in (U : Filter I), positive (a i)
    exact Eventually.of_forall fun i => (live i).2.1
  · change ¬ ∀ᶠ i in (U : Filter I), positive (b i)
    intro e;obtain ⟨i,yesI⟩ := e.exists;exact (live i).2.2 yesI

theorem at_time (a : opposed u v) (base : over h u) (U : Ultrafilter ℕ) :
    let A := U.bind (fun n => push u (walk h n))
    let B := U.bind (fun n => push v (walk h n))
    let K := U.bind (fun n => shift h (walk h n))
    opposed A B ∧ over K A ∧ K.map Prod.snd=h.map Prod.snd := by
  have ok (n : ℕ) := transfer base (carried a base n)
  refine ⟨limit U _ _ (fun n => moves a base (carried a base n)),⟨?_,?_⟩,?_⟩
  · apply Ultrafilter.ext;intro S
    change (∀ᶠ n in (U : Filter ℕ), S ∈ (shift h (walk h n)).map Prod.fst) ↔
      (∀ᶠ n in (U : Filter ℕ), S ∈ push u (walk h n))
    exact eventually_congr (Eventually.of_forall fun n => by rw [(ok n).1.1])
  · change ∀ᶠ n in (U : Filter ℕ), holds (shift h (walk h n)) []
    exact Eventually.of_forall fun n => (ok n).1.2
  · apply Ultrafilter.ext;intro S
    change (∀ᶠ n in (U : Filter ℕ), S ∈ (shift h (walk h n)).map Prod.snd) ↔ S ∈ h.map Prod.snd
    have eq (n : ℕ) := (ok n).2
    simp_rw [eq];simp
end
end TapeLimit
