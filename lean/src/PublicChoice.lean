import OrbitMachine

/-! # What a purely public controller cannot do

The old 'three closures' lemma supplies a possibly NEW center from the
given split. A common negative partner and both forced signs can be fixed
before the external rule. This is the one-bit result, not the paper's
stronger universal closed-set construction.
-/
namespace PublicChoice
open Filter LivePairs LiveFork FixedTests OnePoint FullExterior PrefixMotion
open scoped Classical
noncomputable section

def largeAt (u : Lift) (z : Point) := ∀ k, ∀ᶠ q in (u : Filter Query), profile q k = z k

theorem from_side {D : Set Query} {z : Point} (h : z ∈ side D) :
    ∃ u : Lift, D ∈ u ∧ largeAt u z := by
  choose q mem near using fun i => OnePoint.realize h i
  obtain ⟨U,le⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  refine ⟨U.map q,?_,?_⟩
  · change ∀ᶠ i in (U : Filter ℕ), q i ∈ D
    exact Eventually.of_forall mem
  · intro k
    change ∀ᶠ i in (U : Filter ℕ), profile (q i) k = z k
    exact ((eventually_ge_atTop k).filter_mono le).mono fun i hi => near i k hi

theorem exterior {u v : Lift} {z : Point} (a : largeAt u z) (b : largeAt v z) : same u v := by
  funext T;apply decide_eq_decide.mpr
  obtain ⟨k,cap⟩ := (test_iff _).mp T.property
  have stable (q r : Query) (l : profile q k=z k) (h : profile r k=z k) :
      packed q ∈ T.val ↔ packed r ∈ T.val :=
    decide_eq_decide.mp (cap.constant_on_types (u:=packed q) (v:=packed r)
      ((entry_eq k _ _).mp (l.trans h.symm)))
  change (∀ᶠ q in (u : Filter Query), packed q ∈ T.val) ↔
    (∀ᶠ q in (v : Filter Query), packed q ∈ T.val)
  constructor
  · intro yesU;obtain ⟨q,h,l⟩ := (yesU.and (a k)).exists
    exact (b k).mono fun r hr => (stable _ _ l hr).mp h
  · intro yesV;obtain ⟨r,h,l⟩ := (yesV.and (b k)).exists
    exact (a k).mono fun q hq => (stable _ _ hq l).mpr h

theorem unique_step {u : Lift} {b : Bool} (forced : parents b ∈ u) (i : Bool) :
    FullExterior.positive (push u [i]) ↔ i=b := by
  have f : ∀ᶠ q in (u : Filter Query), Forced q b := forced
  change (∀ᶠ q in (u : Filter Query), yes (child q i)) ↔ i=b
  constructor
  · intro h;obtain ⟨_,e,g⟩ := (f.and h).exists;exact (e.2 i).mp g
  · intro eq;exact f.mono fun _ e => (e.2 i).mpr eq

theorem pair_of_signs {u v : Lift} (a : opposed u v) :
    ∃ (w : Lift) (p : Bool → Lift), ∀ b, opposed (p b) w ∧
      ∀ i, opposed (push (p b) [i]) (push w [i]) ↔ i=b := by
  obtain ⟨z,l,r,n⟩ := LoomEndpoint.one_point_iff.mp (DefectStream.source (TimeLimit.of_opposed a))
  obtain ⟨w,no,bw⟩ := from_side n
  choose p hp bp using fun b => from_side (SameCenter.side_at (z:=z) ⟨l,r⟩ b)
  refine ⟨w,p,fun b => ?_⟩
  have posU : FullExterior.positive (p b) :=
    (show ∀ᶠ q in (p b : Filter Query), Forced q b from hp b).mono fun _ h => LiveFork.positive h
  have nW : ¬FullExterior.positive w := Ultrafilter.compl_mem_iff_notMem.mp no
  have split : opposed (p b) w := ⟨exterior (bp b) bw,posU,nW⟩
  exact ⟨split,fun i => (preserve _ split).trans (unique_step (hp b) i)⟩

/-- There is no rule of the public profile alone that keeps every
opposed starting pair opposed, even with no efficiency requirement. -/
theorem no_public {u v : Lift} (a : opposed u v) :
    ¬ ∃ chooseBit : Profile → Bool, ∀ x y : Lift, opposed x y →
      opposed (push x [chooseBit (project x)]) (push y [chooseBit (project x)]) := by
  obtain ⟨w,p,both⟩ := pair_of_signs a
  rintro ⟨chooseBit,safe⟩
  let b := !(chooseBit (project w))
  have ok := (both b).1
  have e := ((both b).2 _).mp (safe _ _ ok)
  rw [show project (p b)=project w from ok.1] at e
  exact (by decide : ∀ i : Bool, i ≠ !i) _ e
end
end PublicChoice
