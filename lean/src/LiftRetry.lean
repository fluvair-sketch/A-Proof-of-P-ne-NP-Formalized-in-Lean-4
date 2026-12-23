import LiftHistory

/-! The phase becomes exactly the remaining uncertainty AFTER a
specific wrong room is observed. This supplies a test for whether
there is a two-visit strategy. The traveller remembers the full label. -/
namespace Elevator
open LivePairs
open scoped Classical
noncomputable section

def after (U : Set World) (d : Door) (v : Venue) :=
  {w | w∈U ∧ room w d=v}
def direct (U : Set World) := ∃ d : Door, ∀ w∈U, d=w.1
def phaseFixed (U : Set World) := ∃ b : Bool, ∀ w∈U, b=w.2
def two (U : Set World) :=
  ∃ (d : Door) (again : Venue → Door), ∀ w∈U, d=w.1 ∨ again (room w d)=w.1
def three (U : Set World) :=
  ∃ (d : Door) (again : Venue → Door) (last : Venue → Venue → Door), ∀ w∈U,
    d=w.1 ∨ again (room w d)=w.1 ∨ last (room w d) (room w (again (room w d)))=w.1

theorem three_enough (U : Set World) : three U :=
  ⟨0,fun _ => 1,fun _ _ => 2,fun w _ =>
    (by decide : ∀ d : Door, 0=d ∨ 1=d ∨ 2=d) w.1⟩

theorem same_error : ∀ (d : Door) (u v : World),
    room u d≠0 → room u d=room v d → (u.1=v.1 ↔ u.2=v.2) := by decide

theorem constant_iff {X : Type} [Inhabited X] (U : Set World) (f : World → X) :
    (∃ a, ∀ w∈U, a=f w) ↔ ∀ u∈U, ∀ v∈U, f u=f v := by
  constructor
  · rintro ⟨x,e⟩ u p v q; exact (e u p).symm.trans (e v q)
  · intro h
    by_cases nonempty : U.Nonempty
    · obtain ⟨u,hu⟩ := nonempty
      exact ⟨_,h _ hu⟩
    · exact ⟨default,fun u p => (nonempty ⟨u,p⟩).elim⟩

theorem after_iff (U : Set World) (d : Door) (v : Venue) (wrong : v≠0) :
    direct (after U d v) ↔ phaseFixed (after U d v) := by
  unfold direct phaseFixed
  rw [constant_iff _ (fun w => w.1),constant_iff _ (fun w => w.2)]
  exact forall_congr' fun u => forall_congr' fun hu => forall_congr' fun z =>
    forall_congr' fun hz => same_error d u z (hu.2.symm ▸ wrong) (hu.2.trans hz.2.symm)

theorem opposite (U : Set World) : varied U orientation ↔ ¬phaseFixed U := by
  constructor
  · rintro diff ⟨b,same⟩
    obtain ⟨u,p,l⟩ := diff (!b)
    rw [orientation,named,← same u p] at l
    cases b <;> contradiction
  · intro no b
    by_contra absent
    apply no
    refine ⟨!b,fun w p => ?_⟩
    have diff : w.2≠b := fun eq => absent ⟨w,p,(named Prod.snd w).trans eq⟩
    exact (by decide : ∀ a b : Bool, a≠b → (!b)=a) _ _ diff

theorem second (U : Set World) :
    two U ↔ ∃ d, ∀ v : Venue, v≠0 → direct (after U d v) := by
  constructor
  · rintro ⟨d,f,hit⟩
    refine ⟨d,fun v ne => ⟨f v,fun w p => ?_⟩⟩
    rcases hit w p.1 with e|e
    · exact (ne (p.2.symm.trans ((hall w d).mpr e))).elim
    · rw [← p.2];exact e
  · rintro ⟨d,go⟩
    have answer (v : Venue) : ∃ j : Door, v≠0 → ∀ w∈after U d v, j=w.1 := by
      by_cases h : v=0
      · exact ⟨0,fun n => (n h).elim⟩
      · obtain ⟨j,ok⟩ := go v h
        exact ⟨j,fun _ => ok⟩
    choose f good using answer
    refine ⟨d,f,fun w p => ?_⟩
    by_cases eq : room w d=0
    · exact Or.inl ((hall _ _).mp eq)
    · exact Or.inr (good _ eq w ⟨p,rfl⟩)

theorem hard_all : ¬two Set.univ := by
  rintro ⟨d,f,h⟩
  have choose : ∀ a b : Door, ∃ w : World, room w a=1 ∧ a≠w.1 ∧ b≠w.1 := by decide
  obtain ⟨w,e,p,q⟩ := choose d (f 1)
  exact q (e ▸ (h w (Set.mem_univ _)).resolve_left p)

def cost (U : Set World) := if direct U then 1 else if two U then 3 else 5
theorem best (U : Set World) : cost U=5 ↔ ¬two U := by
  have le : direct U → two U := fun ⟨d,hit⟩ =>
    ⟨d,fun _ => d,fun w p => Or.inl (hit w p)⟩
  by_cases m : direct U
  · simp [cost,m,le m]
  · by_cases h : two U <;> simp [cost,m,h]

theorem sharp : cost Set.univ=5 := (best _).mpr hard_all

variable {k : ℕ} {Q : Family} (r : Scene k Q)
include r
theorem retry (U : Set World) (d : Door) (v : Venue) (wrong : v≠0)
    (j n : ℕ) (hn : 0<n) :
    let S := roster Q (after U d v) orientation
    (¬direct (after U d v) ↔ HiddenPhase.dynamic S j) ∧
    (direct (after U d v) ↔ RingBridge.commonRing S n) := by
  have p := bridge r (after U d v) orientation j n hn
  dsimp only
  rw [after_iff U d v wrong,p.1,opposite]
  rw [opposite] at p
  exact ⟨Iff.rfl,not_iff_not.mp p.2.symm⟩

theorem obstruction (U : Set World) (j n : ℕ) (hn : 0<n) :
    cost U=5 ↔ ∀ d : Door, ∃ v : Venue, v≠0 ∧
      let S := roster Q (after U d v) orientation
      HiddenPhase.dynamic S j ∧ ¬RingBridge.commonRing S n := by
  rw [best,second]
  push Not
  refine forall_congr' fun d => exists_congr fun v => and_congr_right fun wrong => ?_
  have t := retry r U d v wrong j n hn
  exact ⟨fun e => ⟨t.1.mp e,mt t.2.mpr e⟩,fun h => t.1.mpr h.1⟩

end
end Elevator
#print axioms Elevator.after_iff
#print axioms Elevator.sharp
#print axioms Elevator.retry
#print axioms Elevator.obstruction
