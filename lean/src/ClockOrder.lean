import ClockKernel

/-! Causal synchronization. Buffer until the old direct packet and
the selected answer have both arrived. The last required arrival is
unchanged. In particular the construction needs no look-ahead and no
knowledge of h. A pure positive-only stopwatch at h never disagrees. -/
namespace BarrierRoundTrip.Timing
open Complexity
open Stars (W vertex live)
open Thread (Built)
open scoped Classical
noncomputable section

def both (s t : Signal) : Signal := fun j => s j && t j
theorem both_mono {s t : Signal} (a : latched s) (b : latched t) : latched (both s t) := by
  intro i j le h
  obtain ⟨l,r⟩ := Bool.and_eq_true _ _ |>.mp h
  exact (Bool.and_eq_true _ _).mpr ⟨a _ _ le l,b _ _ le r⟩

theorem join {s t : Signal} (a : latched s) (b : latched t) :
    (∃ i, both s t i=true) ↔ (∃ i, s i=true) ∧ (∃ i, t i=true) := by
  constructor
  · rintro ⟨i,on⟩
    rw [both,Bool.and_eq_true] at on
    exact ⟨⟨_,on.1⟩,_,on.2⟩
  · rintro ⟨⟨i,u⟩,⟨j,v⟩⟩
    exact ⟨max i j,(Bool.and_eq_true _ _).mpr ⟨a _ _ (le_max_left _ _) u,
      b _ _ (le_max_right _ _) v⟩⟩

namespace Run
variable {y h : W} (R : Run y)

theorem covered (a : W) : (∃ t, R.full a t=true) ↔ vertex y a := by
  simp only [full,Bool.or_eq_true,exists_or,R.positive,R.negative,Shores.hole]
  exact ⟨fun p => p.elim Thread.valid_live And.left,
    fun v => or_iff_not_imp_left.mpr fun no => ⟨v,no⟩⟩

theorem native (u : Shores.hole y h) (T : ℕ) :
    watch (R.kernel h false) T = alarm (R.kernel h false) T := by
  rw [(R.outputs _).1,(R.at_hole u).1,alarm,same (R.direct_mono _)]

/-- Agreement on the completed fold alone, at all deadlines, already
forces synchronized release. After the last arrival that fold is zero. -/
theorem stable (a : W) :
    (∀ T, alarm (R.answered a) T = watch (R.answered a) T) ↔ R.direct a=R.full a := by
  rw [equivalent]
  constructor
  · intro rise
    funext t
    by_contra neq
    have sat : R.answered a t=true :=
      (by decide : ∀ u v : Bool, u≠v → (u ^^ v)=true) _ _ neq
    have v : vertex y a := by
      cases d : R.direct a t
      · exact (R.covered a).mp ⟨t,by
          cases f : R.full a t
          · exact (neq (d.trans f.symm)).elim
          · rfl⟩
      · exact (R.packet a).mp ⟨_,d⟩
    obtain ⟨i,di⟩ := (R.packet _).mpr v
    obtain ⟨j,fj⟩ := (R.covered _).mpr v
    let T := max t (max i j)
    have yes := rise t T (le_max_left _ _) sat
    rw [answered,mix,R.direct_mono _ i T (by unfold T;omega) di,
      R.full_mono _ j T (by unfold T;omega) fj] at yes
    contradiction
  · intro tied
    intro i j _ yes
    rw [answered,tied,mix,Bool.xor_self] at yes;contradiction

theorem channels (a : W) (t : ℕ) :
    (R.full a t ^^ R.pos a t) = R.neg a t :=
  (by decide : ∀ p n : Bool, (p=true → n=true → False) →
    ((p || n) ^^ p)=n) _ _ (R.exclusive a t t)

theorem stable_pair (a : W) :
    (∀ T, alarm (R.raw a) T = watch (R.raw a) T ∧
      alarm (R.answered a) T = watch (R.answered a) T) ↔ R.direct a=R.full a := by
  constructor
  · exact fun all => (R.stable a).mp (fun t => (all t).2)
  · intro tied t
    have raw : R.raw a=R.neg a := by
      funext i;rw [raw,mix,tied,R.channels]
    exact ⟨by rw [raw,alarm,same (R.neg_mono a)], (R.stable a).mpr tied t⟩

def ready (a : W) := both (R.direct a) (R.full a)

/-- The synchronizer only ANDs flags that are already present. -/
def commit : Run y where
  direct := R.ready
  pos a := both (R.direct a) (R.pos a)
  neg a := both (R.direct a) (R.neg a)
  direct_mono a := both_mono (R.direct_mono a) (R.full_mono a)
  pos_mono a := both_mono (R.direct_mono a) (R.pos_mono a)
  neg_mono a := both_mono (R.direct_mono a) (R.neg_mono a)
  packet a := by
    rw [ready,join (R.direct_mono _) (R.full_mono _),R.packet,R.covered,and_self]
  positive a := by
    rw [join (R.direct_mono _) (R.pos_mono _),R.packet,R.positive]
    exact and_iff_right_of_imp Thread.valid_live
  negative a := by
    rw [join (R.direct_mono _) (R.neg_mono _),R.packet,R.negative]
    exact and_iff_right_of_imp And.left

theorem tied (a : W) : R.commit.direct a=R.commit.full a := by
  funext t
  exact (by decide : ∀ d p n : Bool, (d && (p || n)) = ((d && p) || (d && n)))
    (R.direct a t) (R.pos a t) (R.neg a t)

theorem aligned (a : W) (T : ℕ) :
    R.commit.ready a=R.ready a ∧
    R.commit.before a T = R.commit.between a T ∧
    R.commit.between a T = watch (R.commit.finalGate a) T ∧
    R.commit.between a T = (R.direct a T && R.neg a T) := by
  have orig : R.commit.ready a=R.ready a := by
    unfold ready
    rw [← R.tied]
    funext j;rw [both,Bool.and_self];rfl
  have ok := (R.commit.stable_pair a).mpr (R.tied _) T
  have e : R.commit.split a T=R.commit.neg a T := by
    rw [split,mix,← ok.1,← ok.2]
    exact congrFun (R.commit.alarm_eq a) T
  obtain ⟨first,_,last,mid⟩ := R.commit.positions a T
  exact ⟨orig,first.trans (mid.trans e).symm,(mid.trans e).trans last.symm,mid.trans e⟩

/-- No causal buffer can present both flags in lockstep earlier than
the original joint availability. The commit construction attains it. -/
theorem earliest (a : W) (d c : Signal) (synchronous : d=c)
    (noDirect : ∀ i, d i=true → R.direct a i=true)
    (noAnswer : ∀ i, c i=true → R.full a i=true) (T : ℕ) (on : d T=true) :
    R.commit.direct a T=true := by
  exact (Bool.and_eq_true _ _).mpr ⟨noDirect T on,noAnswer T (synchronous ▸ on)⟩

/-- A reordering that covers exactly the ticks up to T does not
change the existential first-arrival test at T. -/
theorem sample_eq (s : Signal) (ρ : ℕ → ℕ) (T : ℕ)
    (sameRange : ∀ i≤T, ∃ j≤T, ρ j=i) (within : ∀ i≤T, ρ i≤T) :
    watch (s ∘ ρ) T = watch s T := by
  apply Bool.eq_iff_iff.mpr
  rw [watch_iff,watch_iff]
  constructor
  · exact fun ⟨i,le,h⟩ => ⟨_,within _ le,h⟩
  · rintro ⟨i,le,h⟩
    obtain ⟨j,p,e⟩ := sameRange _ le
    exact ⟨_,p,by simpa only [Function.comp_apply,e] using h⟩

end Run
end
end BarrierRoundTrip.Timing
#print axioms BarrierRoundTrip.Timing.Run.native
#print axioms BarrierRoundTrip.Timing.Run.stable_pair
#print axioms BarrierRoundTrip.Timing.Run.aligned
#print axioms BarrierRoundTrip.Timing.Run.earliest
