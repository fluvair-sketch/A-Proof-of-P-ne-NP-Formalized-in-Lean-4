import ClockLaw

/-! Weave exactly the two residuals of the ordinary ring.
The same y and a are used at every time and for both residuals.
pos counts a returned, verified second-route witness. neg counts
a correct negative answer, not an unverified timeout. -/
namespace BarrierRoundTrip.Timing
open Complexity
open Stars (W live vertex)
open Thread (ports allowed Built)
open scoped Classical
noncomputable section

structure Run (y : W) where
  direct : W → Signal
  pos : W → Signal
  neg : W → Signal
  direct_mono : ∀ a, latched (direct a)
  pos_mono : ∀ a, latched (pos a)
  neg_mono : ∀ a, latched (neg a)
  packet : ∀ a, (∃ t, direct a t=true) ↔ vertex y a
  positive : ∀ a, (∃ t, pos a t=true) ↔ live y a
  negative : ∀ a, (∃ t, neg a t=true) ↔ Shores.hole y a

namespace Run
variable {x y h : W} (R : Run y)

def full (a : W) : Signal := fun t => R.pos a t || R.neg a t
def raw (a : W) := mix (R.direct a) (R.pos a)
def answered (a : W) := mix (R.direct a) (R.full a)
def weave (a : W) := mix (R.raw a) (R.answered a)
def split (a : W) := mix (watch (R.raw a)) (watch (R.answered a))
def defect (a : W) := mix (R.weave a) (R.split a)

theorem exclusive (a : W) (i j : ℕ) (pos : R.pos a i=true) (neg : R.neg a j=true) :
    False := ((R.negative a).mp ⟨j,neg⟩).2 ((R.positive a).mp ⟨i,pos⟩)

theorem alarm_eq (a : W) : R.weave a = R.neg a := by
  funext t
  have impossible := R.exclusive a t t
  exact (by decide : ∀ d p n : Bool, (p=true → n=true → False) →
    ((d ^^ p) ^^ (d ^^ (p || n)))=n) _ _ _ impossible

/-- A stopwatch properly placed on the composite always agrees. -/
theorem after (a : W) (T : ℕ) : watch (R.weave a) T = alarm (R.weave a) T := by
  rw [alarm,alarm_eq,same (R.neg_mono _)]

theorem zero_neg {a : W} (notHole : ¬Shores.hole y a) : R.neg a=fun _ => false := by
  funext t
  cases v : R.neg a t
  · rfl
  · exact (notHole ((R.negative a).mp ⟨t,v⟩)).elim

theorem zero_pos {a : W} (hole : Shores.hole y a) : R.pos a=fun _ => false := by
  funext t
  cases v : R.pos a t
  · rfl
  · exact (hole.2 ((R.positive a).mp ⟨t,v⟩)).elim

theorem elsewhere {a : W} (notHole : ¬Shores.hole y a) :
    R.raw a=R.answered a ∧ R.weave a=(fun _ => false) ∧ R.split a=(fun _ => false) := by
  have f : R.full a = R.pos a := by funext t;simp [full,R.zero_neg notHole]
  have e : R.raw a=R.answered a := by rw [answered,f];rfl
  refine ⟨e,(R.alarm_eq a).trans (R.zero_neg notHole),?_⟩
  funext T;rw [split,e,mix,Bool.xor_self]

theorem at_hole (u : Shores.hole y h) :
    R.raw h=R.direct h ∧ R.answered h=mix (R.direct h) (R.neg h) := by
  have a := R.zero_pos u
  have b : R.full h = R.neg h := by funext t; simp [full,a]
  exact ⟨by funext t;simp [raw,mix,a],by rw [answered,b]⟩

/-- A sharp timing law including the tie case. It needs no complexity
hypothesis and makes no uniform bound on the waiting time. -/
theorem exact (a : W) (T : ℕ) :
    R.weave a T ≠ R.split a T ↔
      R.direct a T=true ∧ R.neg a T=true ∧ start (R.direct a) ≠ start (R.neg a) := by
  by_cases u : Shores.hole y a
  · obtain ⟨p,q⟩ := R.at_hole u
    rw [alarm_eq,split,mix,p,q,same (R.direct_mono a)]
    exact ((by decide : ∀ n d w : Bool, (n≠(d ^^ w)) ↔ w≠(d ^^ n)) _ _ _).trans
      (staggered (R.direct_mono a) (R.neg_mono a) T)
  · obtain ⟨_,s,t⟩ := R.elsewhere u
    simp [s,t,R.zero_neg u]

theorem unique_support (b : Built x y) (u : Shores.hole y h) (a : W) (T : ℕ) :
    R.defect a T=true ↔ a=h ∧ R.direct h T=true ∧ R.neg h T=true ∧
      start (R.direct h) ≠ start (R.neg h) := by
  have ne : R.defect a T=true ↔ R.weave a T ≠ R.split a T :=
    (by decide : ∀ s t : Bool, (s ^^ t)=true ↔ s≠t) _ _
  rw [ne,R.exact]
  exact ⟨fun ready => by
    have id := (Thread.singleton b u _).mp ((R.negative _).mp ⟨_,ready.2.1⟩)
    subst a;exact ⟨rfl,ready⟩,fun ⟨e,h⟩ => e.symm ▸ h⟩

theorem settled (b : Built x y) (u : Shores.hole y h) (T : ℕ)
    (d : R.direct h T=true) (n : R.neg h T=true)
    (apart : start (R.direct h) ≠ start (R.neg h)) (a : W) :
    R.weave a T=Thread.marked y a ∧ R.split a T=false ∧
    R.defect a T=Thread.marked y a := by
  by_cases e : a=h
  · subst a
    have diff := (R.exact h T).mpr ⟨d,n,apart⟩
    have pos : R.weave h T=true := (congrFun (R.alarm_eq h) T).trans n
    have no : R.split h T=false := by
      cases c : R.split h T
      · rfl
      · exact (diff (pos.trans c.symm)).elim
    simp [Thread.marked,decide_eq_true u,defect,mix,pos,no]
  · have no := mt (Thread.singleton b u a).mp e
    obtain ⟨_,p,q⟩ := R.elsewhere no
    simp [p,q,defect,mix,Thread.marked,no]

theorem forever (b : Built x y) (u : Shores.hole y h) :
    (∃ T, ∀ t≥T, ∀ a,
      R.weave a t=Thread.marked y a ∧ R.split a t=false ∧
      R.defect a t=Thread.marked y a) ↔
      start (R.direct h) ≠ start (R.neg h) := by
  constructor
  · rintro ⟨T,hT⟩
    have yes := (hT T le_rfl h).2.2.trans (decide_eq_true u)
    exact ((R.unique_support b u _ _).mp yes).2.2.2
  · intro ne
    obtain ⟨i,d⟩ := (R.packet h).mpr u.1
    obtain ⟨j,n⟩ := (R.negative h).mpr u
    exact ⟨max i j,fun t ge =>
      R.settled b u t (R.direct_mono _ _ _ (le_max_left _ _ |>.trans ge) d)
        (R.neg_mono _ _ _ (le_max_right _ _ |>.trans ge) n) ne⟩

theorem synchronized (b : Built x y) (u : Shores.hole y h) :
    (∀ a T, R.weave a T = R.split a T) ↔ start (R.direct h) = start (R.neg h) := by
  constructor
  · intro all
    by_contra e
    obtain ⟨T,ok⟩ := (R.forever b u).mpr e
    have yes := (ok T le_rfl h).2.2.trans (decide_eq_true u)
    rw [defect,mix,all,Bool.xor_self] at yes;contradiction
  · intro eq a T
    by_contra ne
    have yes : R.defect a T=true := (by decide : ∀ s t : Bool, s≠t → (s ^^ t)=true) _ _ ne
    exact ((R.unique_support b u _ _).mp yes).2.2.2 eq
end Run
end
end BarrierRoundTrip.Timing
#print axioms BarrierRoundTrip.Timing.Run.alarm_eq
#print axioms BarrierRoundTrip.Timing.Run.after
#print axioms BarrierRoundTrip.Timing.Run.exact
#print axioms BarrierRoundTrip.Timing.Run.unique_support
#print axioms BarrierRoundTrip.Timing.Run.forever
#print axioms BarrierRoundTrip.Timing.Run.synchronized
