import ClockOrder

/-! No negative detector is supplied. After the direct row is present
at time zero, a sound accumulating search discovers positive witnesses.
Use the PROVED unique-vacancy promise and count all other addresses.
This mathematical readout may require exponentially many address tests. -/
namespace BarrierRoundTrip.Timing
open Complexity
open Stars (W vertex live)
open Thread (Built ports allowed)
open scoped Classical
noncomputable section

structure Search (y : W) where
  yes : W → Signal
  empty : ∀ a, yes a 0=false
  grows : ∀ a, latched (yes a)
  correct : ∀ a, (∃ i, yes a i=true) ↔ live y a

namespace Search
variable {x y h : W} (S : Search y)

def done (x : W) (T : ℕ) := ∀ a ∈ ports x, live y a → S.yes a T=true
def pending (x : W) (T : ℕ) := (ports x).filter (fun a => S.yes a T=false)
def no (x a : W) (T : ℕ) := decide
  (a ∈ ports x ∧ ∀ c ∈ ports x, c≠a → S.yes c T=true)

theorem sound {a : W} {t : ℕ} (hit : S.yes a t=true) : live y a :=
  (S.correct _).mp ⟨_,hit⟩

theorem remains (u : Shores.hole y h) (t : ℕ) : S.yes h t=false := by
  cases e : S.yes h t
  · rfl
  · exact (u.2 (S.sound e)).elim

theorem reaches (x : W) : ∃ T, S.done x T := by
  have ready (a : W) : ∃ t, live y a → S.yes a t=true := by
    by_cases h : live y a
    · obtain ⟨i,e⟩ := (S.correct a).mpr h;exact ⟨_,fun _ => e⟩
    · exact ⟨0,fun e => (h e).elim⟩
  choose t reachesAt using ready
  exact ⟨(ports x).sup t,fun a p h => S.grows a (t a) _ (Finset.le_sup p) (reachesAt a h)⟩

theorem stays {i j : ℕ} (le : i≤j) (h : S.done x i) : S.done x j :=
  fun a p yes => S.grows a i j le (h a p yes)

theorem finish_positive (b : Built x y) (T : ℕ) (doneAt : S.done x T) : 0<T := by
  obtain ⟨h,u,_⟩ := Thread.unique b
  obtain ⟨v,l⟩ := Thread.partner b u
  have on := doneAt _ (allowed.mpr ((b.2.1 _).mp v)) l
  by_contra! le
  rw [Nat.eq_zero_of_le_zero le,S.empty] at on
  contradiction

/-- It is possible to point to a NO precisely at the last successful
positive arrival. The observer does not ask if a itself is empty. -/
theorem negative_at (b : Built x y) (a : W) (T : ℕ) :
    S.no x a T=true ↔ Shores.hole y a ∧ S.done x T := by
  obtain ⟨h,u,_⟩ := Thread.unique b
  have p := allowed.mpr ((b.2.1 _).mp u.1)
  rw [no,decide_eq_true_iff]
  constructor
  · rintro ⟨_,all⟩
    have e : h=a := Classical.byContradiction fun ne => u.2 (S.sound (all h p ne))
    subst a
    exact ⟨u,fun c q l => all c q fun same => u.2 (same ▸ l)⟩
  · rintro ⟨hole,ready⟩
    refine ⟨allowed.mpr ((b.2.1 _).mp hole.1),fun c q ne => ready _ q ?_⟩
    have v := (b.2.1 _).mpr (allowed.mp q)
    exact Classical.byContradiction fun miss => ne ((Thread.unique b).unique ⟨v,miss⟩ hole)

theorem singleton (b : Built x y) (u : Shores.hole y h) (T : ℕ) :
    S.pending x T={h} ↔ S.done x T := by
  have p := allowed.mpr ((b.2.1 _).mp u.1)
  constructor
  · intro e a q l
    cases v : S.yes a T
    · have mem : a ∈ S.pending x T := Finset.mem_filter.mpr ⟨q,v⟩
      rw [e,Finset.mem_singleton] at mem
      exact (u.2 (mem ▸ l)).elim
    · rfl
  · intro all
    ext a
    rw [pending,Finset.mem_filter,Finset.mem_singleton]
    constructor
    · rintro ⟨q,off⟩
      exact (Thread.singleton b u a).mp ⟨(b.2.1 _).mpr (allowed.mp q),
        fun l => Bool.false_ne_true (off.symm.trans (all a q l))⟩
    · rintro rfl;exact ⟨p,S.remains u T⟩

theorem count (b : Built x y) (T : ℕ) :
    (S.pending x T).card=1 ↔ S.done x T := by
  obtain ⟨h,u,_⟩ := Thread.unique b
  rw [← S.singleton b u T,Finset.card_eq_one]
  have mem : h ∈ S.pending x T :=
    Finset.mem_filter.mpr ⟨allowed.mpr ((b.2.1 _).mp u.1),S.remains u T⟩
  constructor
  · rintro ⟨a,p⟩
    rw [p,Finset.mem_singleton] at mem
    rw [mem,p]
  · exact fun p => ⟨_,p⟩

def run (b : Built x y) : Run y where
  direct a _ := decide (vertex y a)
  pos := S.yes
  neg := S.no x
  direct_mono _ _ _ _ p := p
  pos_mono := S.grows
  neg_mono a i j le h := by
    rw [S.negative_at b] at h ⊢
    exact ⟨h.1,S.stays le h.2⟩
  packet a := by simp
  positive := S.correct
  negative a := by
    simp_rw [S.negative_at b]
    exact ⟨fun ⟨_,h,_⟩ => h,fun e => (S.reaches x).imp (fun _ p => ⟨e,p⟩)⟩

theorem initial (b : Built x y) {a : W} (v : vertex y a) :
    (S.run b).raw a 0=true ∧ (S.run b).answered a 0=true := by
  have no : S.no x a 0=false := by
    cases e : S.no x a 0
    · rfl
    · exact (lt_irrefl _ (S.finish_positive b 0 ((S.negative_at b a 0).mp e).2)).elim
  simp [Run.raw,Run.answered,Run.full,mix,run,v,S.empty,no]

theorem blind (b : Built x y) {a : W} (v : vertex y a) :
    start ((S.run b).kernel a false)=some 0 ∧
    start ((S.run b).kernel a true)=some 0 ∧
    ∀ T, (S.run b).between a T=false := by
  have r := S.initial b v
  obtain ⟨f,g⟩ := (S.run b).outputs a
  have p := (first _ 0).mpr ⟨r.1,by simp⟩
  have q := (first _ 0).mpr ⟨r.2,by simp⟩
  rw [f,g]
  refine ⟨p,q,fun t => ?_⟩
  rw [Run.between,f,g,watch,watch,p,q,Bool.xor_self]

theorem exact (b : Built x y) (u : Shores.hole y h) (a : W) (T : ℕ) :
    (S.run b).defect a T=true ↔ a=h ∧ S.done x T := by
  rw [Run.unique_support _ b u]
  have d : (S.run b).direct h T=true := decide_eq_true u.1
  have distinct : start ((S.run b).direct h) ≠ start ((S.run b).neg h) := by
    have at0 : start ((S.run b).direct h)=some 0 :=
      (first _ _).mpr ⟨decide_eq_true u.1,by simp⟩
    intro e
    have n := ((first _ _).mp (e.symm.trans at0)).1
    exact (lt_irrefl _ (S.finish_positive b 0 ((S.negative_at b h 0).mp n).2)).elim
  have neg : (S.run b).neg h T=true ↔ S.done x T :=
    (S.negative_at b h T).trans (and_iff_right u)
  simp [d,distinct,neg]

/-- The last arrival over all positive fibres is measured by ONE
anomaly. Both the proper alarm and the proper stopwatch agree on it. -/
theorem one_probe (b : Built x y) (u : Shores.hole y h) (T : ℕ) :
    ((S.run b).before h T = true ↔ S.done x T) ∧
    (watch ((S.run b).finalGate h) T = true ↔ S.done x T) ∧
    ((S.run b).between h T=false) ∧
    ((S.run b).defect h T=true ↔ S.done x T) := by
  obtain ⟨r,_,c,_⟩ := (S.run b).positions h T
  have neg : (S.run b).neg h T=true ↔ S.done x T :=
    (S.negative_at b h T).trans (and_iff_right u)
  exact ⟨r ▸ neg,c ▸ neg,(S.blind b u.1).2.2 T,
    (S.exact b u _ _).trans (and_iff_right rfl)⟩

end Search
end
end BarrierRoundTrip.Timing
#print axioms BarrierRoundTrip.Timing.Search.reaches
#print axioms BarrierRoundTrip.Timing.Search.negative_at
#print axioms BarrierRoundTrip.Timing.Search.blind
#print axioms BarrierRoundTrip.Timing.Search.exact
#print axioms BarrierRoundTrip.Timing.Search.one_probe
