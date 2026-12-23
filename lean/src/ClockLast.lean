import ClockSearch

/-! Transfer the time of a global last positive arrival to the unique
vacancy. There can be several last positives. No choice of a last
address is part of the search. -/
namespace BarrierRoundTrip.Timing.Search
open Complexity
open Stars (W vertex live edge)
open Thread (Built ports allowed)
open scoped Classical
noncomputable section

variable {x y h : W} (S : Search y)

def finish (x : W) : ℕ := Nat.find (S.reaches x)
def last (x a : W) := a ∈ ports x ∧ live y a ∧ start (S.yes a)=some (S.finish x)
def reject (a : W) (T : ℕ) := !S.yes a T

theorem by_finish (x : W) (T : ℕ) :
    S.done x T ↔ S.finish x ≤ T :=
  ⟨fun p => Nat.find_min' (S.reaches x) p,fun le => S.stays le (Nat.find_spec (S.reaches x))⟩

theorem completed (x : W) : S.done x (S.finish x) := Nat.find_spec (S.reaches x)

theorem wait_pos (b : Built x y) : 0 < S.finish x :=
  S.finish_positive b _ (S.completed x)

theorem latest (b : Built x y) : ∃ a, S.last x a := by
  have more := S.wait_pos b
  have tooSoon : ¬S.done x (S.finish x-1) := by rw [S.by_finish];omega
  unfold done at tooSoon
  push Not at tooSoon
  obtain ⟨a,p,l,late⟩ := tooSoon
  refine ⟨a,p,l,(first _ _).mpr ⟨S.completed x a p l,fun j lt => ?_⟩⟩
  cases e : S.yes a j
  · rfl
  · have on := S.grows a j (S.finish x-1) (by omega) e
    simp_all

theorem last_iff {a : W} (l : S.last x a) (T : ℕ) :
    S.yes a T=true ↔ S.finish x ≤ T := by
  rw [← same (S.grows _),watch,byTime,l.2.2,decide_eq_true_iff]
  simp

theorem late_witness {a : W} (l : S.last x a) (T : ℕ) (early : T < S.finish x) :
    S.yes a T=false :=
  (by cases e : S.yes a T
      · rfl
      · exact (Nat.not_le_of_lt early ((S.last_iff l T).mp e)).elim)

theorem marked_time (b : Built x y) (u : Shores.hole y h) :
    start ((S.run b).weave h) = some (S.finish x) ∧
    start ((S.run b).split h) = none ∧
    start ((S.run b).defect h) = some (S.finish x) := by
  have atTime (t : ℕ) : (S.run b).weave h t=true ↔ S.finish x ≤ t := by
    rw [Run.alarm_eq,← S.by_finish]
    exact (S.negative_at b _ _).trans (and_iff_right u)
  have initial (s : Signal) (ok : ∀ t, s t=true ↔ S.finish x ≤ t) :
      start s=some (S.finish x) := by
    apply (first _ _).mpr
    refine ⟨(ok _).mpr le_rfl,fun j lt => ?_⟩
    cases e : s j
    · rfl
    · exact (Nat.not_le_of_lt lt ((ok j).mp e)).elim
  refine ⟨initial _ atTime,(absent _).mpr (fun t => ?_),
    initial _ (fun t => (S.one_probe b u t).2.2.2.trans (S.by_finish _ _))⟩
  exact ((S.run b).positions h t).2.2.2.symm.trans ((S.blind b u.1).2.2 t)

theorem tied_to_last (b : Built x y) (u : Shores.hole y h) {a : W} (l : S.last x a) :
    a ≠ h ∧ (S.run b).defect h = S.yes a ∧
    (∀ i w, edge y a w → Plain.routed y a i i w) ∧
    start ((S.run b).weave h) = start (S.yes a) := by
  refine ⟨fun e => u.2 (e ▸ l.2.1),?_,fun i w p =>
    (Plain.literal b.1 _ _ _ _).mpr ⟨rfl,p⟩,(S.marked_time b u).1.trans l.2.2.symm⟩
  funext t
  apply Bool.eq_iff_iff.mpr
  exact (S.one_probe b u t).2.2.2.trans ((S.by_finish _ _).trans (S.last_iff l t).symm)

theorem accounting (b : Built x y) (T : ℕ) :
    Plain.price x y (fun a => S.reject a T) + 1 = 2*(S.pending x T).card := by
  obtain ⟨h,u,_⟩ := Thread.unique b
  have p := allowed.mpr ((b.2.1 _).mp u.1)
  have sub : Plain.discarded x y (fun a => S.reject a T) = (S.pending x T).erase h := by
    ext a
    simp only [Plain.discarded,Finset.mem_filter,reject,Bool.not_eq_true',
      pending,Finset.mem_erase]
    constructor
    · rintro ⟨v,no,l⟩;exact ⟨fun e => u.2 (e ▸ l),v,no⟩
    · rintro ⟨ne,v,no⟩
      exact ⟨v,no,Classical.byContradiction fun miss =>
        ne ((Thread.unique b).unique ⟨(b.2.1 _).mpr (allowed.mp v),miss⟩ u)⟩
  have mem : h ∈ S.pending x T := Finset.mem_filter.mpr ⟨p,S.remains u _⟩
  rw [Plain.amount b,sub,← Finset.card_erase_add_one mem]
  omega

theorem balance_at (b : Built x y) (u : Shores.hole y h) (T : ℕ) :
    (S.run b).defect h T=true ↔ Plain.price x y (fun a => S.reject a T)=1 := by
  rw [(S.one_probe b u T).2.2.2,← S.count b]
  have eq := S.accounting b T;omega

end
end BarrierRoundTrip.Timing.Search
#print axioms BarrierRoundTrip.Timing.Search.latest
#print axioms BarrierRoundTrip.Timing.Search.marked_time
#print axioms BarrierRoundTrip.Timing.Search.tied_to_last
#print axioms BarrierRoundTrip.Timing.Search.accounting
#print axioms BarrierRoundTrip.Timing.Search.balance_at
