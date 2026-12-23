import LiftDelayed
import LiftReread

/-! A single common bit can change the optimal guaranteed outcome
even with *all* earlier observations retained. At the transition the
new parent reports on the old path are still identical. What splits
must occur in a child report of that new parent. -/
namespace Elevator.Context
open Complexity LivePairs LiveFork FixedTests
open BalancedBlock (pack)
open scoped Classical
noncomputable section
variable {Y : Type}

def diary (r : ℕ → World → Y) (n : ℕ) (w : World) := fun i => r (min i n) w

theorem past_iff (r : ℕ → World → Y) (n : ℕ) (w : World) :
    flatAt (diary r n) w ↔ ∀ i≤n, flatAt (r i) w := by
  constructor
  · rintro ⟨a,b,c⟩ i le
    exact ⟨by simpa only [diary,min_eq_left le] using congrFun a i,
      by simpa only [diary,min_eq_left le] using congrFun b i,
      by simpa only [diary,min_eq_left le] using congrFun c i⟩
  · intro h
    exact ⟨funext fun i => (h _ (min_le_right i n)).1,
      funext fun i => (h _ (min_le_right i n)).2.1,
      funext fun i => (h _ (min_le_right i n)).2.2⟩

theorem persist {r : ℕ → World → Y} {a b : ℕ} (le : a≤b)
    (h : adapt (diary r a)) : adapt (diary r b) := by
  by_contra bad
  obtain ⟨w,p⟩ := (strategy _).mp bad
  exact (strategy _).mpr ⟨w,(past_iff _ _ _).mpr
    (fun i l => (past_iff _ _ _).mp p i (le_trans l le))⟩ h

theorem crossing {r : ℕ → World → Y} {h L : ℕ}
    (dark : ∀ i≤h, ∀ u v, r i u=r i v) (light : Function.Injective (r L)) :
    ∃ n, h ≤ n ∧ n < L ∧ (∀ i, adapt (diary r i) ↔ n < i) ∧
      ∃ w, flatAt (diary r n) w ∧ ¬flatAt (r (n+1)) w := by
  have start : ¬adapt (diary r h) := by
    apply (strategy _).mpr
    refine ⟨(0,false),(past_iff _ _ _).mpr ?_⟩
    intro i le
    exact ⟨dark i le _ _,dark i le _ _,dark i le _ _⟩
  have stop : adapt (diary r L) := by
    by_contra bad
    obtain ⟨w,p⟩ := (strategy _).mp bad
    have e := light ((past_iff _ _ _).mp p L le_rfl).1
    exact (by decide : ∀ a : World, a≠turn a) _ e
  have found : ∃ i, adapt (diary r i) := ⟨L,stop⟩
  let f := Nat.find found
  have all (i : ℕ) : adapt (diary r i) ↔ f ≤ i :=
    ⟨fun p => Nat.find_min' found p,fun le => persist le (Nat.find_spec found)⟩
  have lt := lt_of_not_ge (mt (all h).mpr start)
  have bound := (all L).mp stop
  let n := f-1
  have e : ∀ i, adapt (diary r i) ↔ n < i := fun i => (all i).trans (by unfold n;omega)
  obtain ⟨w,p⟩ := (strategy _).mp (mt (e n).mp (lt_irrefl _))
  refine ⟨n,by unfold n;omega,by unfold n;omega,e,w,p,?_⟩
  intro extra
  apply (strategy _).mpr _ ((e (n+1)).mpr (by omega))
  refine ⟨w,(past_iff _ _ _).mpr (fun i hi => ?_)⟩
  by_cases eq : i=n+1
  · rw [eq];exact extra
  · exact (past_iff _ _ _).mp p i (by omega)

variable {m : ℕ}
def stage (x : Layout m) (t : W) (i : ℕ) := plus (before x) (t.take i)
def signal (k : ℕ) (X : World → Layout m) (t : W) (i : ℕ) (w : World) :=
  EqualReturn.exposed k (stage (X w) t i)

theorem forward (x : Layout m) (t : W) (n : ℕ) (l : n<t.length) :
    stage x t (n+1)=child (stage x t n) t[n] := by
  simp only [stage,plus,List.take_add_one,List.getElem?_eq_getElem l]
  exact Prod.ext rfl (List.append_assoc _ _ _).symm

theorem physical (x z : Layout m) (t : W) (n : ℕ) :
    EqualReturn.Physical (stage x t n) (stage z t n) := by
  have same : (faces x).length=(faces z).length := by simp only [faces,List.length_ofFn]
  have p (u : Layout m) : (stage u t n).2 = [] ++ pack (faces u) ++ t.take n := rfl
  refine Prod.ext rfl (Prod.ext ?_ (funext fun b => ?_))
  · exact EqualCode.framed same [] (t.take n)
  · change EqualReturn.stats ((stage x t n).2++[b])=EqualReturn.stats ((stage z t n).2++[b])
    rw [p,p,List.append_assoc ([] ++ pack (faces x)),List.append_assoc ([] ++ pack (faces z))]
    exact EqualCode.framed same [] _

theorem completion (x : Layout m) (j : Fin m) (b : Spec) :
    stage x (pack (extra j b)) (pack (extra j b)).length=finalQ x j b := by
  simp only [stage,plus,before,List.take_length,finalQ,front,raw,pack,List.flatMap_append]

theorem through (x : Layout m) (j : Fin m) (b : Spec) :
    ∃ w : W, Follow.Ext (child (finalQ x j b) (b (serial (x j)))) w ∧
      ∀ n, Follow.Ext (stage x (pack (extra j b)) n) w := by
  obtain ⟨w,p⟩ := ((forced x j b).2 _).mpr rfl
  refine ⟨w,p,fun n => ⟨p.1,?_⟩⟩
  have full : (finalQ x j b).2 <+: w := (List.prefix_append _ _).trans p.2
  apply List.IsPrefix.trans _ full
  have e := congrArg Prod.snd (completion x j b)
  rw [← e]
  simp only [stage,plus,List.take_length]
  exact ⟨(pack (extra j b)).drop n,by rw [List.append_assoc,List.take_append_drop]⟩

theorem witness_split {k : ℕ} {X : World → Layout m} {t : W} {n : ℕ} {w : World}
    (l : n<t.length) (beforeEq : flatAt (diary (signal k X t) n) w)
    (now : ¬flatAt (signal k X t (n+1)) w) :
    ∃ u∈arc w, ∃ d : Bool,
      view k (stage (X u) t (n+1))=view k (stage (X w) t (n+1)) ∧
      view k (child (stage (X u) t (n+1)) d)≠view k (child (stage (X w) t (n+1)) d) := by
  have atN := (past_iff _ _ _).mp beforeEq n le_rfl
  have sub := (constant_arc _ _).mp atN
  by_contra! all
  apply now
  apply (constant_arc _ _).mpr
  intro u hu
  have eq : signal k X t n u=signal k X t n w := sub hu
  have parent : view k (stage (X u) t (n+1))=view k (stage (X w) t (n+1)) := by
    rw [forward _ _ _ l,forward _ _ _ l]
    exact congrFun (congrArg Prod.snd eq) t[n]
  exact Prod.ext parent (funext fun d => all u hu d parent)

end
end Elevator.Context
#print axioms Elevator.Context.crossing
#print axioms Elevator.Context.physical
#print axioms Elevator.Context.through
#print axioms Elevator.Context.witness_split
