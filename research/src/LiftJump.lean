import LiftSwitch

/-!
The first useful common extension exists arbitrarily late, but
at a fixed public level. The boards are live at every cut. Both
the exact physical data and the post-selection hidden obligations
are kept on the same six inputs.
-/
namespace Elevator.Context
open Complexity LivePairs LiveFork FixedTests
open BalancedBlock (pack)
open scoped Classical
noncomputable section
variable {m : ℕ}

structure Jump (k h : ℕ) (X : World → Layout m) (j : Fin m) (b : Spec)
    (n : ℕ) (w : World) : Prop where
  later : h ≤ n
  bit : n < (pack (extra j b)).length
  geometry : ∀ i u v, EqualReturn.Physical
    (stage (X u) (pack (extra j b)) i) (stage (X v) (pack (extra j b)) i)
  alive : ∀ u, ∃ p : W, Follow.Ext (child (line X j u b) (b (serial u))) p ∧
    ∀ i, Follow.Ext (stage (X u) (pack (extra j b)) i) p
  exact_time : ∀ i, adapt (diary (signal k X (pack (extra j b))) i) ↔ n < i
  old_arc : flatAt (diary (signal k X (pack (extra j b))) n) w
  old_lock : locked (line X j)
    (blockOf (diary (signal k X (pack (extra j b))) n)
      (diary (signal k X (pack (extra j b))) n w))
  new_free : ∀ y, ¬locked (line X j) (blockOf (diary (signal k X (pack (extra j b))) (n+1)) y)
  difference :
    let t := pack (extra j b)
    ∃ u∈arc w, ∃ d : Bool,
      view k (stage (X u) t (n+1))=view k (stage (X w) t (n+1)) ∧
      view k (child (stage (X u) t (n+1)) d)≠view k (child (stage (X w) t (n+1)) d)

theorem make_jump {k h : ℕ} {X : World → Layout m} {j : Fin m} (a : Delayed k h j X)
    (b : Spec)
    (final : Function.Injective (fun w => view k (line X j w b))) :
    ∃ n w, Jump k h X j b n w := by
  let t := pack (extra j b)
  let R := signal k X t
  have dark (i : ℕ) (le : i≤h) (u v : World) : R i u=R i v :=
    a.history u v (t.take i) ((List.length_take_le _ _).trans le)
  have lit : Function.Injective (R t.length) := by
    intro u v eq
    change EqualReturn.exposed k (stage (X u) t t.length) =
      EqualReturn.exposed k (stage (X v) t t.length) at eq
    dsimp only [t] at eq
    rw [completion,completion] at eq
    exact final (congrArg Prod.fst eq)
  obtain ⟨n,l,p,time,w,old,new⟩ := crossing (r:=R) dark lit
  refine ⟨n,w,l,p,fun i u v => physical _ _ _ _,?_,time,old,?_,?_,
    witness_split p old new⟩
  · intro u
    obtain ⟨z,childOk,all⟩ := through (X u) j b
    rw [a.column] at childOk
    exact ⟨z,childOk,all⟩
  · exact (lock_iff a.real _).mpr ⟨w,(constant_arc _ _).mp old⟩
  · intro y bad
    have win := (by_report _).mp ((time (n+1)).mpr (by omega)) y
    exact (best _).mp ((arc_iff _).mpr ((lock_iff a.real _).mp bad)) win

theorem arbitrarily_late :
    ∃ k₀, ∀ k≥k₀, ∀ h N : ℕ, ∃ m≥N, ∃ j : Fin m, ∃ X : World → Layout m,
      Delayed k h j X ∧ ∀ b : Spec, ∃ n w, Jump k h X j b n w := by
  obtain ⟨k₀,p⟩ := recover
  refine ⟨k₀,fun k le h N => ?_⟩
  obtain ⟨m,size,j,X,a⟩ := delayed k h N
  refine ⟨m,size,j,X,a,fun b => make_jump a b ?_⟩
  intro u v eq
  have same : view k (finalQ (X u) j b) = view k (finalQ (X v) j b) := eq
  exact (a.column u).symm.trans
    ((p _ _ _ _ _ _ _ (LivePairs.lower le same)).trans (a.column v))

/-- No *one* finite public upgrade, picked before the suffix,
covers arbitrary common extensions, even with equal physical
prefixes and extensions shorter than the old assignment field. -/
def uniformRight (k : ℕ) :=
  ∃ l, ∀ q r : Query, EqualReturn.Physical q r → EqualReturn.exposed l q=EqualReturn.exposed l r →
    ∀ t : W, t.length≤q.2.length → view k (plus q t)=view k (plus r t)

theorem no_uniform_right : ∃ k₀, ∀ k≥k₀, ¬uniformRight k := by
  obtain ⟨k₀,p⟩ := recover
  refine ⟨k₀,fun k le => ?_⟩
  rintro ⟨l,law⟩
  obtain ⟨m,_,j,X,a⟩ := delayed l 0 1
  let u : World := (0,false)
  let v : World := (0,true)
  let t := pack (extra j orientation)
  have pre := a.history u v [] (by decide)
  simp only [plus,List.append_nil] at pre
  have same := law _ _ (a.geometry u v) pre t (a.suffix orientation).2.1
  have endAt (w : World) : plus (before (X w)) t=finalQ (X w) j orientation := by
    simp only [t,plus,before,finalQ,front,raw,pack,List.flatMap_append]
  rw [endAt,endAt] at same
  have eq := p _ _ _ _ _ _ _ (LivePairs.lower le same)
  rw [a.column,a.column] at eq
  exact Bool.false_ne_true (congrArg Prod.snd eq)

end
end Elevator.Context
#print axioms Elevator.Context.arbitrarily_late
#print axioms Elevator.Context.no_uniform_right
