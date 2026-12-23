import LiftSeam

/-!
The physically blind problem is distinct from the SAT input problem.
Before opening at floor four, moves at lower floors can be folded into
the chosen final car. After opening we keep all already observed labels.
For the three-rider timing convention, information is shared at floor one.
-/
namespace Elevator.Travel
open scoped Classical
noncomputable section
variable {I : Type}

def seen (send : I → Door) (w : World) (i : I) := room w (send i)
def atLeastOne (send : I → Door) := ∀ w, ∃ i, seen send w i=0
def know (send : I → Door) := ∃ f : (I → Venue) → Door, ∀ w, f (seen send w)=w.1

theorem first_hit (a : I → Door) : atLeastOne a ↔ Function.Surjective a := by
  constructor
  · intro h d
    obtain ⟨i,p⟩ := h (d,false)
    exact ⟨i,(hall _ _).mp p⟩
  · intro h w
    obtain ⟨i,p⟩ := h w.1
    exact ⟨i,(hall _ _).mpr p⟩

theorem two_labels : ∀ (a b : Door) (u v : World), a≠b → room u a=room v a →
    room u b=room v b → u=v := by decide

theorem blind (d : Door) : ¬∃ f : Venue → Door, ∀ w, f (room w d)=w.1 := by
  rintro ⟨f,h⟩
  exact hard_all ⟨d,f,fun w _ => Or.inr (h w)⟩

theorem pooled [Nonempty I] (a : I → Door) :
    know a ↔ ∃ i j, a i≠a j := by
  constructor
  · rintro ⟨f,h⟩
    by_contra! same
    let i : I := Classical.arbitrary I
    apply blind (a i)
    refine ⟨fun v => f (fun _ => v),fun w => ?_⟩
    have eq : (fun _ : I => room w (a i))=seen a w :=
      funext fun j => congrArg (room w) (same i j)
    exact (congrArg f eq).trans (h w)
  · rintro ⟨i,j,ne⟩
    have choice (b : I → Venue) : ∃ d : Door, ∀ w, seen a w=b → d=w.1 := by
      by_cases ok : ∃ w, seen a w=b
      · obtain ⟨u,rfl⟩ := ok
        refine ⟨u.1,fun w e => ?_⟩
        exact congrArg Prod.fst (two_labels _ _ _ _ ne (congrFun e.symm i) (congrFun e.symm j))
      · exact ⟨0,fun w e => (ok ⟨w,e⟩).elim⟩
    choose d law using choice
    exact ⟨d,fun w => law _ _ rfl⟩

theorem pooled_in_three : ∃ a : Door → Door, atLeastOne a ∧ know a ∧
    ∀ i, ¬∃ f : Venue → Door, ∀ w, f (seen a w i)=w.1 :=
  ⟨id,(first_hit _).mpr Function.surjective_id,(pooled _).mpr ⟨0,1,by decide⟩,
    fun i => blind i⟩

def empty (send : Door → Door) := Finset.univ.filter fun d => ∀ i, send i≠d
theorem two_empty {w : World} {send : Door → Door} (atHall : ∀ i, seen send w i=0) :
    send=(fun _ => w.1) ∧ (empty send).card=2 := by
  have e : send=(fun _ => w.1) := funext fun i => (hall w (send i)).mp (atHall i)
  refine ⟨e,?_⟩
  rw [e]
  exact (by decide : ∀ d : Door, (empty (fun _ => d)).card=2) _

structure Solo where
  first : Door
  second : Venue → Door
  third : Venue → Venue → Door
  transfer₁ : Venue → ℕ
  transfer₂ : Venue → Venue → ℕ

def safe (r : ℕ) (p : Solo) :=
  (∀ v, 1≤p.transfer₁ v ∧ p.transfer₁ v≤r) ∧
  (∀ u v, 1≤p.transfer₂ u v ∧ p.transfer₂ u v≤r) ∧
  ∀ w : World, let u := room w p.first
               let v := room w (p.second u)
               p.first=w.1 ∨ p.second u=w.1 ∨ p.third u v=w.1

def elapsed (p : Solo) (w : World) : ℕ :=
  let u := room w p.first
  let v := room w (p.second u)
  3 + if p.first=w.1 then 0 else
    2*(4-p.transfer₁ u) + if p.second u=w.1 then 0 else 2*(4-p.transfer₂ u v)

theorem solo (r : ℕ) (hr : 1≤r) (cap : r≤3) :
    (∃ p, safe r p ∧ ∀ w, elapsed p w≤3+4*(4-r)) ∧
    (∀ p, safe r p → ∃ w, 3+4*(4-r)≤elapsed p w) := by
  constructor
  · let route : Solo := ⟨0,fun _ => 1,fun _ _ => 2,fun _ => r,fun _ _ => r⟩
    refine ⟨route,⟨fun _ => ⟨hr,le_rfl⟩,fun _ _ => ⟨hr,le_rfl⟩,fun w => ?_⟩,fun w => ?_⟩
    · exact (by decide : ∀ d : Door, 0=d ∨ 1=d ∨ 2=d) w.1
    · dsimp only [elapsed,route]
      split_ifs <;> omega
  · intro p ok
    have no : ¬∀ w : World, p.first=w.1 ∨ p.second (room w p.first)=w.1 :=
      fun h => hard_all ⟨p.first,p.second,fun w _ => h w⟩
    push Not at no
    obtain ⟨w,h,t⟩ := no
    let u := room w p.first
    let v := room w (p.second u)
    have a := (ok.1 u).2
    have b := (ok.2.1 u v).2
    refine ⟨w,?_⟩
    simp only [elapsed,ite_eq_right h,ite_eq_right t]
    dsimp only [v,u] at a b
    omega

/-- One vertical leg takes three floor intervals. A non-unanimous
first ride triggers mandatory regrouping at floor one, as specified. -/
def togetherTime (a : Door → Door) (w : World) : ℕ :=
  if ∀ i, seen a w i=0 then 3 else 3+3+3

theorem team :
    (∃ a : Door → Door, atLeastOne a ∧
      ∃ f : (Door → Venue) → Door, ∀ w,
        let g : Door → Door := fun _ => f (seen a w)
        togetherTime a w=9 ∧ (∀ i, seen g w i=0) ∧ (empty g).card=2) ∧
    (∀ a : Door → Door, ∃ w, togetherTime a w=9) := by
  constructor
  · obtain ⟨a,hit,⟨f,ok⟩,_⟩ := pooled_in_three
    refine ⟨a,hit,f,fun w => ?_⟩
    let g : Door → Door := fun _ => f (seen a w)
    have all : ∀ i, seen g w i=0 := fun _ => (hall _ _).mpr (ok w)
    refine ⟨?_,all,(two_empty all).2⟩
    have other : w.1+1≠w.1 := (by decide : ∀ d : Door, d+1≠d) _
    obtain ⟨i,e⟩ := (first_hit _).mp hit (w.1+1)
    have no : ¬∀ k, seen a w k=0 := fun h => other (e.symm.trans ((hall _ _).mp (h i)))
    rw [togetherTime,ite_eq_right no]
  · intro a
    let w : World := (a 0+1,false)
    have no : ¬∀ k, seen a w k=0 := fun h =>
      (by decide : ∀ d : Door, d≠d+1) (a 0) ((hall _ _).mp (h 0))
    exact ⟨w,by rw [togetherTime,ite_eq_right no]⟩

end
end Elevator.Travel
#print axioms Elevator.Travel.pooled
#print axioms Elevator.Travel.solo
#print axioms Elevator.Travel.team
