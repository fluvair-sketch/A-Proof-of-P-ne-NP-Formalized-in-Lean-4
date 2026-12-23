import WholeSensor

/-! For the original eight changed cells, the real pre-expansion
has a monotone selector at variable 6. Splitting long clauses never
introduces its negation. Turning it on preserves every other bit
of an actual full satisfying assignment. -/
namespace KnotRoundTrip.Next.Overall
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Elevator.Middle (board jobs col asks)
open scoped Classical
noncomputable section
variable {x y z w v : W} {i j k n : ℕ} {a : TotalAssignment} {d b : Bool}

namespace Sensor

open Elevator.Middle (clause)
variable {φ : CNF}

def positive (c : Clause) := ∀ l∈c, Lit.var l=6 → l.sign=true
def monotone (φ : CNF) := ∀ c∈φ, positive c
def raise (a : TotalAssignment) := Function.update a 6 true

theorem clause_small {c : Clause} (h : positive c) (l : 6<n) :
    monotone (c.to3CNF n) := by
  induction n, c using Clause.to3CNF.induct with
  | case1 n =>
    intro D t
    simp only [Clause.to3CNF,List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl <;> simp [positive,Lit.negVar,Lit.pos,l.ne']
  | case2 n x =>
    simpa [monotone,positive,Clause.to3CNF] using h
  | case3 n x y =>
    simpa [monotone,positive,Clause.to3CNF] using h
  | case4 n x y z =>
    simpa [monotone,Clause.to3CNF] using h
  | case5 n x y z v r ih =>
    intro D t
    rw [Clause.to3CNF] at t
    rcases List.mem_cons.mp t with rfl|t
    · intro w p
      rcases List.mem_cons.mp p with rfl|p
      · exact h _ List.mem_cons_self
      rcases List.mem_cons.mp p with rfl|p
      · exact h _ (List.mem_cons_of_mem _ List.mem_cons_self)
      rw [List.mem_singleton.mp p];exact fun _ => rfl
    have g : positive (Lit.negVar n::z::v::r) := by
      intro w p
      rcases List.mem_cons.mp p with rfl|q
      · exact fun k => (l.ne' k).elim
      exact h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ q))
    exact ih g (Nat.lt_succ_of_lt l) D t

theorem generated (p : monotone φ) (h : 6<n) : monotone (CNF.to3Aux n φ).1 := by
  induction φ generalizing n with
  | nil => simp [CNF.to3Aux,monotone]
  | cons c r ih =>
    intro t k
    rw [CNF.to3Aux] at k
    rcases List.mem_append.mp k with s|s
    · exact clause_small (p _ List.mem_cons_self) h _ s
    exact ih (fun _ f => p _ (List.mem_cons_of_mem _ f)) (h.trans_le (Nat.le_add_right _ _)) _ s
theorem original (φ : CNF) : monotone (Pinned.gated φ) := by
  intro c h
  rcases List.mem_append.mp h with s|s
  · simp only [Pinned.units,List.mem_cons,List.not_mem_nil,or_false] at s
    rcases s with rfl|rfl|rfl <;> simp [positive,Lift.unitClause,Lit.negVar]
  rcases List.mem_append.mp s with w|w
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp w
    intro l p
    rcases List.mem_cons.mp p with rfl|p
    · exact fun _ => rfl
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp p
    simp [Lit.mapVar]
  rw [List.mem_singleton.mp w];simp [positive,Pinned.guardLit,Pinned.tail,Lit.pos,Lit.negVar]

theorem safer (h : CNF.evalTotal a φ=true) (m : monotone φ) :
    CNF.evalTotal (raise a) φ=true := by
  apply List.all_eq_true.mpr
  intro c t
  have g : Clause.evalTotal a c=true := List.all_eq_true.mp h c t
  obtain ⟨l,y,u⟩ := List.any_eq_true.mp g
  refine List.any_eq_true.mpr ⟨l,y,?_⟩
  by_cases e : l.var=6
  · simp [Lit.evalTotal,m _ t _ y e,e,raise]
  simpa only [Lit.evalTotal,raise,Function.update_of_ne e] using u

theorem permitted (b : Bool) (h : CNF.evalTotal a (form d φ v)=true) :
    CNF.evalTotal (raise a) (form b φ v)=true := by
  have r : CNF.evalTotal (raise a) (form d φ v)=true := by
    rw [form,Pinned.eval_append,Bool.and_eq_true,Static.eval,eval] at h ⊢
    have t := Pinned.counter_ge (Elevator.Screen.source d φ)
    exact ⟨safer h.1 (generated (original _) (by omega)),by
      simpa [raise] using h.2⟩
  have same : CNF.evalTotal (raise a) (Elevator.Screen.front d)=
      CNF.evalTotal (raise a) (Elevator.Screen.front b) := by
    simp [Elevator.Screen.front,CNF.evalTotal,Clause.evalTotal,
      Lit.evalTotal,Lit.pos,raise]
  rw [form,Elevator.Screen.fixed,Pinned.eval_append,Pinned.eval_append,same] at r
  rw [form,Elevator.Screen.fixed,Pinned.eval_append,Pinned.eval_append]
  exact r

theorem other (d b : Bool) (φ : CNF) (v : W) (h : i≠6) (e : Bool) :
    supported (raw d φ v) i e ↔ supported (raw b φ v) i e := by
  rw [raw,raw,semantic (typed _ _ _),semantic (typed _ _ _)]
  exact ⟨fun ⟨a,k,u⟩ => ⟨_,permitted b k,(Function.update_of_ne h _ _).trans u⟩,
    fun ⟨a,k,u⟩ => ⟨_,permitted d k,(Function.update_of_ne h _ _).trans u⟩⟩
end Sensor
end
end KnotRoundTrip.Next.Overall
