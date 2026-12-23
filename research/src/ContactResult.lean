import ContactClock
import ContactLayout

/-! One and the same acquisition satisfies the spatial requirement
and the post-acquisition verification, even with the whole original
address, formula and selector going through the pressure operation.
This is an ordinary P machine on the resulting public input.
The production of its input is accounted for separately. -/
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

open Cache (machine Verified ahead memory loading atBit Cut clock)
def closure : Language := testingᶜ
theorem correct (d : Bool) (φ : CNF) (l : v.length=2) :
    (panel d φ v∈closure ↔ Elevator.Circuit.completeAt (Elevator.Screen.board d φ) v) ∧
    (panel d φ v∈closure ↔ Elevator.Screen.board d φ∈Elevator.Circuit.closed) := by
  have j := answer d φ v l
  exact ⟨j.2.2.2.1,(not_congr j.2.1).trans (Elevator.Screen.language _ _).symm⟩

theorem split (φ : CNF) (h : φ.Satisfiable) (l : v.length=2) :
    let x := panel false φ v
    let y := panel true φ v
    Cut x y 22 ∧ x[22]?=some true ∧ y[22]?=some false ∧ x∈closure ∧ y∉closure := by
  have k := tall false φ l
  have q := equal_length false true φ l
  have e : (panel false φ v)[22]?=some true := by rw [stamped _ _ l];simp
  have f : (panel true φ v)[22]?=some false := by rw [stamped _ _ l];simp [h]
  refine ⟨⟨?_,?_,?_,fun r => Bool.false_ne_true (Option.some.inj (f.symm.trans (r.symm.trans e)))⟩,
    e,f,(correct _ _ l).2.mpr ?_,fun p => ?_⟩
  · rw [panel,panel,word_size,word_size,q]
  · exact agree_prefix (i:=6) q (by omega) (fun _ g => other _ _ _ _ g.ne _)
  · rw [panel,word_size];omega
  · rw [Elevator.Screen.language];simp
  exact (Elevator.Screen.language _ _).mp ((correct _ _ l).2.mp p) ⟨rfl,h⟩

structure Joined {k : ℕ} (M : TM k) (T : ℕ → ℕ) (x y : W) (i : ℕ) : Prop where
  spatial : Cut x y i
  equal : ahead M x y i
  yes : Verified M T x i true
  no : Verified M T y i false
  justBefore : memory M (loading M x i)=memory M (loading M y i)
  justAfter : memory M (loading M x (i+1))≠memory M (loading M y (i+1))
  stable : ∀ t, i+2≤t → ∀ u v,
     (machine M).reachesIn t ((machine M).initCfg x) u →
     (machine M).reachesIn t ((machine M).initCfg y) v → atBit M u i≠atBit M v i

theorem paired {M : TM k} {T : ℕ → ℕ} (q : M.DecidesInTime closure T)
    (h : φ.Satisfiable) (l : v.length=2) :
    Joined M T (panel false φ v) (panel true φ v) 22 := by
  obtain ⟨c,r,s,a,b⟩ := split φ h l
  obtain ⟨e,p,t,u,w,f⟩ := Cache.trial M c q r s (iff_of_true rfl a)
    (iff_of_false Bool.false_ne_true b)
  exact ⟨c,e,p,t,u,w,f⟩

theorem crossing :
    ∃ k d : ℕ, ∃ M : TM k, ∃ T : ℕ → ℕ,
      M.DecidesInTime closure T ∧ BigO (clock T) (·^d) ∧
      (machine M).DecidesInTime closure (clock T) ∧ Cache.physical (machine M) ∧
      ∀ φ : CNF, ∀ v : W, v.length=2 →
       (∀ b, panel b φ v∈closure ↔ Elevator.Circuit.completeAt (Elevator.Screen.board b φ) v) ∧
       (φ.Satisfiable → Joined M T (panel false φ v) (panel true φ v) 22) ∧
       (¬φ.Satisfiable → panel false φ v=panel true φ v ∧ panel true φ v∈closure) := by
  have p : closure∈P := P_compl visible
  obtain ⟨k,n,M,T,q,b⟩ := Set.mem_iUnion.mp p
  obtain ⟨d,g⟩ := Cache.poly b
  refine ⟨n,d,M,T,q,g,Cache.decides _ q,Cache.schedule _,fun φ v l =>
    ⟨fun t => (correct t φ l).1,fun h => paired q h l,fun e =>
      ⟨(physical φ l).2.1.mpr e,(correct _ _ l).2.mpr ?_⟩⟩⟩
  rw [Elevator.Screen.language];simp [e]
end Sensor
end
end KnotRoundTrip.Next.Overall
