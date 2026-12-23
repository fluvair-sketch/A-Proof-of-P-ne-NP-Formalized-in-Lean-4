import LiftHorizon

/-!
Suppose the parent radius R is a power of two and the last
difference has exactly e common trailing bits, with 4(e+2) ≤ R.
All continuations of length ≤ e+1 keep the level-two view.
Every continuation of length e+2 breaks it by the same XOR probe.
Consequently the exact threshold for parent-plus-children is e.
-/
namespace Elevator.Echo
open Complexity LivePairs LiveFork FixedTests PNP.TriangleSimulation
open Elevator.Context (plus past child_word)
open scoped Classical

theorem alarm {x a b tail : W} {u v : Bool} {k : ℕ}
    (len : a.length=b.length) (ne : u≠v)
    (power : (pair x ((a++[u])++tail)).length+2=2^k)
    (t : W) (time : t.length=tail.length+2) :
    sensor.answer (pair x ((a++[u])++tail) ++ t) ≠
      sensor.answer (pair x ((b++[v])++tail) ++ t) := by
  let j := (pair x a).length
  have le : (pair x b).length=j := by unfold j;rw [pair_length,pair_length,len]
  have A : pair x ((a++[u])++tail)=pair x a ++ (u::tail) := by simp [pair]
  have B : pair x ((b++[v])++tail)=pair x b ++ (v::tail) := by simp [pair]
  have same : (pair x ((a++[u])++tail)).length=(pair x ((b++[v])++tail)).length := by
    simp only [A,B,List.length_append,List.length_cons,le,j]
  have old : j+(tail.length+1)+2=2^k := by
    rw [A,List.length_append,List.length_cons] at power
    exact power
  refine detects (j:=j) same ?_ ?_ ?_ t (k+1) ?_
  · rw [A,List.length_append,List.length_cons]
    unfold j;omega
  · rw [A,B,List.getElem?_append_right (le_refl _),List.getElem?_append_right le.le,le]
    change (u::tail)[j-j]?≠(v::tail)[j-j]?
    rw [Nat.sub_self,List.getElem?_cons_zero,List.getElem?_cons_zero]
    exact fun eq => ne (Option.some.inj eq)
  · intro r h
    rw [A,B,List.getElem?_append_right (by unfold j at h;omega),List.getElem?_append_right (by omega),le]
    change (u::tail)[r-j]?=(v::tail)[r-j]?
    obtain ⟨i,e⟩ := Nat.exists_eq_succ_of_ne_zero (show r-j≠0 by omega)
    rw [e,List.getElem?_cons_succ,List.getElem?_cons_succ]
  · rw [A,List.length_append,List.length_cons,Nat.pow_succ]
    change j+(tail.length+1)+t.length+2+(j+1)=_
    omega

theorem stop {x a b tail : W} {u v : Bool} {k : ℕ}
    (len : a.length=b.length) (ne : u≠v)
    (power : (pair x ((a++[u])++tail)).length+2=2^k)
    (room : 4*(tail.length+2) ≤ 2^k) (h : ℕ) :
    past 2 h (x,(a++[u])++tail) (x,(b++[v])++tail) ↔ h≤tail.length := by
  constructor
  · intro hist
    by_contra! late
    let t := zeros (tail.length+1)
    have sz : t.length=tail.length+1 := List.length_replicate
    have a1 := hist t (by omega)
    have e : view 2 (child (plus (x,(a++[u])++tail) t) false) =
        view 2 (child (plus (x,(b++[v])++tail) t) false) :=
      congrFun (congrArg Prod.snd a1) false
    have eq : signature 2 (packed (child (plus (x,(a++[u])++tail) t) false)) =
        signature 2 (packed (child (plus (x,(b++[v])++tail) t) false)) := e
    rw [child_word,child_word] at eq
    obtain ⟨pick,z⟩ := signature_component (show sensor∈inventory 2 from mem_inventory.mpr (by decide))
    apply alarm len ne power (t++[false])
      (by rw [List.length_append,sz];rfl)
    exact (z _).symm.trans ((congrArg pick eq).trans (z _))
  · intro early
    exact Margin.cone _ _ _ _ k h (by simp [len]) power (by omega) early

end Elevator.Echo
#print axioms Elevator.Echo.alarm
#print axioms Elevator.Echo.stop
