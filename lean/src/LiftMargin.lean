import LiftFour

/-! A level-two observation lemma for an entire common continuation
cone, not just an individual parent or its two immediate children. -/
namespace Elevator.Margin
open Complexity LivePairs LiveFork FixedTests BarrierRoundTrip
open scoped Classical

theorem hide {r R s j n : ℕ} (k : ℕ) (power : R=2^k)
    (room : 4*n+4 ≤ R) (sm : j+n+2≤R)
    (rate : r=R+n ∨ r=(R+n)^2) (atIndex : 2*s+j+1=r) :
    (s &&& r) ≠ s := by
  intro sub
  rcases rate with eq|eq
  · rw [eq,power] at sub
    have le := below (k:=k) (u:=n) (s:=s) (by omega) (by omega) sub
    omega
  · have a : 2*R*n+n^2+R < R^2 := by
      have p := Nat.mul_le_mul_left R room
      have v := Nat.mul_le_mul_left n (show n≤R by omega)
      rw [Nat.mul_add,Nat.mul_left_comm R 4,Nat.mul_comm R 4] at p
      rw [Nat.mul_comm n R] at v
      rw [sq,sq,Nat.mul_assoc 2 R n]
      omega
    have p : R^2=2^(k*2) := by rw [pow_mul,power]
    have sum : r=2^(k*2)+(2*R*n+n^2) := by rw [← p,eq];ring
    have small : 2*R*n+n^2<2^(k*2) := by omega
    rw [sum] at sub
    rw [Nat.mul_assoc 2 R n] at small a sum sub
    have le := below (k:=k*2) (s:=s) small (by omega) sub
    omega

theorem tail (x a b endcap t : W) (k : ℕ) (len : a.length=b.length)
    (power : (pair x (a++endcap)).length+2=2^k)
    (room : 4*t.length+4 ≤ 2^k) (margin : t.length≤endcap.length+1) :
    view 2 (x,(a++endcap)++t) = view 2 (x,(b++endcap)++t) := by
  have eq : (pair x a).length=(pair x b).length := by rw [pair_length,pair_length,len]
  have A : pair x ((a++endcap)++t)=pair x a++(endcap++t) := by
    simp only [pair,List.append_assoc]
  have B : pair x ((b++endcap)++t)=pair x b++(endcap++t) := by
    simp only [pair,List.append_assoc]
  have split : (pair x a).length+endcap.length+2=2^k := by
    rw [← power,pair_length,pair_length,List.length_append];omega
  apply MaskedCone.same _ _ _ (by simp only [A,B,List.length_append,eq])
  intro j _ diff r rate s atIndex
  rw [A,B] at diff
  have lt : j<(pair x a).length := by
    by_contra! ge
    rw [List.getElem?_append_right ge,List.getElem?_append_right (eq.symm.le.trans ge),eq] at diff
    contradiction
  have scale : (pair x ((a++endcap)++t)).length+2=2^k+t.length := by
    rw [A,List.length_append,List.length_append];omega
  rw [scale] at rate
  exact hide k rfl room (by omega) rate atIndex

theorem cone (x a b endcap : W) (k h : ℕ) (len : a.length=b.length)
    (power : (pair x (a++endcap)).length+2=2^k)
    (room : 4*(h+1)+4 ≤ 2^k) (margin : h≤endcap.length) :
    Elevator.Context.past 2 h (x,a++endcap) (x,b++endcap) := by
  intro t short
  refine Prod.ext (tail x a b endcap t k len power (by omega) (by omega)) (funext fun d => ?_)
  have use := tail x a b endcap (t++[d]) k len power
    (by rw [List.length_append];simp only [List.length_cons,List.length_nil];omega)
    (by rw [List.length_append];simp only [List.length_cons,List.length_nil];omega)
  rw [← List.append_assoc (a++endcap),← List.append_assoc (b++endcap)] at use
  exact use
end Elevator.Margin
#print axioms Elevator.Margin.hide
#print axioms Elevator.Margin.cone
