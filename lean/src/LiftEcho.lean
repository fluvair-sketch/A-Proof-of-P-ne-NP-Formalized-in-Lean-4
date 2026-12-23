import LiftMargin

/-!
One two-state table with only its radius changed distinguishes
any two unequal words of the same length. Both words receive the
same suffix of zeros. Only the rightmost differing site matters.
-/
namespace Elevator.Echo
open Cone BinaryLaws Complexity PNP.TriangleSimulation
open scoped Classical

def op (x y : Fin 2) : Fin 2 := if x=y then 0 else 1
def seed (a : Fin 5) : Fin 2 := if a=1 then 1 else 0
def sensor : Probe := ⟨1,2,⟨op,seed⟩⟩
def start (x : W) := PNP.TriangleSimulation.initial seed x
def zeros (n : ℕ) := List.replicate n false

theorem dup : ∀ x y z : Fin 2, op (op x y) (op y z) = op x z := by decide
theorem left : ∀ x y z : Fin 2, x≠y → op x z≠op y z := by decide
theorem right : ∀ x y z : Fin 2, x≠y → op z x≠op z y := by decide

theorem jump (k n : ℕ) (x : Cone.Line) (i : ℤ) :
    run op x (n+2^k) i = op (run op x n i) (run op x n (i+↑(2^k:ℕ))) := by
  induction k generalizing n i with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_two,← Nat.add_assoc,ih,ih,ih _ (i+↑(2^k:ℕ))]
    rw [dup,Int.natCast_add,Int.add_assoc]

theorem together {x y : Cone.Line} (n : ℕ) (i : ℤ)
    (same : ∀ t : ℤ, i≤t → t ≤ i+n → x t=y t) :
    run op x n i=run op y n i := by
  induction n generalizing i with
  | zero => exact same _ le_rfl (by omega)
  | succ n ih =>
    rw [run,run,Cone.next,Cone.next,ih i (fun t a b => same t a (by omega)),
      ih (i+1) (fun t a b => same t (by omega) (by omega))]

theorem leader {x y : Cone.Line} (n : ℕ) (i : ℤ)
    (ne : x i≠y i) (same : ∀ t : ℤ, i < t → x t=y t) :
    run op x n i≠run op y n i := by
  induction n with
  | zero => exact ne
  | succ n ih =>
    rw [run,run,Cone.next,Cone.next,
      together (x:=x) (y:=y) n (i+1) (fun t a _ => same t (by omega))]
    exact left _ _ _ ih

theorem test {x y : W} {i R k : ℕ} (pos : 0 < i) (enough : i≤R)
    (clock : R+i=2^k) (diff : start x (i:ℤ)≠start y (i:ℤ))
    (tail : ∀ t : ℤ, (i:ℤ) < t → start x t=start y t) :
    apex op R (start x) ≠ apex op R (start y) := by
  let n := R-i
  have steps : 2*R=n+2^k := by unfold n;omega
  have blank : run op (start x) n (-(R:ℤ))=run op (start y) n (-(R:ℤ)) := by
    apply together
    intro t _ hi
    have neg : t<0 := by unfold n at hi;omega
    cases t with
    | negSucc _ => rfl
    | ofNat a => change (a:ℤ)<0 at neg;omega
  rw [apex_eq,apex_eq,steps,jump,jump,blank,show -(R:ℤ)+↑(2^k:ℕ)=(i:ℤ) by omega]
  exact right _ _ _ (leader n _ diff tail)

theorem latest {x y : W} (len : x.length=y.length) (ne : x≠y) :
    ∃ j : ℕ, j<x.length ∧ x[j]?≠y[j]? ∧ ∀ k, j < k → x[k]?=y[k]? := by
  have e : ∃ i : ℕ, x[i]?≠y[i]? := by
    by_contra! eq
    exact ne (List.ext_getElem? eq)
  obtain ⟨i,p⟩ := e
  have small {s : ℕ} (h : x[s]?≠y[s]?) : s<x.length := by
    by_contra! ge
    rw [List.getElem?_eq_none ge,List.getElem?_eq_none (len.symm.le.trans ge)] at h
    contradiction
  let P := fun i : ℕ => x[i]?≠y[i]?
  let j := Nat.findGreatest P x.length
  have hj : P j := Nat.findGreatest_spec (small p).le p
  refine ⟨j,small hj,hj,fun k lt => ?_⟩
  by_contra diff
  have h : k≤j := Nat.le_findGreatest (P:=P) (small diff).le diff
  omega

theorem align {n i : ℕ} (pos : 0 < i) (le : i≤n) :
    ∃ t k : ℕ, t<2*n+2 ∧ n+t+2+i=2^k := by
  let q := n+i+1
  let r := q.log2
  have h : 2^r≤q ∧ q<2^(r+1) := (Nat.log2_eq_iff (show q≠0 by unfold q;omega)).mp rfl
  rw [Nat.pow_succ] at h
  refine ⟨2^(r+1)-(n+2+i),r+1,?_⟩
  rw [Nat.pow_succ]
  unfold q at h
  omega

theorem detects {x y : W} {j : ℕ} (len : x.length=y.length) (small : j<x.length)
    (ne : x[j]?≠y[j]?) (same : ∀ r, j < r → x[r]?=y[r]?)
    (t : W) (k : ℕ) (power : x.length+t.length+2+(j+1)=2^k) :
    sensor.answer (x++t)≠sensor.answer (y++t) := by
  have a : start (x++t) ((j+1:ℕ):ℤ)≠start (y++t) ((j+1:ℕ):ℤ) := by
    have b : j<y.length := by omega
    change seed (symbolAt (x++t) (Int.ofNat (j+1)))≠seed (symbolAt (y++t) (Int.ofNat (j+1)))
    rw [symbolAt,symbolAt,List.getElem?_append_left small,List.getElem?_append_left b,
      List.getElem?_eq_getElem small,List.getElem?_eq_getElem b]
    rw [List.getElem?_eq_getElem small,List.getElem?_eq_getElem b] at ne
    cases ex : x[j] <;> cases ey : y[j] <;> simp [ex,ey,seed] at ne ⊢
  have b (p : ℤ) (gt : ((j+1:ℕ):ℤ) < p) : start (x++t) p=start (y++t) p := by
    cases p with
    | negSucc u => omega
    | ofNat u =>
      change ((j+1:ℕ):ℤ) < (u:ℤ) at gt
      cases u with
      | zero => omega
      | succ u =>
        have h : (x++t)[u]?=(y++t)[u]? := by
          by_cases l : u<x.length
          · rw [List.getElem?_append_left l,List.getElem?_append_left (by omega),same u (by omega)]
          · rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),len]
        rw [start,start,PNP.TriangleSimulation.initial,PNP.TriangleSimulation.initial,symbolAt,symbolAt,h]
  let R := x.length+t.length+2
  have e := test (R:=R) (i:=j+1) (by omega) (by unfold R;omega) power a b
  change (apex op (radius 1 (x++t)) (start (x++t))).val ≠
      (apex op (radius 1 (y++t)) (start (y++t))).val
  rw [radius,radius,Nat.pow_one,Nat.pow_one,List.length_append,List.length_append,← len]
  exact fun h => e (Fin.ext h)

theorem exact {x y : W} (len : x.length=y.length) (ne : x≠y) :
    ∃ n<2*x.length+2, ∀ t : W, t.length=n →
      sensor.answer (x++t)≠sensor.answer (y++t) := by
  obtain ⟨j,h,d,l⟩ := latest len ne
  obtain ⟨n,k,b,q⟩ := align (i:=j+1) (by omega) (show j+1≤x.length by omega)
  exact ⟨n,b,fun t e => detects len h d l t k (by rw [e,q])⟩

theorem separate {x y : W} (len : x.length=y.length) (ne : x≠y) :
    ∃ n<2*x.length+2, signature 2 (x++zeros n)≠signature 2 (y++zeros n) := by
  obtain ⟨n,b,h⟩ := exact len ne
  obtain ⟨pick,e⟩ := signature_component (show sensor∈inventory 2 from mem_inventory.mpr (by decide))
  refine ⟨n,b,fun z => h (zeros n) (List.length_replicate) ?_⟩
  exact (e _).symm.trans ((congrArg pick z).trans (e _))

end Elevator.Echo
#print axioms Elevator.Echo.jump
#print axioms Elevator.Echo.exact
#print axioms Elevator.Echo.separate
