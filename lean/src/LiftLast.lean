import LiftSample

/-! A degree-one three-state probe. It returns the parity of the
number of zeros following the last one, even through an arbitrarily
long unmarked suffix. States 1 and 2 are the two parities, state 0
means no one has occurred. The two right blanks cancel. -/
namespace Elevator.Last
open PNP.TriangleSimulation
open LivePairs FixedTests Complexity
open scoped Classical

def flag (d : ℕ) : Fin 3 := if d%2=0 then 1 else 2
def op (a b : Fin 3) : Fin 3 :=
  if b=0 then (if a=1 then 2 else if a=2 then 1 else 0) else b
def seed (a : Fin 5) : Fin 3 := if a=1 then 1 else 0
def probe : Probe := ⟨1,3,⟨op,seed⟩⟩
theorem keep (x : Fin 3) (d : ℕ) : op x (flag d)=flag d := by
  unfold flag;split <;> rfl
theorem advance (d : ℕ) : op (flag d) 0=flag (d+1) := by
  unfold flag
  by_cases h : d%2=0
  · rw [ite_eq_left h,ite_eq_right (show (d+1)%2≠0 by omega)];rfl
  · rw [ite_eq_right h,ite_eq_left (show (d+1)%2=0 by omega)];rfl

theorem parity (s : ℕ) (r : Row (Fin 3) (1+s)) (j : ℕ) (hj : j≤s) (d : ℕ)
    (atJ : r ⟨j,by omega⟩=flag d)
    (after : ∀ i : Fin (1+s), j < i.val → r i=0) :
    shrink op 1 s r 0=flag (d+(s-j)) := by
  induction s generalizing j d with
  | zero =>
    have z : j=0 := by omega
    subst j
    exact atJ
  | succ s ih =>
    change shrink op 1 s (merge op r) 0=_
    by_cases le : j≤s
    · have t : merge op r ⟨j,by change j < 1+s;omega⟩=flag (d+1) := by
        change op (r ⟨j,by omega⟩) (r ⟨j+1,by omega⟩)=_
        rw [atJ,after ⟨j+1,by omega⟩ (by simp),advance]
      have z (i : Fin (1+s)) (gt : j < i.val) : merge op r i=0 := by
        rw [merge,after _ gt,after _ (show j < i.val+1 by omega)]
        rfl
      rw [ih _ j le (d+1) t z,show d+1+(s-j)=d+(s.succ-j) by omega]
    · have e : j=s+1 := by omega
      subst j
      have t : merge op r ⟨s,by change s < 1+s;omega⟩=flag d := by
        change op (r ⟨s,by omega⟩) (r ⟨s+1,by omega⟩)=_
        rw [atJ,keep]
      rw [ih _ s le_rfl d t (fun i h => by omega),Nat.sub_self,Nat.sub_self]

theorem zero_after (a : W) (n i : ℕ) (lt : a.length < i) :
    PNP.TriangleSimulation.initial seed (a++true::List.replicate n false) (Int.ofNat (i+1))=0 := by
  obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le (show a.length+1 ≤ i by omega)
  have e : i-a.length=k+1 := by omega
  rw [PNP.TriangleSimulation.initial,symbolAt,List.getElem?_append_right lt.le,e,List.getElem?_cons_succ,List.getElem?_replicate]
  by_cases h : k<n
  · rw [ite_eq_left h];rfl
  · rw [ite_eq_right h];rfl

theorem trailing (a : W) (n : ℕ) :
    probe.answer (a++true::List.replicate n false)=(flag n).val := by
  let x := a++true::List.replicate n false
  let R := radius 1 x
  let j := R+a.length+1
  let r := window (1+2*R) (PNP.TriangleSimulation.initial seed x) (-(R:ℤ))
  have len : R=a.length+n+3 := by simp [R,x,radius];omega
  have index : j≤2*R := by unfold j;omega
  have one : r ⟨j,by omega⟩=flag 0 := by
    change PNP.TriangleSimulation.initial seed x (-(R:ℤ)+↑j) = _
    rw [show -(R:ℤ)+↑j=((a.length+1 : ℕ) : ℤ) by unfold j;omega]
    change PNP.TriangleSimulation.initial seed x (Int.ofNat (a.length+1)) = _
    rw [PNP.TriangleSimulation.initial,symbolAt,show x=a++true::List.replicate n false from rfl,
      List.getElem?_append_right le_rfl,Nat.sub_self];rfl
  have tail (i : Fin (1+2*R)) (gt : j < i.val) : r i=0 := by
    let u := i.val-R-1
    have sm : a.length < u := by unfold u;unfold j at gt;omega
    change PNP.TriangleSimulation.initial seed x (-(R:ℤ)+↑i.val)=_
    rw [show -(R:ℤ)+↑i.val=((u+1 : ℕ) : ℤ) by unfold u;unfold j at gt;omega]
    exact zero_after a n u sm
  have value := parity (2*R) r j index 0 one tail
  have h : 0+(2*R-j)=n+2 := by unfold j;omega
  rw [h,show flag (n+2)=flag n by unfold flag;rw [Nat.add_mod_right]] at value
  exact congrArg Fin.val value

theorem end_tile (a : W) (m : ℕ) (b : Bool) :
    probe.answer (a++BalancedBlock.tile b++List.replicate (4*m) false)=
      if b then 1 else 2 := by
  cases b with
  | false =>
    have e : a++BalancedBlock.tile false++List.replicate (4*m) false =
        (a++[false,false])++true::List.replicate (4*m+1) false := by
      rw [List.append_assoc,List.append_assoc a];rfl
    rw [e,trailing,flag,ite_eq_right (show (4*m+1)%2≠0 by omega)];rfl
  | true =>
    have e : a++BalancedBlock.tile true++List.replicate (4*m) false =
        (a++[false])++true::List.replicate (4*m+2) false := by
      rw [List.append_assoc,List.append_assoc a];rfl
    rw [e,trailing,flag,ite_eq_left (show (4*m+2)%2=0 by omega)];rfl

end Elevator.Last
#print axioms Elevator.Last.parity
#print axioms Elevator.Last.trailing
#print axioms Elevator.Last.end_tile
