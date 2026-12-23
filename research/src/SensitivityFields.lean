import SensitivityRows
import SensitivityLength
import SingleDistanceWidth

/-! All counted coordinates fit in the original witness. The
active source coordinates lie strictly before the split variables,
and the even and odd split windows are disjoint. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Overall.Cap (stamp)
open Fibre (Slot peak ok)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R : Bits → Bits}

open Overall.Expand (family start)
open Edit (occurs)
theorem witness (h : φ.Is3CNF) (p : i<φ.length) (n : ℕ) :
    occurs (CNF.to3Aux n (family φ)).1 (n+2*i+1) := by
  induction φ generalizing n i with
  | nil => simp at p
  | cons c l ih =>
    obtain ⟨e,v⟩ := CNF.is3CNF_cons.mp h
    obtain ⟨x,y,w,rfl⟩ := List.length_eq_three.mp e
    change occurs (CNF.to3Aux n (Overall.Expand.guard [x,y,w] :: family l)).1 _
    rw [CNF.to3Aux,Overall.Expand.clause]
    cases i with
    | zero =>
      let b := [Lit.negVar (n+1),w.mapVar (·+6),Overall.Expand.right]
      exact ⟨b,List.mem_append_left _ (by simp [b]),Lit.negVar (n+1),by simp [b],rfl⟩
    | succ i =>
      have k : (Overall.Expand.guard [x,y,w]).tseitinFreshCount=2 := rfl
      rw [k,show n+2*(i+1)+1=n+2+2*i+1 by omega]
      exact Edit.right (ih v (by simpa using p) _)

theorem base (n : ℕ) : Fibre.base (page n) = origin n := by
  rw [Fibre.base,task];rfl
theorem xloc (n j : ℕ) : X n j=j+10+N n := rfl
theorem floc (n j : ℕ) : F n j = origin n+2*j+4+N n := aux_offset _ _
theorem gloc (n j : ℕ) : G n j = origin n+2*j+1+4+N n := by
  rw [G,Fibre.Top.addr,base];rfl
theorem later (p : 0<n) (h : i≤2*n) : X n i<F n j := by
  rw [xloc,floc];have := large p;omega
theorem high (l : i<6*n) : G n i<size (page n) := by
  have t := witness (i:=i) (typed n) (by rw [order];exact l) (origin n)
  have a : occurs (Overall.Expand.core (Overall.Expand.challenge (page n))) (origin n+2*i+1) := by
    rw [task];exact t
  have c : occurs (piece (page n)) (origin n+2*i+1+4) := Edit.right (Edit.shift a 4)
  have v : occurs (formula (page n)) (origin n+2*i+1+4+N n) :=
    Edit.right (Edit.shift c _)
  obtain ⟨s,h,b,w,e⟩ := v
  rw [gloc,←e]
  exact Nat.lt_succ_of_le (((Clause.var_le_maxVar w).trans
    (CNF.clause_maxVar_le_maxVar h)).trans (CNF.maxVar_le_encode_length _))
theorem early (l : i<6*n) : F n i<size (page n) := by
  have := high l
  rw [gloc] at this
  rw [floc];omega
theorem data_size (e : 0<n) (l : i≤2*n) : X n i<size (page n) :=
  lt_trans (later e (j:=0) l) (early (by omega))

def B (n : ℕ) := 6+N n
def A (n : ℕ) := 7+N n
theorem order_at (e : 0<n) :
    N n<B n ∧ B n<A n ∧ A n<X n 0 ∧ X n (2*n)<F n 0 ∧
      F n (6*n-1)<size (page n) := by
  refine ⟨?_,?_,?_,later e le_rfl,early (by omega)⟩ <;> simp [A,B,xloc]

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
