import SensitivityExact
import SensitivityUniform

/-! A completely explicit edge on which the attaining program
has its worst-case jump. All other retractions must pay this much
on some edge, even if they put the jump in a different place. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Overall.Cap (stamp)
open Fibre (Slot peak ok)
open scoped Classical
noncomputable section
variable {s t b d : Bool} {a u v : TotalAssignment} {z w x y : Bits} {i j n m k r : ℕ}
  {φ ψ : CNF} {R : Bits → Bits}

open Finset
variable {S T : Finset ℕ}

def sourceAt (s : Bool) : TotalAssignment := Function.update Single.high 9 s
def start (n : ℕ) (b : Bool) := issue (page n) true (sourceAt b)

theorem input_ok (e : 0<n) (b : Bool) : target (page n) true (start n b) := by
  have h : safe (page n) true (sourceAt b) := by
    constructor
    · simp [enabled,sourceAt,Single.high,Function.update]
    rw [task]
    apply Overall.Expand.one_tail (typed n) (le_max_left _ _) rfl
    intro i k
    change origin n≤ i at k
    have g := large e
    rw [skip,sourceAt,Function.update_of_ne (by omega : i+3≠9)]
    exact Edit.easy_tail (by omega)
  exact deliver (clean n) h ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem input_value (e : 0<n) (b : Bool) :
    value n (Assignment.get (start n b))=b := by
  have l := data_size e (Nat.zero_le (2*n))
  rw [value,xloc]
  exact (Edit.printed 9 (z:=page n) l true (sourceAt b)).trans (Function.update_self _ _ _)
theorem disabled (n : ℕ) (b : Bool) : Assignment.get (start n b) (B n)=false := by
  have t := top_width (page n)
  have v : 5+1+Overall.N (page n)<size (page n) := by unfold size;omega
  exact Edit.printed 5 v true (sourceAt b)
theorem difference (e : 0<n) :
    distance n (start n false) (start n true)=1 := by
  let a := fun b => join (page n) (Overall.best (page n)) true (sourceAt b)
  have d : Chambers.near (a false) (a true) := by
    refine ⟨X n 0,fun i k => ?_⟩
    rw [xloc] at k
    unfold a join Overall.Expand.join
    split
    · rfl
    cases p : i-Overall.N (page n)
    · rfl
    next j =>
      have h : j≠9 := by unfold N at k;omega
      simp [pad,sourceAt,Function.update_of_ne h]
  rw [start,start,issue,issue,compare]
  have v : hamming n (a false) (a true)>0 := by
    have t : a false (X n 0)≠a true (X n 0) := by
      have u (b) : a b (X n 0)=b :=
        (Assignment.ofFn_get (a b) (data_size e (Nat.zero_le _))).symm.trans (input_value e b)
      rw [u,u];decide
    exact card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_range.mpr (data_size e (Nat.zero_le _)),t⟩⟩
  exact le_antisymm (near d) v

theorem response (e : 0<n) (b : Bool) :
    color n (action n) (join (page n) (Overall.best (page n)) true (sourceAt b))=b := by
  change value n (Assignment.get (action n (start n b)))=b
  have q := disabled n b
  rw [action,project,ite_eq_right (by simp [q]),value]
  exact (Assignment.ofFn_get _ (data_size e (Nat.zero_le _))).trans
    ((data (Nat.zero_le _)).trans (input_value e b))

theorem exact_edge (e : 0<n) :
    distance n (action n (start n false)) (action n (start n true))=8*n+1 := by
  have y (b) : valid n false (Assignment.get (action n (start n b))) :=
    Sensitivity.exact (emits (holds e (exact (input_ok e b))))
  have v : value n (Assignment.get (action n (start n false)))≠
      value n (Assignment.get (action n (start n true))) := by
    have f (b) : value n (Assignment.get (action n (start n b)))=b := response e b
    rw [f,f];decide
  exact le_antisymm (sharp e _ _ (input_ok e false) (input_ok e true) (difference e))
    (far e (y _) (y _) v)

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity
