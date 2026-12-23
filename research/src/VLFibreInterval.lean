import VLFibreBase

/-!
A 14-stride read alternating between false and true cannot contain
two adjacent true samples. An interval of 28 ones is therefore
forbidden anywhere wholly between its first and last sample.
-/
namespace VerifierLift.Fibre
noncomputable section
open Complexity Complexity.SAT
open Source (Word)
open scoped Classical
variable {m : ℕ}

def ones28 := List.replicate 28 true
def Clear (x : Word) (a b : ℕ) :=
  ∀ u v : Word, x = u ++ (ones28 ++ v) → a ≤ u.length → u.length+28 ≤ b → False

theorem inside (x u v : Word) (e : x = u ++ (ones28 ++ v))
    (i : ℕ) (lo : u.length ≤ i) (hi : i < u.length+28) :
    Assignment.get x i = true := by
  have le : i-u.length < ones28.length := by rw [ones28,List.length_replicate];omega
  rw [e,Assignment.get,List.getElem?_append_right lo,List.getElem?_append_left le,
    List.getElem?_eq_getElem le,Option.getD_some]
  exact List.getElem_replicate _

theorem read_at (x : Word) (k i : ℕ) (hi : i < x.length) :
    Assignment.get (Control.read x k) i = Assignment.get x (14*k + 14*i) := by
  simp [Assignment.get,Control.read,Control.letter,hi,mul_add]

theorem allowed_window {x : Word} (len : m+1 ≤ x.length) (last : m%2=1) (k : ℕ)
    (ok : fixed m (Control.read x k)) :
    14*k+14*m+1 ≤ x.length ∧ Clear x (14*k) (14*k+14*m+1) := by
  have at_i (i) (hi : i ≤ m) : Assignment.get x (14*k+14*i) = alt i :=
    (read_at x k i (by omega)).symm.trans (ok ⟨i,by omega⟩)
  constructor
  · by_contra! bad
    have h := at_i m le_rfl
    rw [Assignment.get,List.getElem?_eq_none (by omega),Option.getD_none,alt,
      decide_eq_true last] at h
    contradiction
  · intro u v eq low high
    let j := (u.length-14*k+13)/14
    have bound : j+1 ≤ m := by unfold j;omega
    have a := inside x u v eq (14*k+14*j) (by unfold j;omega) (by unfold j;omega)
    have b := inside x u v eq (14*k+14*(j+1)) (by unfold j;omega) (by unfold j;omega)
    rw [at_i j (by omega),alt,decide_eq_true_eq] at a
    rw [at_i (j+1) bound,alt,decide_eq_true_eq] at b
    omega

theorem residual {x y : Word} {a b : ℕ} (h : Clear (x++y) a b) :
    Clear y (a-x.length) (b-x.length) := by
  intro u v e lo hi
  apply h (x++u) v
  · rw [List.append_assoc,e]
  · rw [List.length_append];omega
  · rw [List.length_append];omega

/-- The short blocks can all contribute. At most two long blocks
can intersect the sample interval partially. -/
def portion (w : Word) := if w.length ≤ 40 then w.length else 0
def longBlock (w : Word) := ∃ u v, w = u ++ (ones28 ++ v)

theorem interval (M : ℕ) (blocks : List Word)
    (limit : ∀ u ∈ blocks, u.length ≤ M)
    (rule : ∀ u ∈ blocks, 40 < u.length → longBlock u)
    (a b : ℕ) (hb : b ≤ blocks.flatten.length) (clear : Clear blocks.flatten a b) :
    b-a ≤ (blocks.map portion).sum + M + (if a=0 then 0 else M) := by
  induction blocks generalizing a b with
  | nil => simp at hb;omega
  | cons x l ih =>
    have max := limit x (List.mem_cons_self)
    rw [List.flatten_cons,List.length_append] at hb
    rw [List.flatten_cons] at clear
    rw [List.map_cons,List.sum_cons]
    by_cases endInside : b ≤ x.length
    · omega
    have next := ih (fun w hw => limit _ (List.mem_cons_of_mem _ hw))
      (fun w hw => rule _ (List.mem_cons_of_mem _ hw))
      (a-x.length) (b-x.length) (by omega) (residual clear)
    by_cases zero : a=0
    · have short : x.length ≤ 40 := by
        by_contra! large
        obtain ⟨u,v,e⟩ := rule x List.mem_cons_self large
        have size := congrArg List.length e
        simp only [List.length_append,ones28,List.length_replicate] at size
        exact clear u (v++l.flatten) (by simp only [e,List.append_assoc]) (by omega) (by omega)
      rw [portion,ite_eq_left short]
      split_ifs at * <;> omega
    · split_ifs at * <;> omega

end
end VerifierLift.Fibre
