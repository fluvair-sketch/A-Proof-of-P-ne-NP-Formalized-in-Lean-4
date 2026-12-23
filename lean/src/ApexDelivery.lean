import ApexSeries
import ApexSearch

/-! Fix the first sign to false. Across either second sign,
every one of the 39 originally required strict slots receives
the very same concrete ticket. There is only one possible extra
slot. Its filling is the nontrivial search problem. -/
namespace KnotRoundTrip.Next.Shore.Apex.Gate
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (challenge core family start inside join read_all)
open TapeCuts (skip)
open scoped Classical
noncomputable section
variable {p q s t h x y l b : Bool} {a v u : TotalAssignment} {i j : ℕ} {z w : Bits}

def extra : TotalAssignment
  | 0 => false
  | 1 => false
  | 2 => false
  | 3 => true
  | 4 => true
  | 5 => false
  | 6 => true
  | 7 => false
  | 8 => true
  | _+9 => true

theorem extra_ok (z : Bits) (q : Bool) : safe false q z extra := by
  constructor
  · simp [enabled,extra]
  apply Overall.Expand.one_tail (Overall.Expand.typed z) (le_max_left _ _) rfl
  intro i e
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 6≤ i from (le_max_left _ _).trans e)
  rfl
theorem extra_fp : make extra∈FP := by
  apply tail_fp (b:=true) _ 9
  intro i k
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' k
  rfl
theorem extra_paid (g : Overall.clean z) (q : Bool) :
    labelled false q z false true true false false true (make extra z) := by
  have v := combine (Overall.highest g) (extra_ok z q)
  constructor
  · rw [emit,Inside.Channel.truth (typed false q z),make,Assignment.ofFn_length,bound false q,
      ←CNF.evalTotal_get_internal,Filling.writes]
    exact ⟨le_rfl,(Chambers.full v).2⟩
  have n : 8+Overall.N z<size z := (room false q z).trans_eq (bound false q z).symm
  have a (i : ℕ) (k : i≤8) :
      Overall.Expand.inside z (Assignment.get (make extra z)) i=extra i :=
    (Assignment.ofFn_get _ (lt_of_le_of_lt (Nat.add_le_add_right k _) n)).trans
      (Overall.Expand.joins _ _ _ _)
  exact ⟨a 7 (by decide),a 8 (by decide),a 3 (by decide),a 0 (by decide),a 1 (by decide),
    a 4 (by decide)⟩

def slot (s t h x y l : Bool) : Bits := [s,t,h,x,y,l]
def request39 (u : Bits) :=
  if pairSnd u=slot false true true false false true then make extra (pairFst u)
  else handler (pairSnd u) (pairFst u)
theorem actual_program : request39∈FP := by
  have test := Board.eq_fp pairSnd_mem_FP (constFn_mem_FP (slot false true true false false true))
  have left := mem_FP_comp pairFst_mem_FP extra_fp
  have op := test.ite_mem_FP left universal
  exact op

theorem all_39 (g : Overall.clean z) (v : occupied true s t h x y l) (q : Bool) :
    labelled false q z s t h x y l (request39 (pair z (slot s t h x y l))) := by
  have u := (actual _ _ _ _ _ _ _).mp v
  rw [request39,pairFst_pair,pairSnd_pair]
  split
  · next k =>
    simp [slot] at k
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := k
    exact extra_paid g _
  next k =>
    have h₀ : shared t h x y l := by
      refine ⟨⟨u.1,u.2.1⟩,?_⟩
      rintro ⟨e,f,b⟩
      have c : s=false := Bool.eq_false_iff.mpr (fun x => u.2.2 e f rfl x b)
      exact k (by rw [c,b,e,u.1 e,u.2.1 e,f])
    exact delivered g h₀ _ _ _

theorem delta (g : Overall.clean z) :
    observes false true z s t h x y l ∧ ¬observes false false z s t h x y l ↔
    s=true ∧ t=true ∧ h=true ∧ x=false ∧ y=false ∧ l=true ∧ ¬Tandem.test z := by
  rw [factor,factor,required,required];grind
theorem strict (g : Overall.clean z) (e : ¬Tandem.test z) :
    observes false false z s t h x y l ↔ occupied true s t h x y l := by
  have f : mode z=true := decide_eq_true e
  have b : selected false false s=s := by cases s <;> simp [selected]
  rw [original_slots g,f,b]

theorem fill_uniform (g : Overall.clean z) :
    (∃ w, labelled false false z true true true false false true w) ↔
      canFill false false z true := (fill_iff g).symm

end
end KnotRoundTrip.Next.Shore.Apex.Gate
