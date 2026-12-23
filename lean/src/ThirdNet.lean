import ThirdArrival

/-! Observation--freedom and time--history at the very same step.
Current compares the observation made at the actual address of the
reference run. Past compares all earlier read symbols in order. The
two predicates refer to the SAME rival. -/
namespace Elevator.Third
open Complexity
variable {n : ℕ}
def current (M : TM n) (x y : Bits) (t : ℕ) :=
  tape x (pos M x t)=tape y (pos M x t)
def joint (M : TM n) (x y : Bits) (t : ℕ) :=
  samePast M x y t ∧ current M x y t

def extent (M : TM n) (x : Bits) : ℕ → ℕ
  | 0 => 0
  | t+1 => max (extent M x t) (pos M x t+1)

variable (M : TM n) (x y : Bits)
theorem intersection (t : ℕ) :
    joint M x y t ↔ samePast M x y (t+1) := by
  constructor
  · rintro ⟨e,u⟩
    refine extend e ?_
    rw [read_at,read_at,←pos_eq M e]
    exact u
  · intro s
    have p := before M s (Nat.le_succ _)
    have f := s t (Nat.lt_succ_self _)
    rw [read_at,read_at,←pos_eq M p] at f
    exact ⟨p,f⟩

theorem head_bound (t : ℕ) : pos M x t≤extent M x t := by
  cases t with
  | zero => exact le_rfl
  | succ t => rw [extent];exact (head_step M x t).trans (le_max_right _ _)

theorem cover (t : ℕ) (p : ℕ) :
    p<extent M x t ↔ ∃ j<t, pos M x j=p := by
  induction t with
  | zero => simp [extent]
  | succ t ih =>
    rw [extent]
    constructor
    · intro lt
      by_cases h : p<extent M x t
      · obtain ⟨j,k,e⟩ := ih.mp h
        exact ⟨j,by omega,e⟩
      · have u := head_bound M x t
        exact ⟨t,by omega,by omega⟩
    · rintro ⟨j,l,e⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp l with h|rfl
      · exact lt_of_lt_of_le (ih.mpr ⟨j,h,e⟩) (le_max_left _ _)
      · rw [←e]
        exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)

theorem spatial (t : ℕ) : samePast M x y t ↔ agrees x y (extent M x t) := by
  constructor
  · intro e p lt
    obtain ⟨j,l,rfl⟩ := (cover M x t p).mp lt
    have h := e j l
    rw [read_at,read_at,←pos_eq M (before M e l.le)] at h
    exact h
  · intro a
    exact shared a (fun j l => (cover M x t _).mpr ⟨j,l,rfl⟩)

theorem just_after (t : ℕ) : joint M x y t ↔ agrees x y (extent M x (t+1)) :=
  (intersection M x y t).trans (spatial M x y _)

theorem old_cell {t : ℕ} (old : pos M x t < extent M x t) :
    joint M x y t ↔ samePast M x y t :=
  ⟨And.left,fun p => ⟨p,(spatial M x y t).mp p _ old⟩⟩

theorem fresh_cell {t : ℕ} (new : ¬pos M x t < extent M x t) :
    pos M x t=extent M x t ∧ extent M x (t+1)=extent M x t+1 := by
  have a := head_bound M x t
  exact ⟨by omega,by rw [extent];omega⟩

theorem move {t j : ℕ} (m : t≤j) (e : joint M x y j) : joint M x y t :=
  (intersection _ _ _ t).mpr (before M ((intersection _ _ _ j).mp e) (Nat.succ_le_succ m))

theorem intact_after (p : ℕ) (i j : ℕ)
    (first : pos M x i=p) (again : pos M x j=p) :
    read M x i=read M x j := by rw [read_at,read_at,first,again]

theorem old_cross {p t : ℕ} (hit : arrival M x p t) :
    extent M x t=p ∧ extent M x (t+1)=p+1 := by
  have h : ¬p<extent M x t := by
    rintro lt
    obtain ⟨i,l,e⟩ := (cover M x t p).mp lt
    exact ne_of_lt (hit.2 i l) e
  have a := fresh_cell M x (t:=t) (by rw [hit.1];exact h)
  exact ⟨a.1.symm.trans hit.1,by rw [a.2,←a.1,hit.1]⟩

theorem safe_cross {p t : ℕ} (hit : arrival M x p t) (e : agrees x y p) :
    joint M x y t ↔ tape x p=tape y p :=
  (intersection M x y t).trans (one_step p hit e)

end Elevator.Third
#print axioms Elevator.Third.intersection
#print axioms Elevator.Third.spatial
#print axioms Elevator.Third.old_cell
#print axioms Elevator.Third.safe_cross
