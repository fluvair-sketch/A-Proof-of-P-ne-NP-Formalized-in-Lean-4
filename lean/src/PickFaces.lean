import PickOrder

/-! Both continuous maps are literal restrictions and insertions of
coordinates. Every corner of a face is checked, including unused bits. -/
namespace KnotRoundTrip.Next.Shore.Pick
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native (wires N deadline short)
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {x y r : Bits} {φ : CNF}

open Chambers (vertex)
open Chambers.Geo (Space cube unit corner)
open unitInterval
open scoped ContinuousMap
variable {s c z : Bits} {a b : TotalAssignment} {p q : Space}

theorem view_unit (n : ℕ) (u : unit p) : unit (view (0:ℝ) n p) := by
  intro i; unfold view;split
  · exact u _
  exact ⟨le_rfl,zero_le_one⟩
theorem inject_unit (n : ℕ) (u : unit p) : unit (inject (0:ℝ) n p) := by
  intro i;unfold inject;split
  · exact u _
  exact ⟨le_rfl,zero_le_one⟩
theorem back (u : p∈cube φ) : view (0:ℝ) φ.encode.length (inject 0 φ.encode.length p)=p := by
  funext i;unfold view
  split
  · next h =>
    rw [inject,ite_eq_left (by omega),Nat.add_sub_cancel]
  next h => exact (Chambers.Geo.finite_support u i (le_of_not_gt h)).symm

theorem to_clock (e : shell φ.encode.length s) (h : φ.Is3CNF) (u : p∈cube φ) :
    inject (0:ℝ) φ.encode.length p∈badClock φ.encode.length s (candidate φ.encode) := by
  let n := φ.encode.length
  refine ⟨inject_unit _ u.1,fun b d => ?_⟩
  have v : corner p (view false n b) := by
    intro i
    by_cases k : i<n+1
    · have f := d (i+1)
      change (inject (0:ℝ) n p (i+1)=0 → _) ∧ (inject (0:ℝ) n p (i+1)=1 → _) at f
      simpa only [inject,view,ite_eq_left k,ite_eq_left
        (show 0 < i+1 ∧ i+1≤ n+1 by omega),Nat.add_sub_cancel] using f
    have z : p i=0 := Chambers.Geo.finite_support u i (le_of_not_gt k)
    simp [view,k,z]
  have eq : b=inject false n (view false n b) := by
    funext i
    by_cases k : 0 < i ∧ i≤ n+1
    · rw [inject,ite_eq_left k,view,ite_eq_left (by omega),Nat.sub_add_cancel k.1]
    rw [inject,ite_eq_right k]
    exact (d i).1 (ite_eq_right k)
  rw [eq]
  exact keep e h (u.2 _ v)

theorem from_clock (e : shell φ.encode.length s) (h : φ.Is3CNF)
    (u : p∈badClock φ.encode.length s (candidate φ.encode)) :
    view (0:ℝ) φ.encode.length p∈cube φ := by
  let n := φ.encode.length
  refine ⟨view_unit _ u.1,fun a d => ?_⟩
  let b : TotalAssignment := fun i =>
    if 0 < i ∧ i≤ n+1 then a (i-1) else Chambers.Geo.pick p i
  have k : corner p b := by
    intro i
    by_cases v : 0 < i ∧ i≤ n+1
    · have t := d (i-1)
      change (view (0:ℝ) n p (i-1)=0 → _) ∧ (view (0:ℝ) n p (i-1)=1 → _) at t
      rw [view,ite_eq_left (by omega),Nat.sub_add_cancel v.1] at t
      simp only [b,ite_eq_left v];exact t
    simpa only [b,ite_eq_right v] using Chambers.Geo.round p i
  have eq : a=view false n b := by
    funext i
    by_cases l : i<n+1
    · simp only [view,b,ite_eq_left l,ite_eq_left
        (show 0 < i+1 ∧ i+1≤ n+1 by omega),Nat.add_sub_cancel]
    rw [view,ite_eq_right l]
    exact (d i).1 (ite_eq_right l)
  rw [eq]
  exact ((exact_node e h b).mp (u.2 b k)).2.2

theorem shift (e : shell φ.encode.length s) (h : φ.Is3CNF)
    (u : p∈badClock φ.encode.length s (candidate φ.encode))
    (v : unit q) (m : Chambers.Geo.between p
      (inject 0 φ.encode.length (view (0:ℝ) φ.encode.length p)) q) :
    q∈badClock φ.encode.length s (candidate φ.encode) := by
  let n := φ.encode.length
  refine ⟨v,fun a g => ?_⟩
  let b : TotalAssignment := fun i => if p i=1 then true else a i
  have r (i : ℕ) (z : p i=0) : q i=0 := by
    refine (m i (z.trans ?_)).trans z
    unfold inject;split
    · next k => rw [view,ite_eq_left (by omega),Nat.sub_add_cancel k.1,z]
    rfl
  have t : corner p b := by
    intro i
    constructor
    · intro z
      simp [b,z,(g i).1 (r i z)]
    intro z;simp [b,z]
  apply lower e h (u.2 b t)
  · intro i l;simp [b,l]
  intro i j k
  have same : q i=p i := m i (by
    rw [inject,ite_eq_left ⟨j,k⟩,view,ite_eq_left (by omega),Nat.sub_add_cancel j])
  unfold b;split
  · next w => exact (g i).2 (same.trans w)
  rfl

end
end KnotRoundTrip.Next.Shore.Pick
