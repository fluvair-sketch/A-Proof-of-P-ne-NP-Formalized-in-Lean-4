import FlagCore
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Algebra.Field
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The max-one cubical model is homeomorphic, not merely
homotopy equivalent, to the ordinary realization of this graph's
clique complex. Only the coordinates below size are used. -/
namespace KnotRoundTrip.Next.Flags
open Chambers.Geo (Space)
open unitInterval
open scoped Classical
noncomputable section
variable {G : Graph} {u v x y : Space} {i j k : ℕ}

open Finset
def mass (G : Graph) (x : Space) := ∑ i∈range G.size, x i
def peak (G : Graph) (x : Space) :=
  (range G.size).sup' ⟨0,mem_range.mpr G.pos⟩ x
def simplex (G : Graph) := {x : Space | face G x ∧ mass G x=1}
def divide (x : Space) (c : ℝ) : Space := fun i => x i/c

theorem mass_c (G : Graph) : Continuous (mass G) := by
  suffices h : ∀ n, Continuous (fun x : Space => ∑ i∈range n, x i) from h _
  intro n
  induction n with
  | zero => simp [continuous_const]
  | succ n ih => simp only [sum_range_succ];exact ih.add (continuous_apply n)

theorem peak_c (G : Graph) : Continuous (peak G) :=
  Continuous.finset_sup'_apply (f:=fun (i:ℕ) (x:Space) => x i) (s:=range G.size)
    ⟨0,mem_range.mpr G.pos⟩ fun i _ => continuous_apply i

theorem max_value (G : Graph) (x : Space) : ∃ i < G.size, peak G x=x i := by
  obtain ⟨i,h,k⟩ := Finset.exists_mem_eq_sup' (s:=range G.size) ⟨0,mem_range.mpr G.pos⟩ x
  exact ⟨i,mem_range.mp h,k⟩
theorem within (h : i<G.size) : x i≤peak G x := Finset.le_sup' x (mem_range.mpr h)
theorem max_one (h : x∈crown G) : peak G x=1 := by
  obtain ⟨i,l,v⟩ := h.2
  obtain ⟨j,_,a⟩ := max_value G x
  exact le_antisymm (a.trans_le (h.1.1.1 j).2) (v.symm.trans_le (within l))
theorem top_pos (h : x∈simplex G) : 0<peak G x := by
  by_contra! p
  have m : mass G x=0 := sum_eq_zero fun i t =>
    le_antisymm ((within (mem_range.mp t)).trans p) (h.1.1.1 _).1
  exact (zero_ne_one : (0:ℝ)≠1) (m.symm.trans h.2)
theorem above (h : face G x) : peak G x≤mass G x := by
  obtain ⟨i,t,k⟩ := max_value G x
  exact k.trans_le (single_le_sum (f:=x) (fun j _ => (h.1.1 j).1) (mem_range.mpr t))
theorem sum_pos (h : x∈crown G) : 0<mass G x :=
  lt_of_lt_of_le zero_lt_one ((max_one h).symm.trans_le (above h.1))

theorem divided (h : face G x) {c : ℝ} (p : 0<c) (e : peak G x≤c) : face G (divide x c) := by
  have k (i) (t : x i=0) : divide x c i=0 := by simp [divide,t]
  refine ⟨⟨fun i => ⟨div_nonneg (h.1.1 i).1 p.le,(div_le_one p).mpr ?_⟩,
    fun i t => k _ (h.1.2 _ t)⟩,fun i l j r t => (h.2 i l j r t).imp (k i) (k j)⟩
  rcases lt_or_ge i G.size with u|u
  · exact (within u).trans e
  exact (h.1.2 _ u).trans_le p.le

theorem sum_div (G : Graph) (x : Space) (c : ℝ) : mass G (divide x c)=mass G x/c := by
  simp [mass,divide,div_eq_mul_inv,Finset.sum_mul]
theorem peak_div (G : Graph) (x : Space) {c : ℝ} (p : 0<c) :
    peak G (divide x c)=peak G x/c := by
  obtain ⟨i,t,q⟩ := max_value G x
  obtain ⟨j,s,e⟩ := max_value G (divide x c)
  exact le_antisymm (e.trans_le (div_le_div_of_nonneg_right (within s) p.le))
    (by rw [q];exact within (x:=divide x c) t)
theorem cancel {c : ℝ} (p : 0<c) (x : Space) :
    divide (divide x c) (1/c)=x := by
  funext i
  rw [divide,divide,div_div_div_cancel_right₀ p.ne',div_one]

def normalized (G : Graph) : ↥(crown G) ≃ₜ ↥(simplex G) where
  toFun x := ⟨divide x.val (mass G x.val),divided x.2.1 (sum_pos x.2) (above x.2.1),
    by rw [sum_div,div_self (sum_pos x.2).ne']⟩
  invFun x := ⟨divide x.val (peak G x.val),divided x.2.1 (top_pos x.2) le_rfl,by
    obtain ⟨i,h,e⟩ := max_value G x.val
    exact ⟨i,h,by rw [divide,←e,div_self (top_pos x.2).ne']⟩⟩
  left_inv x := by
    apply Subtype.ext
    dsimp only
    rw [peak_div _ _ (sum_pos x.2),max_one x.2,cancel (sum_pos x.2)]
  right_inv x := by
    apply Subtype.ext
    dsimp only
    rw [sum_div,x.2.2,cancel (top_pos x.2)]
  continuous_toFun := (continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).div ((mass_c G).comp continuous_subtype_val)
      (fun x => (sum_pos x.2).ne')).subtype_mk _
  continuous_invFun := (continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).div ((peak_c G).comp continuous_subtype_val)
      (fun x => (top_pos x.2).ne')).subtype_mk _

end
end KnotRoundTrip.Next.Flags
