import FlagBlend

/-! An explicit continuous homotopy inverse to the OR splitter,
after saturating coordinates. This avoids making a discontinuous
choice of a distinguished true coordinate when several tie. -/
namespace KnotRoundTrip.Next.Flags
open Chambers.Geo (Space)
open unitInterval
open scoped Classical
noncomputable section
variable {G : Graph} {u v x y : Space} {i j k : ℕ}

open Finset

def mark (x : Space) (i : ℕ) := max 0 (2*x i-1)
def total (x : Space) (i : ℕ) := ∑ j∈range i, mark x j
def signal (G : Graph) (x : Space) (i : ℕ) : ℝ := (G.size:ℝ)+(i:ℝ)-2*(G.size:ℝ)*total x i
def fill (G : Graph) (x : Space) : Space := fun i =>
  if i<G.size then clamp (signal G x i) else 0

theorem accumulator (i : ℕ) : Continuous (fun x : Space => total x i) := by
  induction i with
  | zero => simp [total,continuous_const]
  | succ i ih =>
    simp only [total,sum_range_succ]
    exact ih.add (continuous_const.max ((continuous_const.mul (continuous_apply i)).sub continuous_const))

theorem fill_c (G : Graph) : Continuous (fill G) := by
  apply continuous_pi
  intro i
  by_cases l : i<G.size
  · simp only [fill,ite_eq_left l,signal]
    exact clip.comp (continuous_const.sub (continuous_const.mul (accumulator i)))
  simp only [fill,ite_eq_right l];exact continuous_const

theorem bounds (G : Graph) (x : Space) : fits G (fill G x) := by
  refine ⟨fun i => ?_,fun i t => ite_eq_right (not_lt.mpr t)⟩
  rw [fill];split
  · exact bounded _
  exact ⟨le_rfl,zero_le_one⟩

theorem initial (G : Graph) (x : Space) : fill G x 0=1 := by
  rw [fill,ite_eq_left G.pos]
  apply stop
  have t : (1:ℝ)≤G.size := by exact_mod_cast G.pos
  simpa [signal,total] using t

theorem last_signal (h : x∈crown G) : signal G x G.size≤0 := by
  obtain ⟨_,i,t,u⟩ := h
  have l : 1≤total x G.size := by
    have q := single_le_sum (s:=range G.size) (f:=mark x)
      (fun j _ => le_max_left (0:ℝ) _) (mem_range.mpr t)
    rw [show mark x i=1 by norm_num [mark,u]] at q
    exact q
  unfold signal
  have a := mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) G.size)
  linarith

theorem display (h : x∈crown G) (a : i≤G.size) :
    fill G x i=clamp (signal G x i) := by
  rcases a.eq_or_lt with rfl|p
  · exact ((bounds _ _).2 _ le_rfl).trans (start (last_signal h)).symm
  exact ite_eq_left p

theorem step (h : x∈crown G) (l : i<G.size) :
    fill G x i=0 ∨ expand x i=1 ∨ fill G x (i+1)=1 := by
  by_cases w : 1≤2*x i
  · exact .inr (.inl (stop w))
  have e : signal G x (i+1)=signal G x i+1 := by
    rw [signal,signal,total,total,sum_range_succ,
      show mark x i=0 from max_eq_left (by linarith)]
    push_cast;ring
  rw [display h l.le,display h l,e]
  rcases le_total (signal G x i) 0 with v|v
  · exact .inl (start v)
  exact .inr (.inr (stop (by linarith)))

theorem section_ok (h : x∈crown G) : (expand x,fill G x)∈high G :=
  ⟨⟨by change face G (expand x);rw [←finish_at];exact forward h.1 _,
    bounds _ _,fun _ t => step h t⟩,initial _ _⟩

end
end KnotRoundTrip.Next.Flags
