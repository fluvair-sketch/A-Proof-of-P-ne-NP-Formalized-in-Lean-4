import SlimNative

/-! Quantified superlinear lower bound. Natural powers avoid any
rounding convention for rational exponents. The estimate holds
on a specific legal short word at an arbitrarily large length. -/
namespace KnotRoundTrip.Next.Shore.Slim
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open Coast.Table (atBit)
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open BoolFormula (var conj disj neg tru fls)
open scoped Classical
noncomputable section
variable {D : TMDesc} {n k j w u x H : ℕ} {X : Type}
variable {M : TM 1} {z y : Bits}

open PNPBlueprint.ClockDescent.BinaryClock (log_poly_eventually_linear)
variable {r C d : ℕ} {T : ℕ → ℕ}
def scale (n H : ℕ) := n+(1+1+H)+1

theorem math (C d r : ℕ) (p : 0<r) :
    ∃ m, ∀ n≥m, ∀ H, n^3<budget n (1+1+H) →
      C*(n.size+1)^d*n^(3*r)<n*(scale n H)^(2*r) := by
  let A : ℕ := 200000000
  obtain ⟨m,l⟩ := log_poly_eventually_linear (2*(C*A^r)) (d+2*r)
  refine ⟨m+1,fun n q H g => ?_⟩
  have w : C*A^r*(n.size+1)^(d+2*r)≤n := by
    have v := l n (by omega)
    rw [Nat.mul_assoc] at v;omega
  by_cases h : C=0
  · rw [h,zero_mul,zero_mul]
    have e : 0<n := by omega
    unfold scale;positivity
  have b : 0<C*(n.size+1)^d := by positivity
  have u := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left g p.ne') b
  calc
    _ = C*(n.size+1)^d*(n^3)^r := by rw [Nat.pow_mul]
    _ < C*(n.size+1)^d*(A*(n.size+1)^2*(scale n H)^2)^r := u
    _ = C*A^r*(n.size+1)^(d+2*r)*(scale n H)^(2*r) := by
      rw [Nat.mul_pow,Nat.mul_pow,Nat.pow_add,Nat.pow_mul,Nat.pow_mul]
      ring
    _ ≤ _ := Nat.mul_le_mul_right _ w

theorem lower (M : TM 1) (C d r n : ℕ) (p : 0<r) :
    ∃ z∈dom, n≤z.length ∧ ∀ H, responds M z H →
      C*(z.length.size+1)^d*z.length^(3*r) < z.length*(scale z.length H)^(2*r) := by
  obtain ⟨u,q⟩ := math C d r p
  obtain ⟨z,v,l,h⟩ := one_scale M (max n u)
  exact ⟨z,v,(max_le_iff.mp l).1,fun t g => q _ (max_le_iff.mp l).2 _ (h t g)⟩

def small (T : ℕ → ℕ) :=
  ∃ C d r m : ℕ, 0<r ∧ ∀ n≥m, n*(scale n (T n))^(2*r) ≤ C*(n.size+1)^d*n^(3*r)
theorem impossible (M : TM 1) (d : decides M T) : ¬ small T := by
  rintro ⟨c,k,r,u,p,h⟩
  obtain ⟨z,_,v,t⟩ := lower M c k r u p
  obtain ⟨s,l,b⟩ := d z
  have e : scale z.length s≤scale z.length (T z.length) := by unfold scale;omega
  exact (not_lt.mpr ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left e _)).trans (h _ v))) (t s b)

theorem quasi {m C d : ℕ} (t : ∀ n≥m, T n≤C*n*(n.size+1)^d) : small T := by
  refine ⟨(C+4)^2,d*2,1,m+1,by decide,fun n l => ?_⟩
  have p : 1≤(n.size+1)^d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have u : scale n (T n)≤(C+4)*n*(n.size+1)^d := by
    have := t n (by omega)
    unfold scale
    nlinarith [Nat.mul_le_mul_left n p]
  apply (Nat.mul_le_mul_left n (Nat.pow_le_pow_left u 2)).trans
  rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul];ring_nf;exact le_rfl

end
end KnotRoundTrip.Next.Shore.Slim
