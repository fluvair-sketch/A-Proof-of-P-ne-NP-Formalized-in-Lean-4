import StretchLanguage
import ExpoTruth

/-! The padding length is chosen *after* the exponent of the
one decider for the expanded language. The polynomial expended
in cropping may depend on this choice. -/
namespace KnotRoundTrip.Next.Shore.Stretch
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section
variable {n m k j b K d : ℕ}

variable {f U : ℕ → ℕ}

theorem dominates (p : 0<K) (h : PolyBound f) :
    ∃ n₀, ∀ n≥n₀, f n≤rise K n := by
  obtain ⟨C,r,e⟩ := h.exists_mul_pow_bound
  let g := fun m => C*(K*(m+1)+1)^r
  have u : PolyBound g := (PolyBound.const C).mul
    ((((PolyBound.const K).mul (PolyBound.id.add (PolyBound.const 1))).add
       (PolyBound.const 1)).pow r)
  obtain ⟨d,t⟩ := u.bigO
  obtain ⟨b,v⟩ := Expo.below t
  refine ⟨K*b,fun n a => (e n).trans (le_trans ?_ (v (n/K) ?_))⟩
  · have k := Nat.mod_lt n p
    have q := Nat.mod_add_div n K
    exact Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by rw [Nat.mul_succ];omega) r)
  exact (Nat.le_div_iff_mul_le p).mpr (by rw [Nat.mul_comm];exact a)

def speed (d : ℕ) := 16*(d+2)
def duration (K : ℕ) (U : ℕ → ℕ) (C d n : ℕ) :=
   4*cost K U n+11+C*(cost K U n+1)^d
def allowance (n : ℕ) := 2^(n/16)

theorem estimate (h : U n≤rise K n) : cost K U n≤256*rise K n + n := by
  have pos := Nat.two_pow_pos (n/K)
  have u : n/K<2^(n/K) := Nat.lt_two_pow_self
  simp only [cost,pairWithInputTime,span,rise]
  unfold rise at h
  omega
theorem deadline (h : PolyBound U) (C d : ℕ) :
    ∃ n₀, ∀ n≥n₀, duration (speed d) U C d n≤allowance n := by
  let K := speed d
  have k : 0<K := by unfold K speed;omega
  obtain ⟨a,u⟩ := dominates k h
  obtain ⟨b,x⟩ := dominates k
    (PolyBound.id.add (PolyBound.const (1100+C*258^d)))
  refine ⟨max a b,fun n l => ?_⟩
  obtain ⟨l₁,l₂⟩ := max_le_iff.mp l
  let r := rise K n
  have p : n+(1100+C*258^d)≤r := x n l₂
  have v : cost K U n≤256*r+n := estimate (u n l₁)
  have j : 0<r := Nat.two_pow_pos _
  have f : cost K U n+1≤258*r := by omega
  have g : r≤r^(d+1) := by
    simpa using Nat.pow_le_pow_right j (show 1≤d+1 by omega)
  have s := Nat.mul_le_mul_left C (Nat.pow_le_pow_left f d)
  rw [Nat.mul_pow,←Nat.mul_assoc] at s
  have r' : r^d≤r^(d+1) := Nat.pow_le_pow_right j (by omega)
  have sb := s.trans (Nat.mul_le_mul_left _ r')
  calc
    duration K U C d n ≤ (1100+C*258^d)*r^(d+1) := by
      rw [duration,Nat.add_mul];omega
    _ ≤ r*r^(d+1) := Nat.mul_le_mul_right _ (by omega)
    _ = r^(d+2) := by rw [Nat.mul_comm,Nat.pow_succ r (d+1)]
    _ ≤ allowance n := by
      rw [show r=2^(n/K) from rfl,←Nat.pow_mul,allowance]
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.le_div_iff_mul_le (by decide : 0<16),Nat.mul_assoc,Nat.mul_comm (d+2)]
      exact Nat.div_mul_le_self _ _
def light (M : TM k) (L : Language) :=
  ∃ T, M.DecidesInTime L T ∧ ∃ a, ∀ n≥a, T n≤allowance n
theorem installed (u : expanded∈P) : ∃ K>0, ∃ k, ∃ M : TM k, light M (target K) := by
  obtain ⟨r,j,D,T,d,v⟩ := Set.mem_iUnion.mp u
  obtain ⟨p,h⟩ := Complexity.BigO.pow_polynomial_bound v
  obtain ⟨C,a,b⟩ := (show PolyBound T from ⟨p,h⟩).exists_mul_pow_bound
  let V := fun m => C*(m+1)^a
  have t : Monotone V := fun _ _ l => Nat.mul_le_mul_left C
    (Nat.pow_le_pow_left (Nat.add_le_add_right l _) a)
  have e : D.DecidesInTime expanded V := TM.DecidesInTime.mono b d
  obtain ⟨k,M,U,q,y⟩ := padding (speed a)
  have ok := compositionTM_decidesInTime y e t
  exact ⟨speed a,by unfold speed;omega,_,_,duration (speed a) U C a,ok,deadline q C a⟩

end
end KnotRoundTrip.Next.Shore.Stretch
