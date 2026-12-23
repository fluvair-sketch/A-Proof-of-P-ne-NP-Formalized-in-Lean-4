import OriginExpense
import OwnTraceTime

/-! The clock is fixed before the adversary chooses a raw circuit or a deletion proof. The rate in the denominator can be any integer strictly larger than twice the expansion denominator. No short-input polynomial time is ascribed to that clock. -/
namespace CoastlineQ.Own.Origin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced layer allowed view closure follows trim)
open scoped Classical
noncomputable section
variable {P : Packet} {A B S : Set Bits} {z r : Bits} {h k t : ℕ}

variable {j c n d b : ℕ} {M : TM j} {x : Qualified M} {T : ℕ → ℕ}

/-- No asymptotic loss in the square-root step. -/
theorem root_rate (p : 0<c) (fee : Contest.allowance c n<49152*b^2) :
    2^(n/(2*c)) < 256*b := by
  have a : n/(2*c)*2≤n/c := by
    apply (Nat.le_div_iff_mul_le p).mpr
    rw [Nat.mul_assoc]
    exact Nat.div_mul_le_self .. 
  have v : (2^(n/(2*c)))^2 ≤ Contest.allowance c n := by
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0<2) a).trans (Nat.le_add_left ..)
  by_contra! u
  have h := Nat.pow_le_pow_left u 2
  rw [mul_pow] at h
  norm_num at h
  omega

def rate (d n : ℕ) : ℕ := 2^(n/d)

/-- A sufficiently long oversized budget rules out every pair of
    simultaneously small gate and exception counts. -/
theorem room_for_both (p : 0<c) (a : 2*c<d) :
    ∃ H, ∀ n≥H, ∀ g k : ℕ, g≤rate d n → k≤rate d n →
      256*(g+256*n*(k+1))≤2^(n/(2*c)) := by
  obtain ⟨H,u⟩ := Growth.beats (d*(2*c)) (Nat.mul_pos (by omega) (by omega)) 131328 1
  refine ⟨H,fun n l g k yg yk => ?_⟩
  have q : n/(d*(2*c))+n/d ≤ n/(2*c) := by
    have w := Nat.div_mul_le_self n (d*(2*c))
    have v := Nat.div_mul_le_self n d
    apply (Nat.le_div_iff_mul_le (by omega : 0<2*c)).mpr
    apply le_of_mul_le_mul_right _ (by omega : 0<d)
    rw [Nat.add_mul,Nat.add_mul,show n/(d*(2*c))*(2*c)*d=n/(d*(2*c))*(d*(2*c)) by ring,
      show n/d*(2*c)*d=n/d*d*(2*c) by ring]
    have f := Nat.mul_le_mul_right (2*c) v
    have r := Nat.mul_le_mul_left n (show 2*c+1≤d from a)
    rw [Nat.mul_add,Nat.mul_one] at r
    omega
  have z : 1≤rate d n := Nat.two_pow_pos _
  have k2 : k+1≤2*rate d n := by omega
  have m := Nat.mul_le_mul_left (256*n) k2
  calc
    _ ≤ 131328*(n+1)*rate d n := by nlinarith
    _ ≤ 2^(n/(d*(2*c)))*rate d n := Nat.mul_le_mul_right _ (by simpa using u _ l)
    _ ≤ _ := by unfold rate; rw [←pow_add];exact Nat.pow_le_pow_right (by decide) q

theorem rate_bound (p : 0<c) (a : 2*c<d) :
    ∃ H, ∀ n≥H, ∀ g k : ℕ,
      Contest.allowance c n<49152*(g+256*n*(k+1))^2 →
      rate d n<g ∨ rate d n<k := by
  obtain ⟨H,h⟩ := room_for_both p a
  refine ⟨H,fun n l g k b => ?_⟩
  by_contra! small
  exact Nat.not_le_of_lt (root_rate p b) (h n l _ _ small.1 small.2)

theorem uniform_cuts (fixed : Fixed j M T c) (a : 2*c<d) :
    ∃ H, ∀ n≥H, 2^(n/(4*c))<T n ∧ T n≤2^(n/128) ∧ n/2≤spare M T n ∧
      ∀ y : Bits, y.length=spare M T n →
      ∃ x : Qualified M, (family M).packet x=inputAt M T n y ∧ length M x=n ∧
        Lock M x (elapsed M T n-5) (Contest.allowance c n) ∧
        ∀ (C : RawCircuit) (D : Finset Bits), candidate (packet M x) C →
          cuts (packet M x) (allowed C) (singleton M x (elapsed M T n-5)) D →
          rate d n<baseCost C ∨ rate d n<D.card := by
  obtain ⟨U,r⟩ := TracePrice.real_cost fixed
  obtain ⟨V,w⟩ := fixed.share
  obtain ⟨L,u⟩ := rate_bound fixed.positive a
  refine ⟨U+V+L+1,fun n l => ?_⟩
  obtain ⟨lo,hi⟩ := r n (by omega)
  obtain ⟨sp,e⟩ := w n (by omega)
  refine ⟨lo,hi,sp,fun y f => ?_⟩
  obtain ⟨x,ext,len,lock⟩ := e y f
  refine ⟨x,ext,len,lock,fun C D ok cert => u n (by omega) _ _ ?_⟩
  have b := locked_bound lock (by omega) ok cert
  rw [len] at b
  exact b

theorem poly_rate {g : ℕ → ℕ} (a : 0<d) (h : PolyBound g) :
    ∃ H, ∀ n≥H, g n≤rate d n := by
  obtain ⟨K,i,b⟩ := h.exists_mul_pow_bound
  obtain ⟨H,u⟩ := Growth.beats d a K i
  exact ⟨H,fun n l => (b n).trans (u n l)⟩

end
end CoastlineQ.Own.Origin
