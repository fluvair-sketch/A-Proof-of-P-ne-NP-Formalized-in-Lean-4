import OriginRate

/-! The expansion speed may be selected before the fixed machine. For each positive k choose it slow enough that at most floor(n/k) packet bits are spent on the program and the two actual time labels. -/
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

variable {j k n K B c : ℕ} {M : TM j} {T : ℕ → ℕ}

theorem clock_estimate (p : 0<k) (z : 0<K) (a : c=(256*k)*K)
    (f : ∀ n, T n≤B*(n+2)^K*2^(K*(n/c))) :
    ∃ H, ∀ n≥H, T n ≤ 2^(2*(n/(256*k))) := by
  obtain ⟨H,h⟩ := Growth.beats (256*k) (by omega) (B*2^K) K
  refine ⟨H,fun n l => ?_⟩
  have m : B*(n+2)^K ≤ 2^(n/(256*k)) := by
    apply le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : n+2 ≤ 2*(n+1)) K)) _
    rw [mul_pow,←Nat.mul_assoc];exact h _ l
  have d : K*(n/c) ≤ n/(256*k) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0<256*k)).mpr
    rw [show K*(n/c)*(256*k)=(n/c)*c by rw [a];ring]
    exact Nat.div_mul_le_self .. 
  rw [two_mul,pow_add]
  exact (f n).trans (Nat.mul_le_mul m (Nat.pow_le_pow_right (by decide) d))

theorem label_estimate (M : TM j) (p : 0<k)
    (h : ∃ H, ∀ n≥H, T n ≤ 2^(2*(n/(256*k)))) :
    ∃ H, ∀ n≥H, n-n/k ≤ spare M T n := by
  obtain ⟨J,g⟩ := h
  obtain ⟨L,r⟩ := Growth.beats (256*k) (by omega) (9*j+28) 1
  let m := Cylinder.overhead M + Tag.cost M 0
  refine ⟨J+L+m*(256*k)+1,fun n l => ?_⟩
  let e := n/(256*k)
  let V := 2^(2*e)
  have s : T n ≤ V := g n (by omega)
  have small : 1≤V := Nat.two_pow_pos _
  have pos : 0<V^2 := by positivity
  have p1 : T n≤V^2 := s.trans (Nat.le_self_pow (by decide) V)
  have q : elapsed M T n ≤ (2*n+9*j+27)*V^2 := by
    have first : n-(2*(Cylinder.desc M).length+2)+n+3*j+15 ≤ (2*n+3*j+15)*V^2 := by
      exact (show _≤2*n+3*j+15 by omega).trans (Nat.le_mul_of_pos_right _ pos)
    have second := Nat.mul_le_mul_left (6*(j+1)) (Nat.pow_le_pow_left s 2)
    have last := Nat.mul_le_mul_left 6 p1
    unfold elapsed Finish.duration
    exact (Nat.add_le_add (Nat.add_le_add first second) last).trans_eq (by ring)
  have u : 2*n+9*j+27<2^e := by
    apply lt_of_lt_of_le _ (r n (by omega))
    rw [pow_one]; nlinarith
  have y : (elapsed M T n).size ≤5*e := by
    apply Nat.size_le.mpr
    have b := q.trans_lt (Nat.mul_lt_mul_of_pos_right u pos)
    unfold V at b
    rw [←pow_mul,←pow_add,show e+2*e*2=5*e by omega] at b
    exact b
  have low : m≤e := (Nat.le_div_iff_mul_le (by omega : 0<256*k)).mpr (by omega)
  have high : 256*e≤n/k := by
    apply (Nat.le_div_iff_mul_le p).mpr
    rw [show 256*e*k=e*(256*k) by ring]
    exact Nat.div_mul_le_self ..
  have tag := Contest.cost M (elapsed M T n)
  unfold m at low
  unfold spare
  omega

theorem wide_fixed (collapse : Complexity.P=Complexity.NP) (p : 0<k) :
    ∃ (j : ℕ) (M : TM j) (T : ℕ → ℕ) (c : ℕ), Fixed j M T c ∧
      ∃ N, ∀ n≥N, n-n/k≤spare M T n := by
  obtain ⟨K,B,pos,_,build⟩ := Expand.uniform (padded collapse)
  let c := (256*k)*K
  have good : 0<c := Nat.mul_pos (by omega) pos
  obtain ⟨j,M,T,upper,mask,h⟩ := build c good
  rw [Contest.cast] at h
  have gentle := Growth.expand pos (Nat.mul_le_mul_right K (by omega : 256≤256*k)) upper
  exact ⟨j,M,T,c,⟨good,h,mask,gentle,gather M mask h gentle (exceeds c good)⟩,
    label_estimate M p (clock_estimate p pos rfl upper)⟩

end
end CoastlineQ.Own.Origin
