import SlimDegree

/-! This file checks the numerical implications of simulation.
It does not postulate a theorem implementing the two-tape
simulator. See the accompanying mathematical argument. -/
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
variable {T V : ℕ → ℕ}

def overhead (T V : ℕ → ℕ) :=
  ∃ C k m : ℕ, ∀ n≥m, scale n (V n)≤C*(n.size+1)^k*scale n (T n)

theorem preserved (s : small T) (v : overhead T V) : small V := by
  obtain ⟨A,d,r,m,h,l⟩ := s
  obtain ⟨B,k,t,y⟩ := v
  refine ⟨B^(2*r)*A,k*(2*r)+d,r,max m t,h,fun n a => ?_⟩
  obtain ⟨b,c⟩ := max_le_iff.mp a
  calc
    _ ≤ n*(B*(n.size+1)^k*scale n (T n))^(2*r) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (y _ c) _)
    _ = (B*(n.size+1)^k)^(2*r)*(n*(scale n (T n))^(2*r)) := by rw [Nat.mul_pow];ring
    _ ≤ (B*(n.size+1)^k)^(2*r)*(A*(n.size+1)^d*n^(3*r)) := Nat.mul_le_mul_left _ (l _ b)
    _ = _ := by rw [Nat.mul_pow,←Nat.pow_mul,Nat.pow_add];ring

def twoTapes (T : ℕ → ℕ) := ∃ (M : TM 1) (V : ℕ → ℕ), decides M V ∧ overhead T V

theorem boundary (h : twoTapes T) : ¬small T := by
  obtain ⟨M,V,d,r⟩ := h
  exact fun s => impossible M d (preserved s r)

theorem at_most_square (s : small T) :
    ∃ n₀, ∀ n≥n₀, scale n (T n)≤n^2 := by
  obtain ⟨C,d,r,m,p,q⟩ := s
  obtain ⟨l,u⟩ := log_poly_eventually_linear (2*C) d
  refine ⟨max l m+1,fun n v => ?_⟩
  have g := u n (by omega)
  rw [Nat.mul_assoc] at g
  have a : C*(n.size+1)^d≤n := by omega
  have h : 0<n := by omega
  have b : (scale n (T n))^(2*r) ≤ n^(3*r) := Nat.le_of_mul_le_mul_left
    ((q n (by omega)).trans (Nat.mul_le_mul_right _ a)) h
  have e : 0<2*r := by omega
  refine (Nat.pow_le_pow_iff_left e.ne').mp (b.trans ?_)
  rw [←Nat.pow_mul];exact Nat.pow_le_pow_right h (by omega)

def logSimulation (T : ℕ → ℕ) :=
  ∃ (M : TM 1) (V : ℕ → ℕ) (C m : ℕ), decides M V ∧ ∀ n≥m,
    scale n (V n)≤C*(scale n (T n))*(Nat.size (scale n (T n))+1)

theorem standard (h : logSimulation T) : ¬small T := by
  intro s
  obtain ⟨n₀,q⟩ := at_most_square s
  obtain ⟨M,V,C,m,p,u⟩ := h
  refine boundary (T:=T) ⟨M,V,p,2*C,1,max m n₀,?_⟩ s
  intro n b
  have l := q n (by omega)
  have e : Nat.size (scale n (T n))≤2*n.size := by
    apply Nat.size_le.mpr
    rw [Nat.mul_comm,Nat.pow_mul]
    exact l.trans_lt (Nat.pow_lt_pow_left (Nat.lt_size_self n) (by decide))
  calc
    _ ≤ _ := u n (by omega)
    _ ≤ C*scale n (T n)*(2*(n.size+1)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

end
end KnotRoundTrip.Next.Shore.Slim
