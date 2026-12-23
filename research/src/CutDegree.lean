import CutResult

/-! Every polynomially clocked correct decider would expose the
true trajectory and a later spurious write on the original row
set up to any fixed exponent strictly below 3/2. -/
namespace KnotRoundTrip.Next.Shore.Cut
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open CoastlineQ.NativeJoin (prior prior_at heads_available Loc Old)
open scoped Classical
noncomputable section
variable {P : Packet} {j t u H n k B G : ℕ} {r : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}
  {A : BoolInv 2 P.D.toTM.Q} {C : RawCircuit}

variable {F : Verdict.Rule P.D.toTM}

open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc uniformCompactDomain_own)
open Verdict (pack rule)
variable {D : TM k} {pad : ℕ} {S : Finset Bits}

variable {T U : ℕ → ℕ} {b : ℕ}
theorem eventually_paid (X : TMDesc) (h : Slim.small T) :
    ∃ m, ∀ n≥m, ready X n (T n) := by
  obtain ⟨C,d,q,t,p,v⟩ := h
  let A := 2*(coef X)^2
  obtain ⟨l,g⟩ := Level.absorb (A^q*C) (2*q+d)
  refine ⟨max (max t l) (2^X.w),fun n r => ?_⟩
  obtain ⟨e,s⟩ := max_le_iff.mp r
  have pos : 0<n := lt_of_lt_of_le (Nat.two_pow_pos X.w) s
  have a := v n (max_le_iff.mp e).1
  have h := g n (max_le_iff.mp e).2
  have w : n+T n+1≤Slim.scale n (T n) := by unfold Slim.scale;omega
  refine ⟨s,?_⟩
  have u : (A*(n.size+1)^2*(Slim.scale n (T n))^2)^q ≤ (n^3)^q := by
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      _ = A^q*(n.size+1)^(2*q)*(n*(Slim.scale n (T n))^(2*q)) := by
        rw [Nat.mul_pow,Nat.mul_pow,←Nat.pow_mul,←Nat.pow_mul];ring
      _ ≤ A^q*(n.size+1)^(2*q)*(C*(n.size+1)^d*n^(3*q)) :=
        Nat.mul_le_mul_left _ a
      _ = A^q*C*(n.size+1)^(2*q+d)*n^(3*q) := by rw [Nat.pow_add];ring
      _ ≤ n*n^(3*q) := Nat.mul_le_mul_right _ h
      _ = _ := by rw [Nat.pow_mul]
  have y := (Nat.pow_le_pow_iff_left p.ne').mp u
  refine le_trans ?_ y
  rw [Nat.mul_pow,Nat.mul_pow,show A=2*(coef X)^2 from rfl,←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w 2)

theorem initial_segment (d : D.DecidesInTime Q U) (t : BigO U (·^b)) (s : Slim.small T) :
    ∃ cut, ∀ pad≥cut, obstruction D pad (T (page D pad).length) := by
  obtain ⟨z,p⟩ := cofinal d t
  obtain ⟨n,u⟩ := eventually_paid (fixedNativeDesc D) s
  refine ⟨max z (2^n),fun pad h => ?_⟩
  obtain ⟨v,w⟩ := max_le_iff.mp h
  exact assemble (p pad v).1 (p pad v).2 (u _ (Stretch.grows D _ _ w))

theorem order (d : D.DecidesInTime Q U) (t : BigO U (·^b))
    {α : ℝ} (a : α<3/2) (h : Slim.Time T α) :
    ∃ cut, ∀ pad≥cut, obstruction D pad (T (page D pad).length) :=
  initial_segment d t (Slim.integer_bound a h)

end
end KnotRoundTrip.Next.Shore.Cut
