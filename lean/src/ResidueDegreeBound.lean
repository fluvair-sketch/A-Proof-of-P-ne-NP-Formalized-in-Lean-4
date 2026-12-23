import ResidueWindow

/-! Simultaneous approximation for any fixed polynomial range of
query lengths. A radius n is successively squared, while the degree
only picks up a polynomial factor per layer. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}
open Smolensky
variable {N L d : ℕ}

variable {Y : BitString N → BooleanOracle} {m ℓ M : ℕ}

theorem matching (a : ∀ w : W, w.length<m → B w=C w) (t : z.length≤m+1) :
    close U B z=close U C z := by
  induction z using (measure (fun w : W => w.length)).wf.induction with
  | h z ih =>
    rw [open_at,open_at,shrink (A:=close U B) (C:=close U C) U B z
      (fun w p => ih w p (p.le.trans t))]
    rcases z with _|⟨(_|_),_|⟨(_|_),w⟩⟩ <;> first | rfl | exact a _ (by simp at t;omega)

def frozen (m : ℕ) (Y : BitString N → BooleanOracle) :=
  ∀ z : W, z.length<m → ∀ a b, Y a z=Y b z

theorem initial (t : frozen m Y) (U : BooleanOracle) (M : ℕ) :
    window (family U Y) ∅ 1 (min m M) := by
  intro z l
  let u : BitString N := fun _ => false
  have e : (fun x => family U Y x z)=fun _ : BitString N => family U Y u z := by
    funext x
    exact matching (m:=m) (fun w h => t w h _ _) (by omega)
  rw [e];exact fits.const _ _ _

theorem iterate (a : good Y) (c : frozen m Y) (U : BooleanOracle)
    (p : 1≤M) (l : 1≤ℓ) (k : ℕ) :
    ∃ E : Samples N, E.card*2^ℓ≤k*fee M N ∧
      window (family U Y) E (rate M ℓ^k) (min (m^(2^k)) M) := by
  induction k with
  | zero =>
    refine ⟨∅,by simp,?_⟩
    rw [pow_zero,pow_zero,pow_one];exact initial c _ _
  | succ k ih =>
    obtain ⟨E,e,q⟩ := ih
    have r : 1≤rate M ℓ := Nat.mul_pos (Nat.mul_pos (by decide) l) p
    obtain ⟨F,v,h⟩ := step a q (Nat.one_le_pow _ _ r) p l
    refine ⟨F,?_,?_⟩
    · rw [Nat.succ_mul];omega
    rw [pow_succ' (rate M ℓ),pow_succ 2,pow_mul,pow_two]
    exact h

def trials (M k : ℕ) := M+1+(k+3)

theorem fraction {E : Samples N} {k : ℕ}
    (b : E.card*2^trials M k≤k*fee M N) : 8*E.card≤2^N := by
  have a : 8*k≤2^(k+3) := by
    rw [pow_add,Nat.mul_comm]
    exact Nat.mul_le_mul_right 8 Nat.lt_two_pow_self.le
  have t : 0<2^(M+1)*2^(k+3) := by positivity
  apply Nat.le_of_mul_le_mul_right _ t
  calc
    _ = 8*(E.card*2^trials M k) := by rw [trials,pow_add];ring
    _ ≤ 8*(k*fee M N) := Nat.mul_le_mul_left _ b
    _ = (8*k)*(2^N*2^(M+1)) := by unfold fee;ring
    _ ≤ 2^(k+3)*(2^N*2^(M+1)) := Nat.mul_le_mul_right _ a
    _ = _ := by ring

end
end KnotRoundTrip.Next.Residue
