import LDegree
import LBurau

/-! Two exact specializations. Among them q=-1 loses the sign of
the commutator but detects every nonzero m in the iterated family.
The initial coefficient is certified by an integral factorization
in z. Outside Lean, z=exp(h)+exp(-h)-2 has leading term h². -/
namespace KnotRoundTrip.Next.JointLink
open Polynomial
noncomputable section

theorem values (m : ℕ) :
    (seq (X : Z) m).eval 0=(m:ℤ) ∧ (seq (X : Z) m).eval (-4)= -((-1:ℤ)^m)*(m:ℤ) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [seq]
  | one => simp [seq]
  | more m ih jh =>
    obtain ⟨a,b⟩ := ih
    obtain ⟨c,d⟩ := jh
    rw [seq]
    simp only [eval_sub,eval_mul,eval_add,eval_X,eval_ofNat,a,b,c,d,Nat.cast_add,Nat.cast_ofNat]
    constructor <;> ring

theorem seed_at (r : ℕ) :
    (seed (X : Z) r).eval (-4)=16^(2^r) := by
  induction r with
  | zero =>
    simp only [seed,eval_neg,eval_mul,eval_pow,eval_X,eval_add,eval_ofNat]
    decide
  | succ r ih =>
    rw [seed,eval_mul,eval_sub,eval_mul,eval_add,eval_X,eval_ofNat,ih,
      show (-4:ℤ)+4=0 by decide,mul_zero,sub_zero,pow_succ,pow_mul,pow_two]

theorem minus (m r : ℕ) :
    (chart m r).eval (-4)=(m:ℤ)^2 * 16^(2^r) := by
  rw [chart,polynomial,eval_add,eval_add,eval_X,eval_ofNat,eval_mul,eval_pow,
    seed_at,(values m).2,mul_pow,neg_sq,← pow_mul,Nat.mul_comm m,pow_mul]
  ring

theorem first_seed (r : ℕ) :
    ∃ f : Z, seed X r=X^(r+2)*f ∧ f.eval 0= -3*(-4:ℤ)^r := by
  induction r with
  | zero =>
    refine ⟨-(X+3),by rw [seed];ring,?_⟩
    rw [eval_neg,eval_add,eval_X,eval_ofNat];decide
  | succ r ih =>
    obtain ⟨f,g,v⟩ := ih
    refine ⟨f*(X^(r+1)*f-(X+4)),?_,?_⟩
    · rw [seed,g];ring
    rw [eval_mul,eval_sub,eval_mul,eval_pow,eval_add,eval_X,eval_ofNat,v,zero_pow
      (Nat.succ_ne_zero _),pow_succ (-4:ℤ)]
    ring

theorem initial (m r : ℕ) :
    ∃ f : Z, chart m r-(X+4)=X^(r+2)*f ∧ f.eval 0= -3*(-4:ℤ)^r*(m:ℤ)^2 := by
  obtain ⟨f,g,v⟩ := first_seed r
  refine ⟨(seq X m)^2*f,?_,?_⟩
  · rw [chart,polynomial,g];ring
  rw [eval_mul,eval_pow,(values m).1,v];ring

theorem eighth (m : ℕ) :
    ∃ f : Z, chart m 2-(X+4)=X^4*f ∧ f.eval 0= -48*(m:ℤ)^2 := by
  obtain ⟨f,g,v⟩ := initial m 2
  exact ⟨f,g,by rw [v];ring⟩

theorem readout (m r : ℕ) :
    (chart m r).eval (-4)=value (-1:ℤ) (-1) m r ∧
    (value (-1:ℤ) (-1) m r=0 ↔ m=0) := by
  have t := formula (show (-1:ℤ)*(-1)=1 by decide) m r
  have a := mapped (evalRingHom (R:=ℤ) (-4)) X m r
  rw [coe_evalRingHom,eval_X] at a
  have e : (chart m r).eval (-4)=value (-1:ℤ) (-1) m r :=
    a.trans t.symm
  refine ⟨e,?_⟩
  rw [←e,minus]
  have q : (16:ℤ)^(2^r) ≠ 0 := pow_ne_zero _ (by decide)
  simp [q]

end
end KnotRoundTrip.Next.JointLink
