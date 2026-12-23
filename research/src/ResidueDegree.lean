import ResidueGates

/-! Adaptive oracle access on the actual clock. A conditional branch
is an exact algebraic multiplexer on the common good set. Degrees
add along time, regardless of how many different queries the branches
issue or whether the program reads and keeps every input bit. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}
open Smolensky
variable {N L d : ℕ}

open OracleCompile (Code)
open OracleControl (tick)
abbrev Samples (N : ℕ) := Finset (BitString N)
def fits (E : Samples N) (d : ℕ) (v : BitString N → Bool) :=
  ∃ p∈lowDegree N d, ∀ x∉E, p x=bitVal (v x)

variable {E F : Samples N} {P Q R : BitString N → Bool} {c r k : ℕ}

theorem fits.const (E : Samples N) (d : ℕ) (b : Bool) : fits E d (fun _ => b) :=
  ⟨_,const_mem_lowDegree d (bitVal b),fun _ _ => rfl⟩
theorem fits.var (E : Samples N) (d : ℕ) (h : 1≤d) (i : Fin N) :
    fits E d (fun x => x i) :=
  ⟨_,mem_lowDegree_of_le (bitVal_mem_lowDegree i) h,fun _ _ => rfl⟩
theorem fits.weaken (a : fits E d P) (b : E⊆F) (l : d≤c) : fits F c P := by
  obtain ⟨p,m,h⟩ := a
  exact ⟨p,mem_lowDegree_of_le m l,fun x t => h x (fun v => t (b v))⟩

theorem fits.branch (a : fits E c P) (b : fits E d Q) (j : fits E d R) :
    fits E (d+c) (fun x => if P x then Q x else R x) := by
  obtain ⟨t,h,l⟩ := a
  obtain ⟨f,u,z⟩ := b
  obtain ⟨g,m,r⟩ := j
  have p := mul_mem_lowDegree (Submodule.sub_mem _ u m) h
  refine ⟨(f-g)*t+g,Submodule.add_mem _ p (mem_lowDegree_of_le m (Nat.le_add_right d c)),?_⟩
  intro x n
  simp only [Pi.add_apply,Pi.mul_apply,Pi.sub_apply,l _ n,z _ n,r _ n]
  cases P x <;> simp [bitVal]

def window (A : BitString N → BooleanOracle) (E : Samples N) (d L : ℕ) :=
  ∀ z : W, z.length≤L → fits E d (fun x => A x z)
variable {O : BitString N → BooleanOracle}

theorem machine (q : window O E d L) (C : Code r k) (t : ℕ)
    (s : OracleCfg r (Fin k)) (l : s.query.head+t≤L) :
    fits E (t*d) (fun x => tick C (O x) t s) := by
  induction t generalizing s with
  | zero => exact fits.const _ _ _
  | succ t ih =>
    have left (b) := ih (C.advance s b) (by have := OracleControl.advance_bound C b s;omega)
    have h := q s.query.oracleQuery (by rw [Tape.length_oracleQuery];omega)
    have e : (fun x => tick C (O x) (t+1) s) = fun x =>
        if O x s.query.oracleQuery then tick C (O x) t (C.advance s true)
        else tick C (O x) t (C.advance s false) := by
      funext x
      rw [tick]
      cases O x s.query.oracleQuery <;> rfl
    rw [e,Nat.succ_mul]
    exact h.branch (left true) (left false)

theorem verifier (q : window O E d L) (s : size D x≤L) (i : Fin (tests D x).card) :
    fits E (L*d) (fun y => columns (O y) D x i) := by
  have t := (valid D x i).trans s
  let c := D.verifier.code
  let u := OracleCfg.init (n:=D.verifier.tapes) c.start (row D x i)
  have f := machine q c (OracleControl.time D.verifier (row D x i).length) u
    (by change 0+_≤L;simpa using t)
  exact f.weaken (Subset.refl _) (Nat.mul_le_mul_right _ t)

end
end KnotRoundTrip.Next.Residue
