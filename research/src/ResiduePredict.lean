import ResidueSlack

/-! For the simultaneous lower bound, a competitor gets to choose
one codeword per length. The codeword can name a verifier, a fixed
FP preprocessor of the whole (input,advice) pair and arbitrary advice.
Code indices need not be efficiently decodable: this is an upper
envelope of the machines, not a universal simulation-time claim. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}

open OracleControl (time tick serial)
open BoxParity (Point)
variable {n : ℕ}

def input (D : Spec) (x a : W) := D.pre.val (pair x a)
def run (D : Spec) (n : ℕ) (A : BooleanOracle) (x a : W) :=
  tick D.verifier.code A (min (time D.verifier (input D x a).length) (budget n))
    (OracleCfg.init D.verifier.code.start (input D x a))
def guess (n : ℕ) (A : BooleanOracle) (c x : W) :=
  if h : ∃ D, serial D=(pairFst c).length then
    run h.choose n A x (pairSnd c)
  else false

def descriptor (D : Spec) (a : W) := pair (List.replicate (serial D) true) a
def options (n : ℕ) := upto (quota n-1)

theorem option {c : W} : c∈options n ↔ c.length<quota n := by
  have j : 0<quota n := by unfold quota;positivity
  rw [options,member];omega
theorem cap (n : ℕ) : (options n).card≤2^quota n := by
  have v : 0<quota n := by unfold quota;positivity
  exact (capacity _).trans (Nat.pow_le_pow_right (by decide) (by omega))

theorem named (D : Spec) (n : ℕ) (x a : W) :
    guess n A (descriptor D a) x=run D n A x a := by
  have h : ∃ E, serial E=(pairFst (descriptor D a)).length :=
    ⟨D,by simp [descriptor]⟩
  have j : h.choose=D := OracleControl.serial_inj (h.choose_spec.trans (by simp [descriptor]))
  rw [guess,dite_eq_left h,j,descriptor,pairSnd_pair]

theorem exact (D : Spec) (x a : W)
    (t : time D.verifier (input D x a).length≤budget n) :
    guess n A (descriptor D a) x=test D.verifier A (input D x a) := by
  rw [named,run,min_eq_left t];rfl

def reads (U B : BooleanOracle) (n : ℕ) (c : W) (i : Fin (R n)) (y : Data n) :=
  guess n (family U (vary B n) y) c (word n i)
def failure (n : ℕ) (A : BooleanOracle) (c : W) :=
  (univ : Finset (Fin (R n))).filter fun i =>
      guess n A c (word n i)≠odd A (word n i)
def hard (n : ℕ) (A : BooleanOracle) :=
  ∀ c∈options n, R n < 8*(failure n A c).card

theorem mistake (y : Data n) (c : W) :
    failure n (family U (vary B n) y) c = BoxParity.wrong (reads U B n c) y := by
  ext i
  rw [failure,BoxParity.wrong,mem_filter,mem_filter,row_parity];rfl

theorem uniform (U B : BooleanOracle) (h : ripe n) :
    ∃ E : Samples (R n*S n), 2^(n+4)*E.card≤2^(R n*S n) ∧
      ∀ c : W, ∀ i, fits E (degree n) (reads U B n c i) := by
  obtain ⟨E,t,v⟩ := precision U B h
  refine ⟨E,t,fun c i => ?_⟩
  unfold reads
  by_cases p : ∃ D, serial D=(pairFst c).length
  · simp only [guess,dite_eq_left p]
    let D := p.choose
    let u := input D (word n i) (pairSnd c)
    let j := min (time D.verifier u.length) (budget n)
    let z := OracleCfg.init (n:=D.verifier.tapes) D.verifier.code.start u
    have l : j≤budget n := min_le_right _ _
    have k := machine v D.verifier.code j z (by change 0+j≤_;omega)
    exact k.weaken (Subset.refl _) (Nat.mul_le_mul_right _ l)
  simp only [guess,dite_eq_right p]
  exact fits.const _ _ _

end
end KnotRoundTrip.Next.Residue
