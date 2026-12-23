import VLBoxLift
import VLArithmeticGap

/-!
Use seventeen passive coordinates also in the high-ratio construction.
The base is 17+2(k+1)^n and the excess for a positive verifier is k^n.
All parameters are explicit; the sufficient bit precision is polynomial.
-/
namespace VerifierLift.Lattice
noncomputable section
open scoped Classical
variable {n k q : ℕ}

abbrev Layout (n k : ℕ) := Port (Fin 17) (Big n k)
def dim (n k : ℕ) := 17+2*(k+1)^n
def bits (n k : ℕ) := 4*(n*k+5)+9+(n*k+1)*(n*k)
def lengthAt (t n : ℕ) := 10*t*n

theorem card_big (n k : ℕ) : Fintype.card (Big n k) = (k+1)^n := by
  simp [Big]
theorem card_layout (n k : ℕ) : Fintype.card (Layout n k) = dim n k := by
  simp only [Layout,Port,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,
    card_big,Fintype.card_bool,dim]
  ring

theorem full_card (n k : ℕ) : (Finset.univ : Finset (Small n k)).card=k^n := by
  simp [Small]

theorem safe (h : bits n k ≤ q) : Safe (dim n k) (bound n k) q := by
  have step : (k+1)^n ≤ (2:ℕ)^(n*k) := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_two_pow_self) _
  have d : dim n k ≤ 2^(n*k+5) := by
    rw [dim,pow_add]
    have p := Nat.one_le_pow (n*k) 2 (by decide)
    norm_num
    omega
  have m : (k+1)^n + 1 ≤ 2^(n*k+1) := by
    rw [pow_succ]
    have p := Nat.one_le_pow (n*k) 2 (by decide)
    omega
  have bh : bound n k ≤ 2^((n*k+1)*(n*k)) := by
    rw [bound,pow_mul 2 (n*k+1) (n*k)]
    exact Nat.pow_le_pow_left m _
  have safeBase := Loop.enough (n*k+5)
  unfold Pencil.Safe at safeBase
  unfold Safe
  have first := (Nat.mul_le_mul_left 4
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 3 d) 4)).trans safeBase
  refine (Nat.mul_le_mul first bh).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) h

theorem shells (n k : ℕ) : (k+1)^(n+1) ≤ k^(n+1)+(n+1)*(k+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = k*(k+1)^(n+1)+(k+1)^(n+1) := by ring
      _ ≤ k*(k^(n+1)+(n+1)*(k+1)^n)+(k+1)^(n+1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
      _ = k^(n+1+1)+(n+1)*(k+1)^n*k+(k+1)^(n+1) := by ring
      _ ≤ k^(n+1+1)+(n+1)*(k+1)^n*(k+1)+(k+1)^(n+1) := by
        gcongr
        omega
      _ = _ := by ring

/-- Ratio at least (3t-1)/(2t), written without division. -/
theorem ratio (t n : ℕ) (ht : 1≤t) :
    let k := lengthAt t (n+1)
    (3*t-1)*dim (n+1) k ≤ 2*t*(dim (n+1) k+k^(n+1)) := by
  let k := lengthAt t (n+1)
  have shell := Nat.mul_le_mul_left (2*t) (shells n k)
  have coeff : 17*t ≤ 17*t*((n+1)*(k+1)^n) :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have room : 17*t*((n+1)*(k+1)^n) + 2*t*((n+1)*(k+1)^n) ≤
      2*(k+1)^(n+1) := by
    calc
      _ = 19*t*(n+1)*(k+1)^n := by ring
      _ ≤ 2*k*(k+1)^n := by
        apply Nat.mul_le_mul_right
        unfold k lengthAt
        nlinarith
      _ ≤ 2*(k+1)*(k+1)^n := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.le_succ _))
      _ = _ := by ring
  change (3*t-1)*dim (n+1) k ≤ _
  rw [Nat.sub_mul]
  unfold dim
  rw [Nat.mul_add (2*t)] at shell
  apply Nat.sub_le_iff_le_add.mpr
  change 3*t*(17+2*(k+1)^(n+1)) ≤ 2*t*(17+2*(k+1)^(n+1)+k^(n+1)) + 1*(17+2*(k+1)^(n+1))
  nlinarith only [shell,coeff,room]

def full (k : ℕ) (V : Cube n → Prop) : Tensor (Layout n k) Pencil.Tri :=
  Pencil.encode (Fin 17) (table V (Finset.univ : Finset (Small n k)))

def amount (k : ℕ) (V : Cube n → Prop) :=
  dim n k + if ∃ w, V w then k^n else 0

theorem formula (k : ℕ) (V : Cube n → Prop) :
    (full k V Pencil.c).rank=dim n k ∧
    IsLeast {m | Width (full k V) m} (amount k V) ∧
    ∀ q, bits n k ≤ q → IsLeast {m | Pay (full k V) q m} (q*amount k V) := by
  obtain ⟨_,rank,price⟩ := exact_box (D:=Fin 17) V (Finset.univ : Finset (Small n k))
  have at' : Fintype.card (Port (Fin 17) (Big n k))=dim n k := card_layout _ _
  rw [at',used,full_card] at rank price
  exact ⟨(Pencil.unipotent _).2.trans at',rank,fun _ hi => price _ (safe hi)⟩

theorem single (V : Cube 0 → Prop) :
    (full 1 V Pencil.c).rank=19 ∧ IsLeast {m | Width (full 1 V) m}
      (19+if ∃ w, V w then 1 else 0) :=
  ⟨(formula 1 V).1,(formula 1 V).2.1⟩

end
end VerifierLift.Lattice
