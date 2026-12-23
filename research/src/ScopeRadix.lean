import ScopeDomain

/-! Each odd coordinate asks a three-position question. The last question asks for two conflicting values of one coordinate, so its true value is never extendible. No old width field is added. -/
namespace KnotRoundTrip.Next.Scope
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open BarrierRoundTrip.Stars (W)
variable {n m i j k : ℕ} {φ ψ : CNF} {u v a : TotalAssignment} {z x : W}

def digit (i : Mark n) := 2*i.1.val+i.2.toNat
def invert (i : Mark n) : Mark n := (i.1,!i.2)
theorem digit_lt (i : Mark n) : digit i<2*n := by
  unfold digit;cases h : i.2 <;> simp <;> omega
theorem digit_inj : Function.Injective (digit (n:=n)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  cases a <;> cases b <;> simp [digit] <;> omega
theorem invert_inj : Function.Injective (invert (n:=n)) := by
  rintro ⟨i,a⟩ ⟨j,b⟩
  simp [invert]

def pack (r i j : ℕ) := i+r*j
theorem pack_lt {r q : ℕ} (a : i<r) (b : j<q) : pack r i j<r*q := by
  have h := Nat.mul_le_mul_left r (show j+1≤q from b)
  rw [Nat.mul_succ] at h
  unfold pack;omega
theorem pack_inj {r i j k l : ℕ} (a : i<r) (b : k<r)
    (e : pack r i j=pack r k l) : i=k ∧ j=l := by
  have h : j=l := by
    unfold pack at e
    rcases lt_trichotomy j l with h|h|h
    · have t := Nat.mul_le_mul_left r (show j+1≤l from h)
      rw [Nat.mul_succ] at t
      omega
    · exact h
    have t := Nat.mul_le_mul_left r (show l+1≤j from h)
    rw [Nat.mul_succ] at t
    omega
  subst l
  exact ⟨Nat.add_right_cancel e,rfl⟩
def index (t : Probe n) :=
  pack (2*n) (digit t.1) (pack (2*n) (digit (invert t.2.1)) (digit t.2.2))
def volume (n : ℕ) := 2*((2*n)*((2*n)*(2*n)))
def site (t : Probe n) := 2*index t+1
theorem below (t : Probe n) : site t<volume n := by
  have k := pack_lt (digit_lt t.1) (pack_lt (digit_lt (invert t.2.1)) (digit_lt t.2.2))
  change index t<_ at k
  unfold volume site
  omega
theorem site_inj : Function.Injective (site (n:=n)) := by
  intro a b v
  have r : index a=index b := by unfold site at v;omega
  obtain ⟨i,p⟩ := pack_inj (digit_lt _) (digit_lt _) r
  obtain ⟨j,k⟩ := pack_inj (digit_lt _) (digit_lt _) p
  exact Prod.ext (digit_inj i) (Prod.ext (invert_inj (digit_inj j)) (digit_inj k))

def lastPos (p : 0<n) : Fin n := ⟨n-1,by omega⟩
def last (p : 0<n) : Probe n := ((lastPos p,true),(lastPos p,false),(lastPos p,true))
theorem full (p : 0<n) : site (last p)+1=volume n := by
  have a : digit (lastPos p,true)+1=2*n := by simp [digit,lastPos];omega
  have b : invert (lastPos p,false)=(lastPos p,true) := rfl
  simp only [volume,site,index,pack,last,b]
  generalize digit (lastPos p,true) = d at *
  rw [←a];ring
theorem blocked (φ : CNF) (p : 0<n) : ¬reaches φ (last p) := by
  rintro ⟨a,_,t,f,_⟩
  exact Bool.false_ne_true (f.symm.trans t)
theorem space (n : ℕ) : volume n=16*n^3 := by unfold volume;ring
theorem room (n : ℕ) : 2*n≤volume n := by
  rw [space]
  have h : n≤n^3 := Nat.le_self_pow (by decide : 3≠0) n
  omega
theorem strictly : StrictMono volume := by
  intro n m h
  rw [space,space]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left h (by decide)) (by decide)

end
end KnotRoundTrip.Next.Scope
