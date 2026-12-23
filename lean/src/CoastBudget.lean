import CoastReal
import Complexitylib.Encoding.Pairing
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Keep the compact packet and the long execution separate.
Fixed k=2. The invoice includes every terminated unary parent
index. A row can be an arbitrary bit string, not necessarily
well-formed and not restricted to the true trace. -/
namespace KnotRoundTrip.Next.Coast.Native
open Complexity Complexity.TM Complexity.CircuitCode
open scoped Classical
noncomputable section
variable {k t j w d B T : ℕ} {raw : TMDesc}

def radius (desc total : Bits) :=
  max 2 (max (desc.length+1) (max (total.length+1) ((pair desc total).length+1)))
def exponent (desc total : Bits) := radius desc total+(pair desc total).length+1
def clock (u : ℕ) (desc total : Bits) := max (u+1) (exponent desc total+1)
def limit (N : ℕ) := N*Nat.sqrt N/14

theorem original_width {desc total : Bits} (u : ℕ) (h : u≤desc.length) :
    let N := (pair desc total).length
    radius desc total=N+1 ∧ exponent desc total=2*N+2 ∧
    clock u desc total=2*N+3 ∧ width (clock u desc total)=14*N+27 ∧
    trialBitLength 2 (clock u desc total)=14*N+33 := by
  simp only [radius,exponent,clock,width,trialBitLength,pair_length]
  omega

theorem invoice {N s k : ℕ} (a : 32≤s) (u : s*s≤N) (v : 0<k) (b : 14*k≤N*s) :
    Table.charge (14*N+27) k ≤ N^3 := by
  let G := 7*k-6
  have l : 32*N≤N*s := by rw [Nat.mul_comm 32];exact Nat.mul_le_mul_left _ a
  have n : 1024≤N := le_trans (Nat.mul_le_mul a a) u
  have low : G+1≤2*G := by unfold G;omega
  have r : 2*G≤N*s := by unfold G;omega
  have e : 2*(14*N+27+G)+7 ≤ 2*(N*s) := by omega
  calc
    Table.charge (14*N+27) k
       = G+1+G*(2*(14*N+27+G)+5) := rfl
    _ ≤ 2*G+G*(2*(14*N+27+G)+5) := Nat.add_le_add_right low _
    _ = G*(2*(14*N+27+G)+7) := by ring
    _ ≤ G*(2*(N*s)) := Nat.mul_le_mul_left _ e
    _ = 2*G*(N*s) := by ring
    _ ≤ N*s*(N*s) := Nat.mul_le_mul_right _ r
    _ = N*N*(s*s) := by ring
    _ ≤ N*N*N := Nat.mul_le_mul_left _ u
    _ = N^3 := by ring

theorem fee {N : ℕ} (h : 1024≤N) :
    0<limit N ∧ Table.charge (14*N+27) (limit N)≤N^3 := by
  have l : 32≤Nat.sqrt N := Nat.le_sqrt.mpr h
  have m : 0<limit N := by
    have u := Nat.mul_le_mul h l
    unfold limit;omega
  exact ⟨m,invoice l (Nat.sqrt_le _) m (Nat.mul_div_le _ _)⟩

theorem small {N : ℕ} {c : Cfg 1 raw.toTM.Q} (h : Negative raw w d c)
    (state : ℕ → Option raw.toTM.Q) (n : 1024≤N) (a : w=2*N+3)
    (S : Finset Bits) (b : S.card≤limit N) :
    ∃ C : RawCircuit, C.WellFormed (width w) ∧ C.encode.length≤N^3 ∧
      ∀ r∈S, clears raw w d c state C r := by
  obtain ⟨l,v⟩ := fee n
  obtain ⟨C,p,q,t⟩ := finite h state S l b
  rw [show width w=14*N+27 by unfold width;omega] at q
  exact ⟨C,p,q.trans v,t⟩

def Blacklist (raw : TMDesc) (w d N : ℕ) (c : Cfg 1 raw.toTM.Q)
    (state : ℕ → Option raw.toTM.Q) (S : Finset Bits) :=
  ∀ C : RawCircuit, C.WellFormed (width w) → C.encode.length≤N^3 →
    ∃ r∈S, ¬clears raw w d c state C r

theorem many {N : ℕ} {c : Cfg 1 raw.toTM.Q} (h : Negative raw w d c)
    (state : ℕ → Option raw.toTM.Q) (n : 1024≤N) (a : w=2*N+3)
    {S : Finset Bits} (b : Blacklist raw w d N c state S) : limit N<S.card := by
  by_contra! t
  obtain ⟨C,p,q,u⟩ := small h state n a S t
  obtain ⟨r,y,f⟩ := b C p q
  exact f (u r y)
end
end KnotRoundTrip.Next.Coast.Native
