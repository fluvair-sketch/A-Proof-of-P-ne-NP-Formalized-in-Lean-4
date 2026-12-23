import OwnMacroCost
import OwnScanGuard

/-! Constants in the conversion from source time to physical
duration and to the number of exceptions. They may depend on the
number of source tapes, but not the packet or run. -/
namespace CoastlineQ.Own
open Complexity Complexity.TM Complexity.NTM.SingleTape
open scoped Classical
noncomputable section
namespace Charge

def coef (j : ℕ) := 512*(j+2)^2
def span (j n t : ℕ) := coef j*(n+t+1)
def steps (j n t : ℕ) := coef j*(n+t+1)^2
def mid (j n t : ℕ) := n+1+t+macroBound (j+1) t
def count (j t : ℕ) := t*(256*(j+1+1)^2)

variable {j n t a s b r : ℕ}

theorem estimate (lead : a≤2*n+6) (run : s+1≤t*macroBound (j+1) t)
    (cost : r≤count j t) (post : b≤mid j n t+3*j+10) :
    a+(s+b)≤steps j n t ∧
    a+r+b≤span j n t ∧
    n+1+a+mid j n t+b≤span j n t := by
  have i : a+(s+b)≤(2*n+6)+(t*macroBound (j+1) t+(mid j n t+3*j+10)) := by omega
  have u : a+r+b≤2*n+6+count j t+(mid j n t+3*j+10) := by omega
  have v : n+1+a+mid j n t+b≤n+1+(2*n+6)+mid j n t+(mid j n t+3*j+10) := by omega
  refine ⟨i.trans ?_,u.trans ?_,v.trans ?_⟩
  all_goals simp only [steps,span,coef,count,mid,macroBound] <;> ring_nf <;> omega

theorem pos (j n t : ℕ) : 1≤span j n t := by
  change 0<span j n t
  unfold span coef
  positivity

theorem less (j n t : ℕ) : span j n t≤steps j n t := by
  apply Nat.mul_le_mul_left
  simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos (n+t)) (by decide : 1≤2)

end Charge
end
end CoastlineQ.Own
#print axioms CoastlineQ.Own.Charge.estimate
