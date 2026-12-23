import MStep

/-! A local state bound for the exact simulation. All statements are
at a fixed length. The input head can still range over blank cells.
Only the original writable tapes and their heads enter the alphabet. -/
namespace KnotRoundTrip.Next.Multiple
open Complexity
open PNP.ClockBridge
open PNP.TriangleSimulation (orbit)
open scoped Classical
noncomputable section

variable {n S T : ℕ} {M : TM n} {x : List Bool}
def exponent (M : TM n) (S : ℕ) := Fintype.card M.Q + 3*(S+2)*(n+1)
theorem width (M : TM n) (S : ℕ) :
    (single M S).states+1 ≤ 2^exponent M S := by
  let q := Fintype.card M.Q
  let L := S+2
  let u := L*4^L
  have pos : 0<u^(n+1) := Nat.pow_pos (Nat.mul_pos (by unfold L;omega) (Nat.pow_pos (by decide)))
  have e : u ≤ 2^(3*L) := by
    apply (Nat.mul_le_mul_right (4^L) (Nat.lt_two_pow_self (n:=L)).le).trans
    rw [show 3*L=L+2*L by omega,pow_add (2:ℕ) L (2*L),pow_mul (2:ℕ) 2 L];exact le_rfl
  rw [capacity,exponent,pow_add (2:ℕ) (Fintype.card M.Q)]
  change q*u^(n+1)+1≤2^q*2^(3*L*(n+1))
  rw [pow_mul (2:ℕ) (3*L)]
  calc
    _ ≤ (q+1)*u^(n+1) := by rw [Nat.add_mul,one_mul];omega
    _ ≤ _ := Nat.mul_le_mul Nat.lt_two_pow_self (Nat.pow_le_pow_left e _)

theorem aligned (h : ∀ c, M.reaches (M.initCfg x) c → c.WithinDecisionSpace x.length S)
    {c c' : Cfg n M.Q} {z : (single M S).Config} {t : ℕ}
    (prev : M.reaches (M.initCfg x) c) (p : Align M S c z) (e : M.reachesIn t c c') :
    Align M S c' (orbit (single M S).next t z) := by
  induction e generalizing z with
  | zero => exact p
  | step a _ ih =>
    have now := matches_step p (h _ prev) a
    exact ih (Relation.ReflTransGen.tail prev a) now

theorem simulation (h : ∀ c, M.reaches (M.initCfg x) c → c.WithinDecisionSpace x.length S)
    {c : Cfg n M.Q} {t : ℕ} (step : M.reachesIn t (M.initCfg x) c) (ok : M.halted c) :
    (single M S).result
      (orbit (single M S).next t ((single M S).start x)).control=
      some (decide (c.output.cells 1=Γ.zero)) :=
  terminal (aligned h .refl (initial _ _ _) step) ok

variable {B U : ℕ → ℕ} {L : Language}

theorem local_step (h : M.DecidesInTimeSpace L B U) (r : ℕ) (w : List Bool)
    (size : w.length=r) :
    let P := single M (U r)
    ∃ t≤B r, P.result (orbit P.next t (P.start w)).control = some (decide (w∉L)) := by
  subst r
  obtain ⟨c,t,l,a,b,p,q⟩ := h.2 w
  refine ⟨t,l,(simulation (h.1 w) a b).trans ?_⟩
  by_cases yes : w∈L
  · simp [yes,p yes]
  simp [yes,q yes]

/-- Every printed input at this length has an exact physical trace
with this same controller. The exponent is a bound in bits, not a
hypothesis on which states an arbitrary TM was programmed to visit. -/
theorem fixed_length (h : M.DecidesInTimeSpace L B U) (r : ℕ) :
    ∃ P : OneHead, P.states+1≤2^exponent M (U r) ∧
    ∀ w : List Bool, w.length=r →
    ∃ t≤B r, P.result (orbit P.next t (P.start w)).control = some (decide (w∉L)) :=
  ⟨_,width M (U r),local_step h r⟩
end
end KnotRoundTrip.Next.Multiple
