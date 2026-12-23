import ReplayBridge
import Seam
import SelfAudit
import AuditMatrix

/-!
# Self-interrogation and the two real bills

All results are independent of the research admission. A bypass concerns one
actual circuit. Recovering several of its internal functions from a different
implementation is a separate hypothesis, not a consequence of computing its
final answer. The witness set of a gate consists of inputs where flipping the
gate and executing its actual suffix would invalidate the output.
-/
namespace AuditReplay
open PNP GateTensor
abbrev F := ZMod 2

section
variable {X J : Type} [Fintype X] [Fintype J]

/-- Use a zero row outside the critical set. This lets tests from different
critical sets act on one common input domain. -/
def masked (crit : X → Bool) (g : X → F) (x : X) : F := if crit x then g x else 0

def Essential (crit : X → Bool) (prev : J → X → F) (g : X → F) : Prop :=
  ¬ ∃ a : J → F, ∀ x, crit x = true → ∑ j, a j * prev j x = g x

theorem separate (crit : X → Bool) (prev : J → X → F) (g : X → F)
    (h : Essential crit prev g) :
    ∃ t : X → F, (∀ x, crit x = false → t x = 0) ∧
      (∀ j, ∑ x, t x * prev j x = 0) ∧ ∑ x, t x * g x = 1 := by
  have h' : ¬ ∃ a : J → F, ∀ x,
      ∑ j, a j * masked crit (prev j) x = masked crit g x := by
    rintro ⟨a,ha⟩
    apply h
    refine ⟨a,fun x hx => ?_⟩
    simpa only [masked,hx,ite_true] using ha x
  obtain ⟨s,hs,sg⟩ := (SelfAudit.no_replacement_iff_exists_test
    (fun j => masked crit (prev j)) (masked crit g)).mp h'
  have move (v : X → F) : (∑ x, masked crit s x * v x) = ∑ x, s x * masked crit v x := by
    apply Finset.sum_congr rfl
    intro x _
    cases he : crit x <;> simp [masked,he]
  exact ⟨masked crit s,fun x hx => by simp [masked,hx],fun j => (move _).trans (hs j),
    (move _).trans sg⟩

/-- If a second realization really must expose eight of the first one's
irreducible gate functions, its common wire count obeys the determinant test.
`earlier` and `available` let each gate have its own prior line list. -/
theorem shared_directions (crit : Fin 8 → X → Bool) (prev : Fin 8 → J → X → F)
    (g : Fin 8 → X → F) (ess : ∀ i, Essential (crit i) (prev i) (g i))
    (earlier : ∀ i j, j < i → ∃ k, prev i k = g j)
    {m : ℕ} (w : Fin (m+1) → X → F) (a : Fin 8 → Fin (m+1) → F)
    (free : Fin 8 → X → F) (available : ∀ i j, ∃ k, prev i k = free j)
    (express : ∀ i x, g i x = free i x + ∑ r, a i r * w r x) :
    ∃ book : Replay.Book 3, Replay.Accurate book 12 ∧ book.total 12 = 12 * (m+1) := by
  choose t _ zero one using fun i => separate (crit i) (prev i) (g i) (ess i)
  have hz : ∀ i j, j < i → ∑ x, t i x * g j x = 0 := by
    intro i j hij
    obtain ⟨k,hk⟩ := earlier i j hij
    rw [← hk];exact zero i k
  have hf : ∀ i j, ∑ x, t i x * free j x = 0 := by
    intro i j
    obtain ⟨k,hk⟩ := available i j
    rw [← hk];exact zero i k
  obtain ⟨L,R,eq⟩ := AuditMatrix.recover g t one hz w a free hf express
  exact replay_table L R eq 12

end

/-- Concrete checkpoints are captured on two different stages of one
elimination. `pilot` is the odd four-point response before the last flat;
`left * right` is the normalized seven-row response of the residual. This
structure records observations, not a proof of correctness of an arbitrary
input graph or of a circuit compiler. -/
structure Trace (m : ℕ) where
  left : Matrix (Fin 7) (Fin m) F
  right : Matrix (Fin m) (Fin 7) F
  u : Fin m → F
  v : Fin m → F
  e : F
  pilot : e + ∑ i, u i * v i = 1
  residual : left * right = 1

theorem trace_book {m : ℕ} (r : Trace m) :
    ∃ book : Replay.Book 3, Replay.Accurate book 12 ∧ book.total 12 = 12 * (m+1) := by
  obtain ⟨L,R,h⟩ := GateSeam.seam r.left r.right r.u r.v r.e r.residual r.pilot
  exact replay_table L R h 12

theorem gate_price {m C k : ℕ} (r : Trace m) (cost : C = 30+k+m) : 37+k ≤ C := by
  obtain ⟨book,ha,hp⟩ := trace_book r
  have lb := Replay.total_lower book (by decide) (by decide) ha
  rw [hp] at lb
  omega

theorem one_short {m C k : ℕ} (s : Weaving.Supply) (r : Trace m)
    (cost : C = 30+k+m) (short : C < 37+k) :
    ∃ u : ArithmeticTransfer.Joint s 1, u.precise 12 ∧ u.charge 12 ≤ 84 := by
  obtain ⟨book,ha,hp⟩ := trace_book r
  obtain ⟨u,hu,hc⟩ := joint_of_book s book 12 ha
  refine ⟨u,hu,?_⟩
  rw [hc,hp]; omega

/-- The contradiction uses the unmodified Joint and not a proxy definition. -/
theorem original_obstruction {m C k : ℕ} (s : Weaving.Supply) (r : Trace m)
    (cost : C = 30+k+m) (short : C < 37+k) : False := by
  obtain ⟨u,h,p⟩ := one_short s r cost short
  have lb := ArithmeticTransfer.joint_lower u (by decide) (by decide) h
  omega
end AuditReplay
