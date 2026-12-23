import DescentLaw
import NativeClock
import Dilation
import GearArithmetic

/-!
# A rotating law on an unbounded family of real 3SAT boards

No successor is chosen by a viability test. One fixed syntax transformation
inserts a zero after each encoded data bit. The observed clock modulus doubles
at the same time. The report is a projection of a genuine full level, not the
full level itself.
-/
namespace Gear
open LivePairs LiveFork FixedTests PNP DescentLaw Dilation GearArithmetic
open PNP.PrefixLanguage (Word)
open scoped Classical

/-- The decoder reads only the old physical words. It does not receive
stage, original direction, logical depth, witness, or any answer table. -/
def expand (q : Query) : Query := mark 1 (unboard q.1) q.2

theorem block (g : ℕ) (s p : Word) :
    expand (mark g s p) = mark ((g+1)*2-1) s p := by
  simp only [expand,mark,unboard_board,spread_comp]

def width (i : ℕ) := 2^i
def gap (i : ℕ) := width i - 1
def period (i : ℕ) := 2*width i

theorem pos (i : ℕ) : 0 < width i := Nat.pow_pos (by decide)
theorem stride (i : ℕ) : gap i + 1 = width i := Nat.sub_add_cancel (pos i)
theorem twice (i : ℕ) : width (i+1) = width i * 2 := Nat.pow_succ _ _
theorem next_period (i : ℕ) : period (i+1) = period i * 2 := by
  unfold period;rw [twice,Nat.mul_assoc]

def atTime (i : ℕ) (s p : Word) := mark (gap i) s p

theorem tick (i : ℕ) (s p : Word) : expand (atTime i s p) = atTime (i+1) s p := by
  unfold atTime
  rw [block,stride]
  rw [show gap (i+1) = width i * 2 - 1 by rw [gap,twice]]

theorem actual (i : ℕ) (s p : Word) : (expand^[i]) (mark 0 s p) = atTime i s p := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply',ih,tick]

theorem reversible (i : ℕ) (s p : Word) :
    recode (gap (i+1)) (gap i) (expand (atTime i s p)) = atTime i s p := by
  rw [tick,atTime,atTime,recode_mark]

def sample (i : ℕ) : Set Query :=
  {q | ∃ s p : Word, 2 ∣ s.length ∧ p.length < s.length ∧ p <+: s ∧ q = atTime i s p}

theorem into (i : ℕ) : Set.MapsTo expand (sample i) (sample (i+1)) := by
  rintro _ ⟨s,p,even,short,pre,rfl⟩
  exact ⟨s,p,even,short,pre,tick _ _ _⟩

theorem injective (i : ℕ) : Set.InjOn expand (sample i) := by
  rintro _ ⟨s,p,_,_,_,rfl⟩ _ ⟨t,q,_,_,_,rfl⟩ e
  exact (reversible i s p).symm.trans ((congrArg (recode (gap (i+1)) (gap i)) e).trans
    (reversible i t q))

theorem forced_at (i : ℕ) (s p : Word) (short : p.length < s.length) (pre : p <+: s) :
    Forced (atTime i s p) (s[p.length]) := by
  have h := forces_at short (gap i)
  rw [← List.prefix_iff_eq_take.mp pre] at h
  exact h

theorem keeps (i : ℕ) : Payload (sample i) expand := by
  rintro _ ⟨s,p,_,short,pre,rfl⟩ b forced
  have eq := ((forced_at i s p short pre).2 b).mp ((forced.2 b).mpr rfl)
  rw [tick,eq]
  exact forced_at (i+1) s p short pre

/-- Centering at 32 is a reversible output relabeling of the genuine counter. -/
def report (i : ℕ) (q : Query) :=
  centered (period i) (NativeClock.dial (period i) 1 (packed q))

theorem modulus_pos (i : ℕ) : 0 < period i := Nat.mul_pos (by decide) (pos i)

theorem native (i k : ℕ) (enough : 2 * period i ≤ k) :
    ∃ read : List ℕ → ℕ, ∀ q, read (view k q) = report i q := by
  have pos' := modulus_pos i
  obtain ⟨read,ok⟩ := NativeClock.read pos' (show 0<1 by decide) enough (by omega)
  exact ⟨fun a => centered (period i) (read a),fun q => congrArg (centered (period i)) (ok (packed q))⟩

theorem raw (i j : ℕ) (s p : Word) :
    report i (atTime j s p) = centered (period i) (base (s.length * width j) (p.length * width j)) := by
  unfold report NativeClock.dial PNP.TriangleSimulation.radius
  rw [Nat.pow_one,centered_mod _ _ (modulus_pos i)]
  unfold packed atTime mark
  simp only [clock,spread_length,stride]

theorem phase (i : ℕ) (s p : Word) (even : 2 ∣ s.length) :
    report i (atTime i s p) = (p.length % 2) * width i := by
  have h : period i ∣ s.length * width i := by
    obtain ⟨a,e⟩ := even
    exact ⟨a,by rw [e,period];ring⟩
  rw [raw,reduce _ _ _ (modulus_pos i) h,period,scale]

theorem transfer (i : ℕ) (q : Query) (h : q ∈ sample i) :
    report (i+1) (expand q) = report i q * 2 := by
  obtain ⟨s,p,even,_,_,rfl⟩ := h
  rw [tick,phase _ _ _ even,phase _ _ _ even,twice,Nat.mul_assoc]

theorem law (i : ℕ) : Law (sample i) (report i) (report (i+1)) expand := by
  refine ⟨?_,keeps i⟩
  intro x hx y hy e
  exact (transfer i x hx).trans ((congrArg (· * 2) e).trans (transfer i y hy).symm)

theorem exact_partition (i : ℕ) (q r : Query) (hq : q ∈ sample i) (hr : r ∈ sample i) :
    report (i+1) (expand q) = report (i+1) (expand r) ↔ report i q = report i r := by
  rw [transfer _ _ hq,transfer _ _ hr]
  exact ⟨Nat.eq_of_mul_eq_mul_right (by decide),fun e => congrArg (· * 2) e⟩

/-- Every earlier dial and every power of each dial is determined by the
current report; no forgotten old column can be used to repair a collision. -/
theorem all_powers (i : ℕ) {m : ℕ} (div : m ∣ period i) (d : ℕ) :
    ∃ read : ℕ → ℕ, ∀ q, read (report i q) = NativeClock.dial m d (packed q) := by
  refine ⟨fun a => (((a+32)%m)^d)%m,fun q => ?_⟩
  have recovered : (report i q + 32) % period i = NativeClock.dial (period i) 1 (packed q) := by
    unfold report NativeClock.dial
    rw [centered_mod _ _ (modulus_pos i),restore _ _ (modulus_pos i)]
  change ((report i q + 32) % m)^d % m = _
  rw [NativeClock.power,NativeClock.divides div,← recovered,Nat.mod_mod_of_dvd _ div]
end Gear
