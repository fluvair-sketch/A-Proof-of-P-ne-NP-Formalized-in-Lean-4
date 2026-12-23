import MFront
import MPrefix
import DSAT

/-! Applications of two-way splicing at one fixed input length. -/
namespace KnotRoundTrip.Next.Inside
open Complexity Complexity.SAT
open PNP.ClockBridge PNP.TriangleSimulation
open Finset
open scoped Classical
noncomputable section

variable {k c b : ℕ} {P : OneHead} {time : Data k → ℕ}

theorem records (w : Data k → Data k → W) (d : Fin c → ℤ)
    (mix : ∀ u v i, Tape.Mix P (d i) true (P.start (w u u))
      (P.start (w v v)) (P.start (w u v)))
    (accept : ∀ u, Tape.accepts P (P.start (w u u)) (time u))
    (exactly : ∀ u v t, Tape.accepts P (P.start (w u v)) t → u=v)
    (i : Fin c) :
    Coding.independent (fun u => Tape.trail P (d i) (time u) (P.start (w u u))) := by
  intro u v e
  rcases Tape.initial_splice (mix u v i) (mix v u i) (accept u) (accept v) e with
    ⟨t,l⟩|⟨t,r⟩
  · exact exactly u v t l
  exact (exactly v u t r).symm

theorem priced (w : Data k → Data k → W) (d : Fin c → ℤ) (distinct : Function.Injective d)
    (mix : ∀ u v i, Tape.Mix P (d i) true (P.start (w u u))
      (P.start (w v v)) (P.start (w u v)))
    (accept : ∀ u, Tape.accepts P (P.start (w u u)) (time u))
    (exactly : ∀ u v t, Tape.accepts P (P.start (w u v)) t → u=v) :
    (populationSize k)^(populationSize k*c) ≤ P.states^(∑ u, time u) := by
  have pos : 0<P.states := Fin.pos (P.start []).control
  let f (i : Fin c) (u : Data k) := Tape.trail P (d i) (time u) (P.start (w u u))
  have each (i : Fin c) : (populationSize k)^(populationSize k) ≤
      P.states^(∑ u, (f i u).length) := by
    simpa only [population,populationSize] using
      Coding.clean_rate (f i) (records w d mix accept exactly i) pos (population k)
  have r := Finset.prod_le_prod (s:=univ) (fun i _ => each i)
  rw [prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,←pow_mul,sum_comm] at r
  exact r.trans (Nat.pow_le_pow_right pos (sum_le_sum fun u _ =>
    Tape.pay P (P.start (w u u)) d distinct (time u)))

theorem from_bits (alphabet : P.states≤2^b)
    (bound : (populationSize k)^(populationSize k*c) ≤ P.states^(∑ u, time u)) :
    populationSize k*(k^3*c) ≤ b*(∑ u,time u) := by
  have h := bound.trans (Nat.pow_le_pow_left alphabet _)
  change (2^(k^3))^(populationSize k*c) ≤ (2^b)^(∑u,time u) at h
  rw [←pow_mul,←pow_mul (2:ℕ) b] at h
  rw [mul_left_comm]
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp h

namespace Direct

def soundAt (P : OneHead) (k : ℕ) :=
  ∀ u v : Data k, ∀ t, Tape.accepts P (P.start (word u v)) t → u=v

theorem strict (s : soundAt P k) (p : runs P time) (alph : P.states≤2^b) :
    populationSize k*(32*k^7) ≤ b*(∑ u, time u) := by
  have h := priced word (atCut k) (once k) (mix P) (time:=time) p s
  rw [show 32*k^7=k^3*B k by unfold B;ring]
  exact from_bits alph h

theorem improved (s : solves P) (p : runs P time) (alph : P.states≤2^b) :
    populationSize k*(32*k^7) ≤ b*(∑ u,time u) := by
  refine strict ?_ p alph
  intro u v t e
  obtain ⟨_,h⟩ := s (word u v)
  exact not_not.mp (mt (ordinary u v).mpr (of_decide_eq_true (Tape.consistent h e)))

end Direct
end
end KnotRoundTrip.Next.Inside
