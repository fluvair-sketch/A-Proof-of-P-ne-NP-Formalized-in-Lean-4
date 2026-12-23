import DenseScale
import MStandard

/-! Reuse the project's prefix-code and physical crossing-sequence
lemmas. The data type is arbitrary here. The language is decided
on the literal three-piece input at the given length, with no truth
indicator, certificate or cut positions appended. -/
namespace KnotRoundTrip.Next.Dense
open Complexity Complexity.SAT BarrierRoundTrip Finset
open PNP.ClockBridge PNP.TriangleSimulation
open Stars (W)
open scoped Classical
noncomputable section

variable {A : Type} {h c N n : ℕ} {M : TM n} {L : Language}
variable {T S : ℕ → ℕ}

structure Printed (L : Language) (A : Type) (N c : ℕ) where
  input : A → A → W
  left : A → W
  gap : W
  right : A → W
  first : ℕ
  same : ∀ a, (left a).length=first
  space : c≤gap.length
  concat : ∀ a b, input a b=left a ++ (gap ++ right b)
  length : ∀ a b, (input a b).length=N
  truth : ∀ a b, input a b∈L ↔ a≠b

namespace Printed
variable (p : Printed L A N c)

def cut (i : Fin c) : ℤ := ((p.first+i.val : ℕ) : ℤ)
theorem distinct : Function.Injective p.cut :=
  fun _ _ e => Fin.ext (Nat.add_left_cancel (Int.ofNat_inj.mp e))

theorem spliced (P : OneHead) (a b : A) (i : Fin c) :
    Tape.Mix P (p.cut i) true (P.start (p.input a a)) (P.start (p.input b b))
      (P.start (p.input a b)) := by
  rw [p.concat,p.concat,p.concat]
  apply Floor.mix_tape _ _ _ _ _ _ (p.first+i.val)
  · rw [p.same,p.same]
  · rw [p.same];omega
  rw [List.length_append,p.same]
  exact Nat.add_le_add_left (i.isLt.le.trans p.space) _

variable [Fintype A]
theorem information (card : Fintype.card A=2^h) (P : OneHead) {b : ℕ} (alphabet : P.states≤2^b)
    (time : A → ℕ) (ok : ∀ u, Tape.accepts P (P.start (p.input u u)) (time u))
    (only : ∀ u v t, Tape.accepts P (P.start (p.input u v)) t → u=v) :
    Fintype.card A*(h*c)≤b*(∑u,time u) := by
  let f (i : Fin c) (a : A) := Tape.trail P (p.cut i) (time a) (P.start (p.input a a))
  have indep (i) : Inside.Coding.independent (f i) := by
    intro u v eq
    rcases Tape.initial_splice (p.spliced P u v i) (p.spliced P v u i) (ok u) (ok v) eq with
      ⟨t,l⟩|⟨t,r⟩
    · exact only _ _ t l
    exact (only _ _ t r).symm
  have pos : 0<P.states := Fin.pos (P.start []).control
  have rate (i : Fin c) := Inside.Coding.clean_rate (f i) (indep i) pos card
  have r := Finset.prod_le_prod (s:=univ) (fun i _ => rate i)
  rw [prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,←pow_mul,sum_comm] at r
  have sum : (∑ u, ∑ i, (f i u).length) ≤ ∑ u,time u :=
    sum_le_sum fun u _ => Tape.pay P (P.start (p.input u u)) p.cut p.distinct (time u)
  have t := r.trans ((Nat.pow_le_pow_right pos sum).trans (Nat.pow_le_pow_left alphabet _))
  rw [card,←pow_mul,←pow_mul (2:ℕ) b] at t
  rw [card,mul_left_comm]
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp t

include p in
theorem physical (card : Fintype.card A=2^h) (run : M.DecidesInTimeSpace L T S) :
    h*c ≤ Multiple.exponent M (S N)*T N := by
  obtain ⟨P,alpha,trace⟩ := Multiple.fixed_length run N
  have accept (u : A) : ∃ j≤T N, Tape.accepts P (P.start (p.input u u)) j := by
    obtain ⟨j,t,e⟩ := trace _ (p.length u u)
    rw [decide_eq_true (mt (p.truth u u).mp (fun m => m rfl))] at e
    exact ⟨_,t,e⟩
  choose time limit ok using accept
  have only (u v : A) (t : ℕ) (a : Tape.accepts P (P.start (p.input u v)) t) : u=v := by
    obtain ⟨_,_,e⟩ := trace _ (p.length u v)
    exact not_not.mp (mt (p.truth u v).mpr (of_decide_eq_true (Tape.consistent e a)))
  have q := p.information card P ((Nat.le_succ _).trans alpha) time ok only
  have upper : (∑ u,time u) ≤ Fintype.card A*T N := by
    simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] using
      (sum_le_sum (s:=univ) (fun u _ => limit u))
  have final := q.trans (Nat.mul_le_mul_left _ upper)
  rw [mul_left_comm (Multiple.exponent _ _)] at final
  exact Nat.le_of_mul_le_mul_left final (by rw [card];exact Nat.two_pow_pos _)

end Printed
end
end KnotRoundTrip.Next.Dense
