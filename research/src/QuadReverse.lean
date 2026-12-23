import DenseRate

/-! Complement just the terminal bit of the one-head simulation.
Its physical trajectory, the input, the time and the number of
control states are unchanged. -/
namespace KnotRoundTrip.Next.Columns
open Complexity BarrierRoundTrip Finset
open PNP.ClockBridge PNP.TriangleSimulation
open scoped Classical
noncomputable section

def invert (P : OneHead) : OneHead := { P with result := fun i => (P.result i).map Bool.not }
def copy (P : OneHead) (x : P.Config) : (invert P).Config := ⟨x.control,x.pos,x.label,x.tape⟩

theorem tick (P : OneHead) (x : P.Config) :
    (invert P).next (copy P x)=copy P (P.next x) := by
  have a : (invert P).action (copy P x)=P.action x := by
    simp only [OneHead.action,OneHead.tick,invert,copy]
    cases P.result x.control <;> rfl
  rw [OneHead.next,a];rfl

theorem travel (P : OneHead) (t : ℕ) (x : P.Config) :
    orbit (invert P).next t (copy P x)=copy P (orbit P.next t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ n ih => rw [orbit,tick,ih,orbit]

theorem reverse_bit (P : OneHead) (x : List Bool) (t : ℕ) {b : Bool}
    (h : P.result (orbit P.next t (P.start x)).control=some b) :
    (invert P).result (orbit (invert P).next t ((invert P).start x)).control=some (!b) := by
  rw [show (invert P).start x=copy P (P.start x) from rfl,travel]
  exact congrArg (Option.map Bool.not) h

variable {A : Type} [Fintype A] {h c N n : ℕ} {M : TM n} {L : Language}
variable {T S : ℕ → ℕ}
theorem physical (p : Dense.Printed (Lᶜ) A N c)
    (card : Fintype.card A=2^h) (run : M.DecidesInTimeSpace L T S) :
    h*c ≤ Multiple.exponent M (S N)*T N := by
  obtain ⟨P,alpha,trace⟩ := Multiple.fixed_length run N
  have accept (u : A) : ∃ j≤T N, Tape.accepts (invert P) ((invert P).start (p.input u u)) j := by
    obtain ⟨j,t,e⟩ := trace _ (p.length u u)
    have yes : p.input u u∈L :=
      not_not.mp (mt (p.truth u u).mp (fun m => m rfl))
    rw [decide_eq_false (not_not.mpr yes)] at e
    exact ⟨_,t,reverse_bit _ _ _ e⟩
  choose time limit ok using accept
  have only (u v : A) (t : ℕ) (a : Tape.accepts (invert P) ((invert P).start (p.input u v)) t) :
      u=v := by
    obtain ⟨_,_,e⟩ := trace _ (p.length u v)
    by_contra z
    have no : p.input u v∉L := (p.truth u v).mpr z
    rw [decide_eq_true no] at e
    exact Bool.false_ne_true (Tape.consistent (reverse_bit _ _ _ e) a)
  have q := p.information card (invert P) ((Nat.le_succ _).trans alpha) time ok only
  have upper : (∑ u,time u) ≤ Fintype.card A*T N := by
    simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id] using
      (sum_le_sum (s:=univ) (fun u _ => limit u))
  have final := q.trans (Nat.mul_le_mul_left _ upper)
  rw [mul_left_comm (Multiple.exponent _ _)] at final
  exact Nat.le_of_mul_le_mul_left final (by rw [card];exact Nat.two_pow_pos _)

end
end KnotRoundTrip.Next.Columns
