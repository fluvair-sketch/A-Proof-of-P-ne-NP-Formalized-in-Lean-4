import JointPackets

/-! An observer need not solve the target. At a shared cut the same
answer and the same crossing sequence on two diagonal inputs preserve
that answer on both mixed inputs, for either Boolean verdict. -/
namespace KnotRoundTrip.Next.JointObservation
open Complexity BarrierRoundTrip Finset
open PNP.ClockBridge PNP.TriangleSimulation
open Stars (W)
open Columns (invert copy tick reverse_bit)
open scoped Classical
noncomputable section

variable {A : Type} {N c : ℕ} {L : Language}
variable (p : Dense.Printed L A N c)

def reads (D : Language) (u v : A) :=
  (p.input u u∈D ↔ p.input v v∈D) ∧
  (p.input u u∈D ↔ p.input u v∈D) ∧
  (p.input u u∈D ↔ p.input v u∈D)

theorem same_trail (P : OneHead) (j : ℤ) (t : ℕ) (x : P.Config) :
    Tape.trail (invert P) j t (copy P x) = Tape.trail P j t x := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [Tape.trail,Tape.trail,tick,ih]
    rfl

theorem paste (P : OneHead) (i : Fin c) (u v : A) {t s : ℕ} (b : Bool)
    (a : P.result (orbit P.next t (P.start (p.input u u))).control=some b)
    (q : P.result (orbit P.next s (P.start (p.input v v))).control=some b)
    (e : Tape.trail P (p.cut i) t (P.start (p.input u u))=
         Tape.trail P (p.cut i) s (P.start (p.input v v))) :
    ∃ r, P.result (orbit P.next r (P.start (p.input u v))).control=some b := by
  cases b
  · have z := Tape.splice (p.spliced (invert P) u v i) (n:=t) (m:=s)
      (reverse_bit _ _ _ a) (reverse_bit _ _ _ q)
    have h : Tape.trail (invert P) (p.cut i) t ((invert P).start (p.input u u))=
        Tape.trail (invert P) (p.cut i) s ((invert P).start (p.input v v)) :=
      (same_trail _ _ _ _).trans (e.trans (same_trail _ _ _ _).symm)
    obtain ⟨r,y⟩ := z h
    unfold Tape.accepts at y
    rw [show (invert P).start (p.input u v)=copy P (P.start (p.input u v)) from rfl,
      Columns.travel] at y
    refine ⟨r,?_⟩
    change (P.result (orbit P.next r (P.start (p.input u v))).control).map Bool.not=some true at y
    generalize P.result _=ans at y ⊢
    cases ans with
    | none => contradiction
    | some d => cases d <;> first | rfl | contradiction
  exact Tape.splice (p.spliced P u v i) (n:=t) (m:=s) a q e

structure Test (D : Language) where
  n : ℕ
  machine : TM n
  time : ℕ → ℕ
  space : ℕ → ℕ
  proof : machine.DecidesInTimeSpace D time space

def cost {D : Language} (d : Test D) (N c : ℕ) :=
  (Multiple.exponent d.machine (d.space N)+1)*d.time N+2*c

theorem one {D : Language} (d : Test D) : Evidence c (reads p D) (cost d N c) := by
  obtain ⟨P,alpha,trace⟩ := Multiple.fixed_length d.proof N
  let bits := Multiple.exponent d.machine (d.space N)
  obtain ⟨E⟩ := alphabet (b:=bits) ((Nat.le_succ _).trans alpha)
  have run (u : A) := trace (p.input u u) (p.length u u)
  choose t cap ok using run
  let f (i : Fin c) (u : A) := Tape.trail P (p.cut i) (t u) (P.start (p.input u u))
  let bit (x : W) := decide (x∉D)
  refine ⟨fun i u => E.issue (bit (p.input u u)) (f i u),?_,?_⟩
  · intro u
    simp only [Alphabet.cost,sum_add_distrib,←Finset.mul_sum,sum_const,card_univ,
      Fintype.card_fin,smul_eq_mul]
    have h : (∑ i, (f i u).length)≤d.time N :=
      (Tape.pay P _ _ p.distinct _).trans (cap u)
    unfold cost;rw [mul_comm c 2]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _
  intro i u v e
  obtain ⟨a,b⟩ := E.parse e
  have eq {x y : W} (h : bit x=bit y) : x∈D ↔ y∈D := not_iff_not.mp (decide_eq_decide.mp h)
  have op (u) : P.result (orbit P.next (t u) (P.start (p.input u u))).control=
      some (bit (p.input u u)) := ok u
  have send (u v : A) (l : bit (p.input u u)=bit (p.input v v)) (r : f i u=f i v) :
      bit (p.input u u)=bit (p.input u v) := by
    obtain ⟨j,h⟩ := paste p P i u v _ (op u) ((op v).trans (congrArg some l.symm)) r
    obtain ⟨_,_,k⟩ := trace _ (p.length u v)
    exact Tape.consistent h k
  dsimp only
  exact ⟨by rw [a,b],eq a,eq (send u v a b),eq (a.trans (send v u a.symm b.symm))⟩

end
end KnotRoundTrip.Next.JointObservation
