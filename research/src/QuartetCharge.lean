import QuartetRows
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! An exact budget identity on any finite set of sheets. Prefix guards and a return permutation suffice. Charge only third-control changes on the slice specified by the first control. No cost or transition sign is inferred from computational runtime. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {ι : Type} [Fintype ι]

structure Traffic (ι : Type) where
  base : ι → Key
  turn : Key → Equiv.Perm ι
  paid : Key → ι → Bool
  preserved : ∀ p s, (base (turn p s)).1=(base s).1
  service : ∀ p s, base s=p → (base (turn p s)).2.2=p.2.2 → paid p s=true

namespace Traffic
def hit (p q : Key) := if q=p then (1:ℕ) else 0
def tax (p q : Key) := if q.1=p.1 ∧ q.2.2=p.2.2 then (1:ℕ) else 0
def crossing (p q r : Key) := if q.1=p.1 ∧ q.2.2≠r.2.2 then (1:ℕ) else 0
theorem local_bound (p q r : Key) (b : Bool) (a : r.1=q.1)
    (h : q=p → r.2.2=p.2.2 → b=true) :
    2*hit p q+tax p r ≤ 2*b.toNat+crossing p q r+tax p q := by
  by_cases t : q=p
  · subst q
    by_cases e : r.2.2=p.2.2
    · rw [h rfl e]
      simp [hit,tax,crossing,a,e]
    simp [hit,tax,crossing,a,e,Ne.symm e]
  unfold hit tax crossing
  split_ifs <;> first | omega | grind

variable (G : Traffic ι)
def shifts (p : Key) := ∑ i, crossing p (G.base i) (G.base (G.turn p i))
def active (p : Key) := ∑ i, (G.paid p i).toNat
def mass (p : Key) := ∑ i, hit p (G.base i)
def moves := ∑ p, G.shifts p
def gates := ∑ p, G.active p

theorem branch (p : Key) : 2*G.mass p ≤ 2*G.active p+G.shifts p := by
  have r := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    local_bound p (G.base i) (G.base (G.turn p i)) (G.paid p i) (G.preserved p i) (G.service p i))
  have t := Equiv.sum_comp (G.turn p) (fun i => tax p (G.base i))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,t] at r
  exact Nat.le_of_add_le_add_right r
theorem partition : (∑ p, G.mass p)=Fintype.card ι := by
  unfold mass
  rw [Finset.sum_comm]
  simp [hit]
theorem price : 2*Fintype.card ι ≤ 2*G.gates+G.moves := by
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun p _ => G.branch p)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,G.partition] at h
  exact h

/-- Slack is charged exactly where a retained guard or exchange was unnecessary
    for the row's own initial selector. -/
def extra (p : Key) (i : ι) :=
  let q := G.base i
  let r := G.base (G.turn p i)
  2*(G.paid p i).toNat + crossing p q r + tax p q - (2*hit p q + tax p r)
theorem charged (p : Key) : 2*G.mass p + (∑ i, G.extra p i) = 2*G.active p+G.shifts p := by
  have each (i) := Nat.add_sub_of_le (local_bound p (G.base i) (G.base (G.turn p i))
    (G.paid p i) (G.preserved p i) (G.service p i))
  have u : ∀ i, 2*hit p (G.base i)+tax p (G.base (G.turn p i))+G.extra p i =
      2*(G.paid p i).toNat+crossing p (G.base i) (G.base (G.turn p i))+tax p (G.base i) :=
    fun i => each i
  have w := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => u i)
  have t := Equiv.sum_comp (G.turn p) (fun i => tax p (G.base i))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,t] at w
  unfold mass active shifts
  omega

theorem identity :
    2*G.gates+G.moves=2*Fintype.card ι + ∑ p, ∑ i, G.extra p i := by
  have t := Finset.sum_congr (s₁:=Finset.univ) rfl (fun p _ => G.charged p)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,G.partition] at t
  exact t.symm
end Traffic

end
end KnotRoundTrip.Next.AnyTicket.Quartet
