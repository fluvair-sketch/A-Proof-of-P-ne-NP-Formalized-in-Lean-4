import KnotBraid
import PlainPrice
import KnotControl

/-! A height convention on the very two errors counted by Plain.price.
The endpoint charge here is the actual K15 weight, appearing once. -/
namespace KnotRoundTrip.Next.Turn
open BarrierRoundTrip BarrierRoundTrip.Plain
open Stars (W live)
open Thread (Built ports marked bit Public)
open scoped Classical
noncomputable section

def first (d : W → Bool) (a : W) : ℤ := bit (d a)
def second (y : W) (d : W → Bool) (a : W) : ℤ := (bit (marked y a) : ℤ)-first d a

def outgoing (x : W) (d : W → Bool) := ∑ a ∈ ports x, first d a
def incoming (x y : W) (d : W → Bool) := ∑ a ∈ ports x, second y d a

variable {x y : W} {d : W → Bool}

theorem counted (y a : W) (d : W → Bool) :
    priceAt y d a=(first d a).natAbs + (second y d a).natAbs := by
  unfold priceAt second first bit
  cases d a <;> cases marked y a <;> decide

theorem k15 (b : Built x y) {a : W} (q : a∈ports x) :
    bit (marked y a)=weight y a := by
  obtain ⟨h,u,_⟩ := Thread.unique b
  simp only [numeric b u q,marked,Thread.singleton b u,bit,decide_eq_true_eq]

theorem telescope (b : Built x y) (d : W → Bool) :
    outgoing x d+incoming x y d=1 := by
  unfold outgoing incoming
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ a ∈ ports x, (weight y a : ℤ) := by
      apply Finset.sum_congr rfl
      intro a q
      rw [second,k15 b q,add_sub_cancel]
    _ = 1 := by rw [← Nat.cast_sum,Plain.unit b,Nat.cast_one]

theorem sign (b : Built x y) (good : sound x y d) {a : W} (_q : a∈ports x) :
    second y d a= -((bit (d a ^^ marked y a)) : ℤ) := by
  have forced : marked y a=true → d a=true := by
    intro h
    exact says_no b (of_decide_eq_true h) d good
  unfold second first
  revert forced
  cases d a <;> cases marked y a <;> decide

theorem variation (b : Built x y) (good : sound x y d) :
    outgoing x d-incoming x y d=(price x y d : ℤ) := by
  unfold outgoing incoming price
  rw [← Finset.sum_sub_distrib,Nat.cast_sum]
  refine Finset.sum_congr rfl fun a q => ?_
  rw [sign b good q,sub_neg_eq_add,priceAt,Nat.cast_add]
  rfl

theorem resolved (b : Built x y) (good : sound x y d) :
    let m : ℤ := (discarded x y d).card
    outgoing x d=1+m ∧ incoming x y d= -m ∧
      outgoing x d+incoming x y d=1 ∧
      outgoing x d-incoming x y d=1+2*m := by
  have t := telescope b d
  have p := variation b good
  rw [amount b] at p
  dsimp only
  omega

/-- Any additive signed cost on a reversible 1→0→1 excursion cancels. -/
theorem potential (f : Bool → Bool → ℤ) (reverse : ∀ i j, f i j= -f j i) :
    ∃ z : Bool → ℤ, ∀ i j, f i j=z i-z j := by
  refine ⟨fun i => f i false,?_⟩
  have a := reverse false false
  have b := reverse true true
  have c := reverse false true
  intro i j
  change f i j=f i false-f j false
  cases i <;> cases j <;> omega

def orient (r : Bool) (e : ℤ) := if r then -e else e
def chart (r : Bool) (o z : ℤ) := o+orient r z
def unchart (r : Bool) (o z : ℤ) := orient r (z-o)

/-- Middle chart reflection AND choice of zero. The two changes
must be inverse on the glued port. All exponents are in half-turns. -/
theorem rebasing (r : Bool) (o a b z : ℤ) :
    unchart r o (chart r o (z+a))+b=z+(a+b) := by
  cases r <;> simp [chart,unchart,orient] <;> omega

theorem middle (b : Built x y) (d : W → Bool) (r : Bool) (o z : ℤ) :
    unchart r o (chart r o (z+outgoing x d))+incoming x y d=z+1 := by
  rw [rebasing,telescope b d]

/-- With two independently chosen physical signs, opposite weights on
the two signed differences are exactly the unsigned count. -/
theorem possibilities (b : Built x y) (good : sound x y d) (l r : Bool) :
    orient l (outgoing x d)+orient r (incoming x y d) =
      if l=r then orient l 1 else orient l (price x y d : ℤ) := by
  have t := telescope b d
  have v := variation b good
  cases l <;> cases r <;> simp [orient] <;> omega

theorem folded (b : Built x y) :
    ¬B2.same (price x y d : ℤ) ∧
    ((price x y d : ℤ)=3 ↔ (discarded x y d).card=1) ∧
    (B2.coloured (price x y d : ℤ) ↔ (discarded x y d).card%3=1) ∧
    (3≤price x y d ↔ (discarded x y d).Nonempty) ∧
    (outgoing x d+incoming x y d ≠ 3) := by
  rw [B2.same,B2.fox_test,← Finset.card_pos]
  have h := amount b d
  have t := telescope b d
  omega

/-- Closing with the inverse baseline removes the compulsory half
turn. The signed closure has exponent zero and the reflected physical
choice has exactly m full turns. -/
theorem baseline (b : Built x y) (good : sound x y d) :
    B2.links (outgoing x d+incoming x y d-1) 0 ∧
    B2.links (outgoing x d-incoming x y d-1) (discarded x y d).card := by
  rw [B2.links,B2.links,telescope b d,variation b good,amount b d]
  omega

theorem threshold {g : W → W} (fp : g ∈ Complexity.FP) (ok : ∀ x, Built x (g x)) :
    (∀ d, Public d → (∀ x, sound x (g x) (d x)) →
      ∃ x, outgoing x (d x)-incoming x (g x) (d x)-1 ≠ 0) ↔
        Complexity.P ≠ Complexity.NP := by
  rw [← Plain.separate fp ok]
  apply forall_congr'
  intro f
  refine forall_congr' fun _ => forall_congr' fun good => exists_congr fun a => ?_
  rw [variation (ok a) (good a),amount (ok a)]
  omega

end
end KnotRoundTrip.Next.Turn
