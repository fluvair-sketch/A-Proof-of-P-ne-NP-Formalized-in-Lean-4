import DoublePass

/-! Two different operations at the seam: exchange the two sheets, or
take their existential union. Only the former has order two. The Cauchy
convolution is an involutive change of coordinates on these operations. -/
namespace BarrierRoundTrip.Cut
open Weave.OddCube
open SecondExchange (odd_k15)
open scoped Classical
noncomputable section

abbrev Axis := Bool × Bool
def mate (i : Corner) : Corner := (i.1,i.2.1,!i.2.2)
def J (r : Filling) : Filling := fun i => r (mate i)
def blank : Filling := fun _ => false
def union (r s : Filling) : Filling := fun i => r i || s i
def project (r : Filling) := union r (J r)
def through (f : Filling) (T : Filling → Filling) (r : Filling) :=
  conv f (T (conv f r))
def merged (f : Filling) := through f project

theorem mate_twice (i : Corner) : mate (mate i) = i := by simp [mate]
theorem mate_free (i : Corner) : mate i ≠ i := by
  rcases i with ⟨a,b,c⟩
  cases c <;> simp [mate]

theorem twice (r : Filling) : J (J r) = r := by
  funext i
  rw [J,J,mate_twice]

theorem commute (f r : Filling) : conv f (J r) = J (conv f r) := by
  funext i
  have eq (x : Corner) : mate (add x i) = add x (mate i) :=
    (by decide : ∀ x i : Corner, mate (add x i) = add x (mate i)) x i
  change parity (fun x => f x && r (mate (add x i))) =
    parity (fun x => f x && r (add x (mate i)))
  simp only [eq]

theorem odd_moves {r : Filling} (odd : Odd r) : J r ≠ r := by
  intro fixed
  have eq (a b : Bool) : r (a,b,true) = r (a,b,false) := congrFun fixed (a,b,false)
  have even : parity r = false := by
    change bitXor
      (bitXor (bitXor (r (false,false,false)) (r (false,false,true)))
        (bitXor (r (false,true,false)) (r (false,true,true))))
      (bitXor (bitXor (r (true,false,false)) (r (true,false,true)))
        (bitXor (r (true,true,false)) (r (true,true,true)))) = false
    simp [eq,bitXor]
  exact Bool.false_ne_true (even.symm.trans odd)

theorem pure {f : Filling} (hf : Odd f) (r : Filling) : through f J r = J r := by
  rw [through,commute,conv_involutive hf]

theorem zero (f : Filling) : conv f blank = blank := by
  unfold blank
  rw [conv_const]
  simp only [Bool.and_false]

theorem projected (r : Filling) : J (project r) = project r := by
  funext i
  change (r (mate i) || r (mate (mate i))) = (r i || r (mate i))
  rw [mate_twice,Bool.or_comm]

theorem project_fixed (r : Filling) : project r = r ↔ J r = r := by
  constructor
  · intro fixed
    exact (congrArg J fixed.symm).trans ((projected r).trans fixed)
  · intro fixed
    rw [project,fixed]
    funext i
    exact Bool.or_self _

theorem invariant (f r : Filling) : J (merged f r) = merged f r := by
  rw [merged,through,← commute,projected]

theorem fixed {f : Filling} (hf : Odd f) (r : Filling) : merged f r = r ↔ J r = r := by
  constructor
  · intro h
    exact (congrArg J h.symm).trans ((invariant _ _).trans h)
  · intro h
    have same : project (conv f r) = conv f r := (project_fixed _).mpr (by rw [← commute,h])
    rw [merged,through,same,conv_involutive hf]

theorem idempotent {f : Filling} (hf : Odd f) (r : Filling) :
    merged f (merged f r) = merged f r :=
  (fixed hf _).mpr (invariant _ _)

theorem forgotten (f r : Filling) : merged f (J r) = merged f r := by
  have eq (s : Filling) : project (J s) = project s := by
    rw [project,twice,project]
    funext i
    exact Bool.or_comm _ _
  rw [merged,through,commute,eq];rfl

theorem not_injective (f : Filling) : ¬Function.Injective (merged f) :=
  fun inj => odd_moves odd_k15 (inj (forgotten f _))

/-- Discrete coordinates rather than division by two, which would be
invalid for XOR. v is the disagreement of the two sheet values. -/
def parts (r : Filling) (t : Axis) : Bool × Bool :=
  (r (t.1,t.2,false),bitXor (r (t.1,t.2,false)) (r (t.1,t.2,true)))
def joinParts (p : Axis → Bool × Bool) (i : Corner) :=
  let z := p (i.1,i.2.1)
  if i.2.2 then bitXor z.1 z.2 else z.1

theorem restored (r : Filling) : joinParts (parts r) = r := by
  funext ⟨a,b,c⟩
  cases c
  · rfl
  · exact (by decide : ∀ x y, bitXor x (bitXor x y) = y) _ _

theorem exchange (r : Filling) (t : Axis) :
    parts (J r) t = (bitXor (parts r t).1 (parts r t).2, (parts r t).2) := by
  rcases t with ⟨a,b⟩
  change (r (a,b,true),bitXor (r (a,b,true)) (r (a,b,false))) = _
  exact (by decide : ∀ x y, (y,bitXor y x) = (bitXor x (bitXor x y),bitXor x y))
    (r (a,b,false)) (r (a,b,true))

end
end BarrierRoundTrip.Cut
#print axioms BarrierRoundTrip.Cut.pure
#print axioms BarrierRoundTrip.Cut.odd_moves
#print axioms BarrierRoundTrip.Cut.fixed
#print axioms BarrierRoundTrip.Cut.idempotent
#print axioms BarrierRoundTrip.Cut.not_injective
#print axioms BarrierRoundTrip.Cut.exchange
