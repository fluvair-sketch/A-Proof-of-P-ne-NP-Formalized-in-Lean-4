import TurnFollow

/-! Three different constructions. The return rank alone is divisible
by four and has a Fox test. The difference of the two ranks always
gives one full positive turn with the chosen orientations. An added
single crossing would exchange the endpoints. -/
namespace KnotRoundTrip.Next.Turns
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Stars (W)
open Shores (span SAT3)
open Spot.Ordered (code)
open B2 (Diagram)
open Expo (widthSet)
open unitInterval
open scoped Classical
noncomputable section
variable {w x v : W} {n : ℕ} {p : W → Bool}

open Tickets (rank witnesses weight)
open Reverse (slots)
open SlotSpace (beta)
open Thread (Built)
open Register (Gate)

theorem all_sum (x : W) (s : Finset W) :
    (∑ v∈s, weight (x.length+1) v.length)%3=s.card%3 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s h ih =>
    have u : weight (x.length+1) a.length%3=1 := by
      rw [weight,Nat.pow_mod,show 4%3=(1:ℕ) from rfl,one_pow];rfl
    rw [sum_insert h,card_insert_of_notMem h,Nat.add_mod,u,ih,add_comm 1,Nat.mod_add_mod]

theorem raw_colour (x : W) :
    B2.coloured (B2.exp (diagram x)) ↔ (witnesses x).card%3=0 := by
  have h : B2.exp (diagram x)=2*(rank x:ℤ) := by rw [←value];exact (populations _ _).2
  have a : rank x%3=(witnesses x).card%3 := by rw [Tickets.volume];exact all_sum _ _
  rw [B2.fox_test,h];omega

theorem excludes (x : W) :
    B2.exp (diagram x)%8=0 ∧
    ¬B2.links (B2.exp (diagram x)) 1 ∧ ¬B2.links (B2.exp (diagram x)) (-1) ∧
    ¬B2.swap (B2.exp (diagram x)) ∧
    (B2.exp (diagram x)=0 ↔ x∉SAT3) := by
  have h : B2.exp (diagram x)=2*(rank x:ℤ) := by rw [←value];exact (populations _ _).2
  obtain ⟨k,d⟩ := Tickets.divisible x
  rw [h,B2.links,B2.links,B2.swap,←Tickets.nonzero]
  omega

def signed (s t : ℕ) : Diagram :=
  List.replicate (2*s) true++List.replicate (2*t) false

theorem negative (n : ℕ) : B2.exp (List.replicate n false)= -(n:ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,B2.exp,ih];simp [B2.step]

theorem net (s t : ℕ) : B2.exp (signed s t)=2*((s:ℤ)-t) := by
  rw [signed,B2.stack,positive,negative];push_cast;ring

def defect (D : Gate) (x y : W) (strict : Bool) :=
  signed (beta (slots D x y strict false)) (beta (slots D x y strict true))

theorem actual_gap {D : Gate} {y z : W} (c : Positive.compiled x y)
    (b : Built x z) (s : Plain.sound x z (D x)) :
    B2.exp (defect D x y true)=2 ∧ B2.exp (defect D x y false)=0 ∧
    B2.exp (true :: defect D x y true)=3 ∧
    B2.exp (false :: defect D x y true)=1 ∧
    (∀ u, B2.swap (B2.exp (u :: defect D x y true))) ∧
    (∀ u, B2.coloured (B2.exp (u :: defect D x y true)) ↔ u=true) := by
  have p := SlotSpace.valuation c b s
  have h : B2.exp (defect D x y true)=2 := by
    rw [defect,net,p.1];omega
  have l : B2.exp (defect D x y false)=0 := by
    rw [defect,net,p.2.2.2.2.1 false,p.2.2.2.2.1 true];ring
  refine ⟨h,l,by rw [B2.exp,h];rfl,by rw [B2.exp,h];rfl,?_,?_⟩
  · intro u;rw [B2.swap,B2.exp,h];cases u <;> decide
  intro u;rw [B2.fox_test,B2.exp,h];cases u <;> decide

end
end KnotRoundTrip.Next.Turns
