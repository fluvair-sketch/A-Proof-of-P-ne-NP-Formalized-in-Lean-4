import SlotSplit
import P2Price

/-! Use the slots of the actual compiled positive relation.
For every sound gate, the normalized price is the sum of the two
cycle ranks. The lost integer summand is on the second side at
exactly the maximal address. Weak wiring loses no summand. -/
namespace KnotRoundTrip.Next.SlotSpace
open Complexity BarrierRoundTrip Finset
open Elevator.Middle (W)
open unitInterval
open scoped Classical
noncomputable section
open Register (Gate)
open Thread (Built best)
open Plain (price sound)
open Reverse (firstSet lastSet slots norm)
variable {x y z h : W} {D : Gate}

theorem owners (c : Positive.compiled x y) (D : Gate) (m s : Bool) (a : (m && s)=false) :
    double (slots D x y m s)=firstSet D x := by
  rw [Reverse.ordinary c D m s a]
  ext k;simp [twice]

theorem fallback (c : Positive.compiled x y) (D : Gate) (a : W) :
    (a,false)∈slots D x y true true ↔ a∈firstSet D x := by
  rw [Reverse.tag_record c,Reverse.first_mem]
  constructor
  · rintro ⟨_,p,_⟩;exact p.1
  intro h
  have t := (Reverse.first D x a).2.1.mp h
  exact ⟨_,t,(Positive.mandatory t.2).2.2.1⟩

theorem kept (c : Positive.compiled x y) (D : Gate) :
    double (slots D x y true true)=lastSet D x := by
  ext a
  rw [twice,fallback c,Reverse.tag_record c,Reverse.last_mem]
  change _ ∧ Reverse.returned D x a ↔ _
  exact and_iff_right_of_imp fun r => Reverse.first_mem.mpr ((Reverse.active _ _ _).mp r).1

theorem loss (c : Positive.compiled x y) (b : Built x z)
    (s : sound x z (D x)) (t : best x h) :
    Dropped (slots D x y true false) (slots D x y true true) h := by
  obtain ⟨u,v,w⟩ := Reverse.lose_one c b s t
  exact ⟨u,v,w⟩

theorem valuation (c : Positive.compiled x y) (b : Built x z)
    (s : sound x z (D x)) :
    let L := slots D x y true false
    let R := slots D x y true true
    beta L=beta R+1 ∧
    price x z (norm D x)=beta L+beta R ∧
    price x z (norm D x)=1+2*beta R ∧
    beta L+beta R≤price x z (D x) ∧
    (∀ side, slots D x y false side=L) ∧
    (L.card=2*beta L ∧ R.card=2*beta R+1) := by
  have a := (Reverse.original b s)
  have v := (Reverse.totals c b s)
  have q (side : Bool) : slots D x y false side=slots D x y true false := by
    rw [Reverse.ordinary c D false _ rfl,Reverse.ordinary c D true false rfl]
  dsimp only
  rw [betti,betti,owners c D _ _ rfl,kept c]
  exact ⟨a.1,a.2.1,a.2.2.1,by omega,q,by omega⟩

def blocked (L R : Slots) (a : W) := ¬sweep (arcs L a) (arcs R a)

theorem same_address (c : Positive.compiled x y) (b : Built x z)
    (s : sound x z (D x)) (a : W) :
    let o := blocked (slots D x y true false) (slots D x y true true) a
    (o ↔ best x a) ∧ (o ↔ Reverse.missing D x a) ∧
    ¬blocked (slots D x y false false) (slots D x y false true) a := by
  obtain ⟨h,t,_⟩ := Thread.max_unique x
  have e := (loss c b s t).obstruction a
  have eq : a=h ↔ best x a :=
    ⟨fun f => f.symm ▸ t,fun v => (Thread.max_unique _).unique v t⟩
  refine ⟨e.trans eq,(e.trans eq).trans (Reverse.obligatory b s).symm,?_⟩
  rw [(valuation c b s).2.2.2.2.1 false,(valuation c b s).2.2.2.2.1 true]
  exact not_not.mpr (diagonal _)

end
end KnotRoundTrip.Next.SlotSpace
