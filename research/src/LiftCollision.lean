import LiftRows

/-! A bounded input restriction is not responsible for the
counterexample. For every n there are 2n explicit requests with n
unavoidable, real K15 disagreements, but the two solutions are exact
under a single, middle-only, uniform program. Compare the different
quantifiers only after fixing the answer to the original problem. -/
namespace KnotRoundTrip.Next.LiftAnswers
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

def sameSource (l : W) :=
  let t := jobs false l l
  (∀ b, compress (pair (originalBoard b) t)=bulk l ∧ rawQuestion (originalBoard b) t) ∧
  (∀ back : W → W, ¬∀ b,
    ThreeSAT.Witness (oldForm b).encode (back (compress (pair (originalBoard b) t))))

theorem before (l : W) : sameSource l := by
  let t := jobs false l l
  refine ⟨fun b => ⟨(erased_source t).2.1 b,?_⟩,cannot_restore t⟩
  rw [witness_side,image]
  exact all_yes _

def cut (G : W → W) (l : W) :=
  let u := lamp (bulk l)
  ∀ i : Corner,
    Elevator.Reverse.current G (seed both) i=(fun _ _ => false) ∧
    signal G both u i=TwistSeal.charge ∧
    (∃ v, Elevator.Reverse.useSecond (fresh G both (lost (phase u))) i v) ∧
    (right both (lost (phase u))).encode∈ThreeSAT.language ∧
    (∀ r, acceptsRight both (lost (phase u)) r → ¬∃ x, matchPlate u r x) ∧
    ∀ m v r, PlainSeal.closed m v → Elevator.Return.cleanToMiddle (signal G both u i) m v r →
      ∃ j : ℤ, 0<j ∧ j≤m ∧ ∃ s, Elevator.Return.defect (signal G both u i) v r j s

def exampleAt (g G : W → W) (n : ℕ) (l : W) :=
  let z := bulk l
  let x := rightBoard z
  l.length=2*n ∧ sameSource l ∧
  asks z ∧ ¬asks (question both true l l) ∧
  ThreeSAT.Witness x (paper z) ∧
  (∀ i<l.length, acceptsRight both (request l l i) (line z i)) ∧
  (misses z).card=n ∧ (∀ u, acceptsLeft both u → n≤loss l l u) ∧
  cut G l ∧
  (∀ s, Plain.sound (arm z s) (g (arm z s)) (gate z) ∧
    Plain.price (arm z s) (g (arm z s)) (gate z)=1) ∧
  Shores.hole (g x) (solve z) ∧ oneMark z x (solve z)

theorem coexist :
    NPComplete original ∧ Elevator.Middle.language∈P ∧
    respond∈FP ∧ Thread.Public gate ∧
    ∃ g∈FP, ∃ G, (∀ x, Thread.Built x (g x)) ∧ Elevator.Reverse.Compiler G ∧
      (∀ a, rebuild G a∈FP) ∧ ∀ n : ℕ, 0<n → ∃ l, exampleAt g G n l := by
  obtain ⟨g,p,b⟩ := Thread.build
  obtain ⟨G,c,f,h⟩ := k15_right
  refine ⟨independent_result.1,in_P,response_fp,public_gate,g,p,G,b,c,f,?_⟩
  intro n pos
  obtain ⟨l,len,bal,yes⟩ := Elevator.Middle.arbitrary n
  have no := ((nonzero l l).mp (bal.symm ▸ pos)).2
  have r := mark b (bulk l) true (selected (bulk l))
  exact ⟨l,len,before l,yes,no,printed l,fun _ a => (forced_line l a).2,exact_rows len bal,
    fun u ok => bal.symm.trans_le ((exact_minimum _ _).1 u ok),h _ (left_live l),
    optimal b (bulk l),r.1,r.2.2⟩

end
end KnotRoundTrip.Next.LiftAnswers
