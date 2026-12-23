import XMeasure

/-! At fixed FP-readable tops and with a positive complete address
known in advance, the surplus can encode any polynomially checkable
witness count. The very same inputs all have a uniform exact control. -/
namespace KnotRoundTrip.Next.Carrier
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (Public Built best)
open Register (Gate origin)
open Plain (price sound)
open Ambiguity (Counter trim total Verifies)
open Weave.OddCube (Corner)
open scoped Classical
noncomputable section

variable {g : W → W} {d : Gate} {S : W → Finset W} {L : Language}

def Encodes (g : W → W) (d : Gate) (p : Polynomial ℕ) (S : W → Finset W) :=
  ∀ z, let x := instanceOf p z
       ThreeSAT.Witness (rawSource p z) [true] ∧ ThreeSAT.Witness x [] ∧
       best x (crown x) ∧ d x (Guard.start x)=false ∧
       price x (g x) (base x)=1 ∧ price x (g x) (d x)=1+2*(S z).card ∧
       total d x=15*(1+2*(S z).card)^2 ∧
       TwistWord.index x d= -((S z).card:ℤ) ∧
       Ambiguity.excess d (rawSource p z)=(S z).card ∧
       ∀ i : Corner,
       Jones.Laurent.Coefficient (TwistWord.gain x (g x) d i) (-48*((S z).card:ℤ)^2) ∧
       (TwistWord.gain x (g x) d i=0 ↔ S z=∅) ∧
       TwistWord.gain x (g x) base i=0

theorem control (b : ∀ x, Built x (g x)) (t : W) (i : Corner) :
    TwistWord.gain (board t) (g (board t)) base i=0 := by
  have j := (Plain.tight (b (board t)) _).mp ⟨safe_base (b _),optimum (b _)⟩
  exact ((TwistWord.of_match (b _) j ((ThreeSAT.mem_language_iff_witness _).mpr
    ⟨[],Guard.empty (source t)⟩)).2 i).2.1

theorem universal (b : ∀ x, Built x (g x)) (c : Counter S) :
    ∃ p : Polynomial ℕ, ∃ d : Gate, Public d ∧ (∀ x, sound x (g x) (d x)) ∧
    rawSource p∈FP ∧ instanceOf p∈FP ∧
    Public base ∧ (∀ x, sound x (g x) (base x)) ∧ crown∈FP ∧ Encodes g d p S := by
  obtain ⟨p,u⟩ := c.scale
  refine ⟨p,_,public_machine c p,fun _ => safe_machine _ _ (b _),
    source_public p,instance_fp p,public_base,fun _ => safe_base (b _),crown_fp,?_⟩
  intro z
  obtain ⟨a,r,h,l,j,e,_⟩ := amount b (show sized S p from u) z Weave.OddCube.origin
  refine ⟨solved _,Guard.empty _,highest _,a,r,h,l,j,e,fun i => ?_⟩
  obtain ⟨_,_,_,_,_,_,k,w⟩ := amount b (show sized S p from u) z i
  exact ⟨k,w,control b _ i⟩

theorem to_counter (v : Verifies L S) : Counter S := by
  obtain ⟨u,f,w⟩ := v.width
  obtain ⟨p,t⟩ := Ambiguity.length_poly f
  exact ⟨v.publicTest,p,fun z a h => (w z a h).trans (t z)⟩

theorem from_np (b : ∀ x, Built x (g x)) (u : L∈NP) :
    ∃ S, Verifies L S := by
  obtain ⟨f,t,r⟩ := SAT.NPHard_language L u
  have m := Ambiguity.construct b Register.quick (fun x => Register.safe_deny x _)
  exact ⟨_,m.pull t r⟩

/-- The input is always trivial to solve and its top is available.
The new language being classified is the nonzero locus for a particular
gate, not the SAT status of the carrier itself. -/
theorem exactly_np (b : ∀ x, Built x (g x)) (i : Corner) (L : Language) :
    L∈NP ↔
    ∃ p : Polynomial ℕ, ∃ d : Gate, Public d ∧ (∀ x, sound x (g x) (d x)) ∧
      ∀ z, let x := instanceOf p z
           d x (Guard.start x)=false ∧ price x (g x) (base x)=1 ∧
           TwistWord.gain x (g x) base i=0 ∧
           (z∈L ↔ TwistWord.gain x (g x) d i≠0) ∧
           (z∈L ↔ rawSource p z∈Ambiguity.defect d) := by
  constructor
  · intro n
    obtain ⟨S,v⟩ := from_np b n
    obtain ⟨p,d,k,t,_,_,_,_,_,m⟩ := universal b (to_counter v)
    refine ⟨p,d,k,t,fun z => ?_⟩
    obtain ⟨_,_,_,a,w,_,_,_,amount,all⟩ := m z
    have test := all i
    have u : z∈L ↔ 0 < (S z).card := (v.spec z).symm.trans Finset.card_pos.symm
    refine ⟨a,w,test.2.2,?_,?_⟩
    · rw [u,Nat.pos_iff_ne_zero,Ne,Finset.card_eq_zero]
      exact (not_congr test.2.1).symm
    rw [Ambiguity.condition,amount];exact u
  rintro ⟨p,d,k,_,q⟩
  have red : L ≤ₚ Ambiguity.defect d :=
    ⟨_,source_public p,fun z => (q z).2.2.2.2⟩
  exact red.mem_NP (Ambiguity.admits (Ambiguity.fast k)).np

end
end KnotRoundTrip.Next.Carrier
