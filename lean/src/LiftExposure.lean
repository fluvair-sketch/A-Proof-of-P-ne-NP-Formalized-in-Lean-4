import LiftAfter

/-! Exact second-leg mistakes. The first transfer only retains the
address. Predictions refer to the existence of a positive second
witness. True means "no positive lift". This is a separate count
from Plain.price, where the middle already makes an assertion. -/
namespace Elevator.Reverse
open Complexity LivePairs LiveFork FixedTests BarrierRoundTrip
open Ticket (entry group base)
open PNP.TriangleSimulation (signature)
open scoped Classical
noncomputable section

def no (b : Bool) (a : Slot) := decide (a=lost b)
def err (b : Bool) (d : Slot → Bool) (a : Slot) := if d a=no b a then 0 else 1
def losses (b : Bool) (d : Slot → Bool) :=
  err b d (false,false)+err b d (false,true)+err b d (true,false)+err b d (true,true)
def fee (d : World → Slot → Bool) :=
  losses false (d base) + losses true (d (turn base)) +
  losses false (d (turn (turn base))) + losses true (d (flip base))

theorem pair_law (d : Slot → Bool) :
    losses false d+losses true d =
      2+2*(d (false,true)).toNat+2*(d (true,false)).toNat := by
  unfold losses err
  generalize d (false,false)=a
  generalize d (false,true)=b
  generalize d (true,false)=c
  generalize d (true,true)=e
  revert a b c e
  decide

theorem sharp :
    fee (fun _ _ => false)=4 ∧
    fee (fun _ a => decide (a.1=a.2))=4 ∧
    fee (fun w => no w.2)=0 := by decide

theorem four_law (d : World → Slot → Bool)
    (frozen : ∀ u∈group, ∀ v∈group, d u=d v) :
    fee d = 4+4*(d base (false,true)).toNat+4*(d base (true,false)).toNat := by
  have h : ∀ u∈group, d u=d base := fun u hu =>
    frozen u hu _ (show base∈group from Finset.mem_insert_self _ _)
  have m : base∈group ∧ turn base∈group ∧ turn (turn base)∈group ∧ flip base∈group :=
    (in_arc group base).mp Set.Subset.rfl
  rw [fee,h _ m.2.1,h _ m.2.2.1,h _ m.2.2.2]
  have := pair_law (d base)
  omega

def ReadAt (k : ℕ) (D : W → Bool) :=
  ∀ u v, signature k u=signature k v → D u=D v

def decisions (G : W → W) (φ : SAT.CNF) (p : World → W) (D : W → Bool)
    (w : World) (a : Slot) := D (first G (entry φ p w) a)

variable {G : W → W} {φ : SAT.CNF} {p : World → W} {k h N : ℕ} {D : W → Bool}
theorem uniform_on (q : quiet G k h φ p) (c : ReadAt k D) :
    ∀ u∈group, ∀ v∈group, decisions G φ p D u=decisions G φ p D v := by
  intro u hu v hv
  funext a
  exact c _ _ (after_at q hu hv a)

theorem mismatch (q : quiet G k h φ p) (c : ReadAt k D) :
    4≤fee (decisions G φ p D) := by
  rw [four_law _ (uniform_on q c)]
  omega

/-- Even without assuming soundness there are four mistakes across
the sixteen inputs. If all claimed positives must be real, every
layout suffers a false negative at a real live address. -/
theorem extra (g : Compiler G) (z : Ticket.Four k h N φ p) (q : quiet G k h φ p)
    (c : ReadAt k D)
    (sound : ∀ w∈group, ∀ a, decisions G φ p D w a=false →
      Stars.live (G φ.encode) (port (entry φ p w) a)) :
    ∀ w∈group, ∃ a, decisions G φ p D w a=true ∧
      Stars.live (G φ.encode) (port (entry φ p w) a) := by
  have reject (w : World) (hw : w∈group) : decisions G φ p D w (lost w.2)=true := by
    cases e : decisions G φ p D w (lost w.2)
    · exact ((reverse_iff g (Ticket.phase (z.names _ hw)) _).mp (sound _ hw _ e) rfl).elim
    · rfl
  intro w hw
  have alt : ∃ v∈group, v.2≠w.2 := by
    by_cases t : w.2=false
    · exact ⟨turn base,Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),by rw [t];decide⟩
    · exact ⟨base,Finset.mem_insert_self _ _,Ne.symm t⟩
  obtain ⟨v,hv,e⟩ := alt
  refine ⟨lost v.2,?_,(reverse_iff g (Ticket.phase (z.names _ hw)) _).mpr ?_⟩
  · rw [uniform_on q c w hw v hv];exact reject _ hv
  · exact (by decide : ∀ a b : Bool, a≠b → lost a≠lost b) _ _ e

theorem public_lift (ne : P≠NP) (g : Compiler G) (quickD : quick D) (k h N : ℕ) :
    ∃ φ p, Ticket.Four k h N φ p ∧ Ticket.Carries φ p ∧
      4≤fee (decisions G φ p D) := by
  obtain ⟨l,a⟩ := absorb quickD
  obtain ⟨φ,p,z,b,q⟩ := forced_after g ne (max k l) h N
  have lo (x y : Query) (e : EqualReturn.exposed (max k l) x=EqualReturn.exposed (max k l) y) :
      EqualReturn.exposed k x=EqualReturn.exposed k y :=
    Prod.ext (LivePairs.lower (le_max_left _ _) (congrArg Prod.fst e))
      (funext fun d => LivePairs.lower (le_max_left _ _) (congrFun (congrArg Prod.snd e) d))
  have read : ReadAt (max k l) D := by
    obtain ⟨f,drop⟩ := PNP.TriangleSimulation.signature_refines (le_max_right k l)
    exact fun u v e => a u v ((drop _).symm.trans ((congrArg f e).trans (drop _)))
  exact ⟨φ,p,⟨z.three,z.long,z.names,z.shape,fun u hu v hv t ht =>
    lo _ _ (z.past u hu v hv t ht)⟩,b,mismatch q read⟩

end
end Elevator.Reverse
#print axioms Elevator.Reverse.pair_law
#print axioms Elevator.Reverse.sharp
#print axioms Elevator.Reverse.mismatch
#print axioms Elevator.Reverse.extra
#print axioms Elevator.Reverse.public_lift
