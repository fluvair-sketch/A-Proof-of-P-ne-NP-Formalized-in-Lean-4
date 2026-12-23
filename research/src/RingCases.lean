import RingHolonomy
import RingLength

/-!
The proposed two branches form the exact complement of stable
closure when quantified at EVERY admissible base address.  We count
failure of a previously live demand, not a port absent from the start.
-/
namespace Elevator.Circuit
open Complexity BarrierRoundTrip
open scoped Classical
noncomputable section

def sharedFailure (G : W → W) (y a : W) (d : Policy) :=
  common d ∧ ∃! z, z∈ports y a ∧ ¬Stars.live (G y) (key a (d z) z)

def switchLoss (G : W → W) (y a : W) (σ : Port → Port) (d : Policy) :=
  ¬common d ∧ ∀ b : Bool, ∃ u, d u=b ∧ d (σ u)=(!b) ∧
    Thread.escapes (G y) (sheet (d u) (d (σ u))) (key a b (diagPort b))

def splitAt (G : W → W) (σ : Port → Port) (y a : W) :=
  ∀ d, sharedFailure G y a d ∨ switchLoss G y a σ d
def obstruction (G : W → W) (σ : Port → Port) : Language :=
  {y | ∀ a, Static.valid y a → splitAt G σ y a}
def fullTour (G : W → W) (σ : Port → Port) : Language :=
  {y | ∃ a, Static.valid y a ∧ ∃ d, kept G y a σ d}
def endpointOnly (G : W → W) (σ : Port → Port) : Language :=
  {y | ∃ a, Static.valid y a ∧ ∃ d, area G y a d ∧
    ∀ z∈ports y a, ∀ n : ℕ, σ^[n] z=z →
      along σ d z n (key a (d z) z)=key a (d z) z}

variable {G : W → W} {σ : Port → Port} {y a : W}
  (g : Compile G) (c : cycle σ) (s : Static.valid y a)

include g s in
theorem per_site : ∃ d, area G y a d := by
  have sel (z : Port) : ∃ b, z∈ports y a → Stars.live (G y) (key a b z) := by
    by_cases p : z∈ports y a
    · obtain ⟨b,h⟩ := (supported g s _).mp p
      exact ⟨b,fun _ => h⟩
    · exact ⟨false,fun h => (p h).elim⟩
  choose d h using sel
  exact ⟨d,h⟩

include g c s in
theorem local_split : splitAt G σ y a ↔ ¬completeAt y a := by
  constructor
  · intro all stable
    obtain ⟨b,h,ok⟩ := (at_address s).2.2.mp stable
    rcases all (fun _ => b) with ⟨_,z,⟨p,no⟩,_⟩|⟨impossible,_⟩
    · exact no ((physical g s b z).mpr ⟨h,ok z p⟩)
    · exact impossible ⟨b,fun _ => rfl⟩
  · intro no d
    have t := not_not.mp (mt (at_address s).1.mpr no)
    rcases branches g s t c d with ⟨single,bad⟩|switch
    · left
      refine ⟨single,?_⟩
      have all (z) := (one_side g s t false).1 z
      simpa only [all,true_and] using bad
    · exact Or.inr switch

include g c in
theorem opposite_problem : obstruction G σ = closedᶜ := by
  ext u
  constructor
  · rintro all ⟨b,p⟩
    exact ((local_split g c p.1).mp (all _ p.1)) p
  · intro no a v
    exact (local_split g c v).mpr (fun t => no ⟨_,t⟩)

include g c in
theorem tour_eq : fullTour G σ=closed := by
  ext u
  exact ⟨fun ⟨a,v,h⟩ => ⟨a,(coherent g v c).mpr h⟩,
    fun ⟨a,p⟩ => ⟨a,p.1,(coherent g p.1 c).mp p⟩⟩

include g in
theorem endpoint_eq (σ : Port → Port) : endpointOnly G σ=localPair := by
  ext u
  rw [local_iff]
  constructor
  · rintro ⟨a,v,_⟩; exact ⟨_,v⟩
  · rintro ⟨a,v⟩
    obtain ⟨d,p⟩ := per_site g v
    exact ⟨a,v,d,p,fun z _ n e => congrFun (back d e) _⟩

include g c in
theorem sharp_levels :
    NPComplete (endpointOnly G σ) ∧ Static.Complete (fullTour G σ) ∧
    (obstruction G σ ∈ PiP 2 ∧ ∀ T∈PiP 2, T ≤ₚ obstruction G σ) := by
  rw [endpoint_eq g,tour_eq g c,opposite_problem g c]
  refine ⟨local_complete,complete,?_,fun T p => ?_⟩
  · apply mem_complClass.mpr
    rw [compl_compl];exact complete.1
  · obtain ⟨f,q,h⟩ := complete.2 (Tᶜ) (mem_complClass.mp p)
    refine ⟨f,q,fun x => ?_⟩
    exact not_not.symm.trans (not_congr (h x))

/- On the compiler's one-hole promise there is *always* a stable
address. All the other addresses satisfy the two-branch obstruction. -/
include g c in
theorem distinguished {x h : W} (p : Thread.Built x y) (one : Shores.hole y h) :
    (∃! a, completeAt y a) ∧ y∈fullTour G σ ∧ y∉obstruction G σ ∧
    ∀ a, Stars.vertex y a → (splitAt G σ y a ↔ a≠h) := by
  have atH := ((sole p one h one.1).1).mpr rfl
  have uniq {a : W} (q : completeAt y a) : a=h :=
    ((sole p one a q.1.1).1).mp q
  have hit : y∈closed := ⟨_,atH⟩
  rw [tour_eq g c,opposite_problem g c]
  refine ⟨⟨_,atH,fun _ t => uniq t⟩,hit,fun bad => bad hit,fun a v => ?_⟩
  exact (local_split g c (p.1 _ v).1).trans (not_congr (sole p one a v).1)

end
end Elevator.Circuit
#print axioms Elevator.Circuit.local_split
#print axioms Elevator.Circuit.opposite_problem
#print axioms Elevator.Circuit.sharp_levels
#print axioms Elevator.Circuit.distinguished
