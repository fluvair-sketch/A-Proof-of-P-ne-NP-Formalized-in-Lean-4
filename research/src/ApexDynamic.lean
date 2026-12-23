import ApexChoice
import ApexReturn
import ApexPointed
import TripletStrategy

/-! The physical occupied slots of one fixed positive expansion
move between the two original 27-clause modes. The bit below is
an analysis of a projection, not a call made by the printer. -/
namespace KnotRoundTrip.Next.Shore.Apex.Gate
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (challenge core family start inside join read_all)
open TapeCuts (skip)
open scoped Classical ContinuousMap
noncomputable section
variable {p q s t h x y l b : Bool} {a v u : TotalAssignment} {i j : ℕ} {z w : Bits}

def mode (z : Bits) := decide (¬Tandem.test z)
def selected (p q s : Bool) := decide (s≠p ∧ s≠q)

theorem original_slots (g : Overall.clean z) :
    observes p q z s t h x y l ↔ occupied (mode z) (selected p q s) t h x y l := by
  rw [factor,and_iff_right g,actual]
  simp only [required,face,mode,selected,decide_eq_true_iff]
  grind

def sectionAt (p q : Bool) (z : Bits) (s : Bool) : Set Point :=
  {u | positive u ∧ mass u=1 ∧
    observes p q z s (decide (u.1≠0)) (decide (u.2.1≠0))
      (decide (u.2.2.1≠0)) (decide (u.2.2.2.1≠0)) (decide (u.2.2.2.2≠0))}
def projected (p q : Bool) (z : Bits) (s : Bool) : Set Point :=
  {u | positive u ∧ unit u ∧
    observes p q z s (decide (u.1≠0)) (decide (u.2.1≠0))
      (decide (u.2.2.1≠0)) (decide (u.2.2.2.1≠0)) (decide (u.2.2.2.2≠0))}
theorem ray (g : Overall.clean z) (p q s : Bool) :
    sectionAt p q z s=link (mode z) (selected p q s) := by
  ext u;exact and_congr_right fun _ => and_congr_right fun _ => original_slots g
theorem total (g : Overall.clean z) (p q s : Bool) :
    projected p q z s=body (mode z) (selected p q s) := by
  ext u;exact and_congr_right fun _ => and_congr_right fun _ => original_slots g

def canFill (p q : Bool) (z : Bits) (s : Bool) :=
  ContractibleSpace ↥(sectionAt p q z s)
theorem point (g : Overall.clean z) :
    canFill p q z s ↔ p=s ∨ q=s ∨ Tandem.test z := by
  unfold canFill
  rw [ray g,classify,mode,selected,decide_eq_true_iff,decide_eq_true_iff]
  grind

theorem topology (g : Overall.clean z) (p q s : Bool) :
    ContractibleSpace ↥(projected p q z s) ∧
    (canFill p q z s ↔ p=s ∨ q=s ∨ Tandem.test z) ∧
    (¬canFill p q z s → Nonempty (↥(sectionAt p q z s) ≃ₕ Ring)) := by
  refine ⟨by rw [total g];exact flat _ _,point g,?_⟩
  intro v
  have k := (not_congr (point (p:=p) (q:=q) (s:=s) g)).mp v
  have w : mode z=true := decide_eq_true (fun t => k (.inr (.inr t)))
  have u : selected p q s=true :=
    decide_eq_true ⟨fun t => k (.inl t.symm),fun t => k (.inr (.inl t.symm))⟩
  rw [ray g,w,u];exact ⟨loop⟩

def language : Language := {z | Overall.clean z ∧ canFill false false z true}
theorem equivalent : language=Triplet.language := by
  ext z
  change Overall.clean z ∧ canFill false false z true ↔ Triplet.bad z
  rw [Triplet.overlap]
  apply and_congr_right
  intro g
  simp [point g]
theorem complete : NPComplete language := by
  rw [equivalent];exact Triplet.complete_language
theorem equivalent_P : language∈P ↔ P=NP := complete.mem_P_iff_P_eq_NP
theorem common_time :
    (∃ R∈FP, Triplet.promised R) ↔ language∈P := by rw [Triplet.both,equivalent_P]

end
end KnotRoundTrip.Next.Shore.Apex.Gate
