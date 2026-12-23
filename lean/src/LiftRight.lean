import LiftDial
import LiftPassengers

/-!
The requested cut is on the RIGHT of the source. First prove
necessity on *any* closed record with the first segment and the
actual central source intact. Separately prove why an address
handoff is lossless, without interpreting the handoff as 'yes'.
-/
namespace Elevator.Return
open Complexity BarrierRoundTrip TwistSeal FiberBalance
open Weave.OddCube (Corner)
open Stars (vertex live edge)
open scoped Classical
noncomputable section

def defect (Q : ℤ → Rail) (v : Rails) (r : ℤ → Bool) (i : ℤ) (s : Bool) :=
  ((v (i-1) s ^^ v i s) ^^ r i) ≠ Q i s
def cleanToMiddle (Q : ℤ → Rail) (n : ℕ) (v : Rails) (r : ℤ → Bool) :=
  ∀ i : ℤ, -(n:ℤ) ≤ i → i≤0 → ∀ s, ¬defect Q v r i s
def rightErrors (v : Rails) (r : ℤ → Bool) : Rails :=
  fun i => if 0 < i then inside v r i else empty

theorem compulsory {Q : ℤ → Rail} (source : Q=charge) (n : ℕ) (v : Rails) (r : ℤ → Bool)
    (same : PlainSeal.closed n v) (ok : cleanToMiddle Q n v r) :
    bulk n (rightErrors v r)=true ∧
    ∃ j : ℤ, 0<j ∧ j≤n ∧ ∃ s, defect Q v r j s := by
  subst Q
  have left (i : ℤ) (lo : -(n:ℤ) ≤ i) (hi : i≤0) (s : Bool) : law v r i s :=
    not_not.mp (ok i lo hi s)
  constructor
  · apply (PlainSeal.sealed_iff _ _).mp
    refine ⟨v,r,?_,same⟩
    intro i lo hi s
    rw [rightErrors]
    split
    · rfl
    · exact (inside_zero _ _ _ _).mpr (left i lo (by omega) s)
  · by_contra! all
    apply PlainSeal.impossible n v r _ same
    intro i lo hi s
    by_cases e : i≤0
    · exact left i lo e s
    · exact not_not.mp (all i (by omega) hi s)

theorem exact_site {Q : ℤ → Rail} (source : Q=charge) {n : ℕ} {d : ℤ}
    (pos : 0<d) (bound : d≤n) (v : Rails) (r : ℤ → Bool)
    (same : PlainSeal.closed n v)
    (rest : ∀ i : ℤ, -(n:ℤ) ≤ i → i≤n → i≠d → ∀ s, ¬defect Q v r i s) :
    ∃! s, defect Q v r d s := by
  subst Q
  have lo : -(n:ℤ)≤d := by omega
  have a : Interior n v r (FiberBalance.slot d (inside v r d)) := by
    intro i low high s
    by_cases e : i=d
    · subst i;simp [FiberBalance.slot]
    · rw [FiberBalance.slot,ite_eq_right e]
      exact (inside_zero _ _ _ _).mpr (not_not.mp (rest i low high e s))
  have odd := (PlainSeal.sealed_iff _ _).mp ⟨_,_,a,same⟩
  rw [bulk,FiberBalance.at_slot lo bound] at odd
  have miss (s : Bool) : defect charge v r d s ↔ inside v r d s=true := by
    change ¬law v r d s ↔ _
    rw [← inside_zero];cases inside v r d s <;> decide
  simp_rw [miss]
  rcases (flux_eq_true_iff _).mp odd with h|h
  · refine ⟨false,h.1,fun i e => ?_⟩
    cases i
    · rfl
    · exact (Bool.false_ne_true (h.2.symm.trans e)).elim
  · refine ⟨true,h.2,fun i e => ?_⟩
    cases i
    · exact (Bool.false_ne_true (h.1.symm.trans e)).elim
    · rfl

/-- Exact four column picture, at edges -2,-1,0,1.
The old defect diagram is 0,1,0,0. Moving it to the second
segment gives 0,0,1,0. The other lane stays zero. -/
def picture (i : ℤ) : Rail := charge i

theorem pictured :
    PlainSeal.closed 1 picture ∧ cleanToMiddle charge 1 picture (fun _ => false) ∧
    (∀ i : ℤ, ∀ s, defect charge picture (fun _ => false) i s ↔ i=1 ∧ s=true) ∧
    [picture (-2) true,picture (-1) true,picture 0 true,picture 1 true]=[false,false,true,false] := by
  have whereAt (i : ℤ) (s : Bool) :
      defect charge picture (fun _ => false) i s ↔ i=1 ∧ s=true := by
    have a : i-1=0 ↔ i=1 := by omega
    simp only [defect,picture,charge,Bool.xor_false,a]
    by_cases h : i=1
    · subst i;cases s <;> decide
    · by_cases z : i=0
      · subst i;cases s <;> decide
      · simp [z,h]
  refine ⟨fun a => by cases a <;> rfl,?_,whereAt,rfl⟩
  intro i _ e s h
  have := ((whereAt i s).mp h).1
  omega

/-- Ordinary closure alone does not require a right failure. -/
theorem left_possible :
    ∃ v r, PlainSeal.closed 1 v ∧ ∀ i : ℤ, 0 < i → i≤1 → ∀ s, ¬defect charge v r i s := by
  have odd : bulk 1 (FiberBalance.slot (-1) (lane true))=true := by
    rw [bulk,FiberBalance.at_slot (by decide) (by decide)]
    rfl
  obtain ⟨v,r,h,c⟩ := (PlainSeal.sealed_iff _ _).mpr odd
  refine ⟨v,r,c,fun i a b s => ?_⟩
  have clean : law v r i s := by
    rw [← inside_zero,h i (by omega) (by omega)]
    simp [FiberBalance.slot,show i≠-1 by omega,empty]
  exact not_not.mpr clean

theorem old_source {x y : W} (b : Thread.Built x y) (corner : Corner)
    (n : ℕ) (v : Rails) (r : ℤ → Bool) (same : PlainSeal.closed n v)
    (ok : cleanToMiddle (Plain.input x y corner) n v r) :
    bulk n (rightErrors v r)=true ∧
    ∃ j : ℤ, 0<j ∧ j≤n ∧ ∃ s, defect (Plain.input x y corner) v r j s :=
  compulsory (Plain.computed b _) n v r same ok

def receipt (y a : W) : W := Plain.down Plain.easy (pair y a)
def second (y a : W) (i : Corner) := ∃ w, Plain.routed y a i i w

theorem handoff {y a : W} (l : Shores.linked y) (v : vertex y a) :
    (∀ i, Plain.firstRoute y a i (pairSnd (receipt y a))) ∧
    Plain.back (receipt y a)=pair y a ∧
    Plain.same y a K15Code.f K15Code.f=K15Code.f := by
  have b := Plain.bypass l v
  exact ⟨by simp only [receipt,Plain.down,pairSnd_pair];exact b.1,
    b.2,(Plain.modes l v SecondExchange.odd_k15 K15Code.f).1⟩

theorem second_iff {y : W} (l : Shores.linked y) (a : W) (i : Corner) :
    second y a i ↔ Stars.live y a := by
  simp only [second,Plain.literal l,Stars.live,true_and]

theorem old_necessary {x y : W} (b : Thread.Built x y) (i : Corner) :
    (∀ a, vertex y a → Plain.back (receipt y a)=pair y a) ∧
    ∃! a, vertex y a ∧ ¬second y a i := by
  refine ⟨fun a v => (handoff b.1 v).2.1,?_⟩
  simp_rw [second_iff b.1]
  exact Thread.unique b

end
end Elevator.Return
#print axioms Elevator.Return.compulsory
#print axioms Elevator.Return.exact_site
#print axioms Elevator.Return.pictured
#print axioms Elevator.Return.left_possible
#print axioms Elevator.Return.old_source
#print axioms Elevator.Return.old_necessary
