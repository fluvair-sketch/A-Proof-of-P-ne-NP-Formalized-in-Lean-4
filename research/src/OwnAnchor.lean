import OwnMachine
import OwnMaintain

/-! Work-head requirements attached to a finite control state. A
requirement applies to every old header, including ones not on a run. -/
namespace CoastlineQ.Own.Anchor
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section

abbrev Map (M : TM 1) := M.Q → Option ℕ

def atCell : Option ℕ → ℕ → Prop
  | none, _ => True
  | some j, p => p=j

variable {M B : TM 1}

def shift (M : TM 1) (f : Map M) (q : M.Q) (i w o : Γ) (p : ℕ) :=
  let d := M.δ q i (fun _ => w) o
  atCell (f d.1) (moveIndex p (d.2.2.2.2.1 0))

def sound (M : TM 1) (f : Map M) :=
  ∀ q i w o p, q≠M.qhalt → atCell (f q) p → (w=Γ.start ↔ p=0) →
    shift M f q i w o p

def seq (f : Map M) (g : Map B) : Map (seqTM M B) :=
  Sum.elim f g

def fuse (f : Map M) (g : Map B) : Map (fusedSeqTM M B) :=
  Sum.elim f g

theorem idle {w : Γ} {p : ℕ} (mark : w=Γ.start ↔ p=0) :
    moveIndex p (idleDir w) = if p=0 then 1 else p := by
  by_cases h : p=0
  · rw [h,mark.mpr h];rfl
  simp [idleDir,mt mark.mp h,moveIndex,h]

theorem ordinary (f : Map M) (g : Map B) (left : sound M f) (right : sound B g)
    (seam : ∀ p, atCell (f M.qhalt) p → atCell (g B.qstart) (if p=0 then 1 else p)) :
    sound (seqTM M B) (seq (M:=M) (B:=B) f g) := by
  intro q i w o p live old mark
  cases q with
  | inl a =>
    by_cases h : a=M.qhalt
    · subst a
      have v := seam p old
      rw [←idle mark] at v
      simp only [shift,seqTM,ite_true]
      exact v
    simp only [shift,seqTM,ite_eq_right h]
    exact left _ _ _ _ _ h old mark
  | inr a =>
    have h : a≠B.qhalt := fun e => live (congrArg Sum.inr e)
    simp only [shift,seqTM,ite_eq_right h]
    exact right _ _ _ _ _ h old mark

theorem fused (f : Map M) (g : Map B) (left : sound M f) (right : sound B g)
    (seam : ∀ i w o p, atCell (f M.qhalt) p → (w=Γ.start ↔ p=0) →
      shift B g B.qstart i w o p) : sound (fusedSeqTM M B) (fuse (M:=M) (B:=B) f g) := by
  intro q i w o p live old mark
  cases q with
  | inl a =>
    by_cases h : a=M.qhalt
    · subst a
      simp only [shift,fusedSeqTM,ite_true]
      exact seam i w o p old mark
    simp only [shift,fusedSeqTM,ite_eq_right h]
    exact left _ _ _ _ _ h old mark
  | inr a =>
    have h : a≠B.qhalt := fun e => live (congrArg Sum.inr e)
    exact right _ _ _ _ _ h old mark

def wipe : Map eraseCounterTM := fun (q : Bool) => if q then some 1 else none
def park : Map parkShortReplayTM := fun (q : Fin 3) => some (if q=2 then 0 else 1)
def clean : Map cleanupReplayTM := seq (M:=eraseCounterTM) (B:=parkShortReplayTM) wipe park

theorem wipe_ok : sound eraseCounterTM wipe := by
  intro q i w o p _ _ mark
  by_cases s : w=Γ.start
  · rw [mark.mp s,s];exact (rfl : (1:ℕ)=1)
  simp [shift,eraseCounterTM,wipe,s,atCell]

theorem park_ok : sound parkShortReplayTM park := by
  intro q i w o p live old mark
  change Fin 3 at q
  change q≠(2 : Fin 3) at live
  have e : p=1 := by simpa [park,atCell,live] using old
  clear old
  subst p
  have w' : w≠Γ.start := fun z => Nat.one_ne_zero (mark.mp z)
  by_cases h : q=0
  · by_cases a : o=Γ.start <;> simp [shift,park,parkShortReplayTM,h,a,idleDir,w',atCell,moveIndex]
  simp [shift,park,parkShortReplayTM,h,moveLeftDir,w',atCell,moveIndex]

theorem clean_ok : sound cleanupReplayTM clean := by
  apply ordinary wipe park wipe_ok park_ok
  intro p hp
  change p=1 at hp
  rw [hp];exact (rfl : (1:ℕ)=1)

def verdict (j : ℕ) : Map (writePackedVerdictTM j) := fun q =>
  if q.1=0 then some 1 else if q.1=1 then some (verdictAddr j-q.2.1.val) else none

theorem verdict_ok (j : ℕ) : sound (writePackedVerdictTM j) (verdict j) := by
  intro q i w o p _ old mark
  obtain ⟨u,r,a,b⟩ := q
  by_cases zero : u=0
  · have h : p=1 := by simpa [verdict,atCell,zero] using old
    subst p
    have letter : w≠Γ.start := fun z => Nat.one_ne_zero (mark.mp z)
    simp only [shift,writePackedVerdictTM,zero,ite_true,ite_eq_right letter]
    change 1+1=verdictAddr j-(3*j%(3*j+3))
    rw [Nat.mod_eq_of_lt (by omega),verdictAddr];omega
  by_cases one : u=1
  · by_cases lo : r.val=0
    · simp [shift,writePackedVerdictTM,one,lo,verdict,atCell]
    have h : p=verdictAddr j-r.val := by simpa [verdict,atCell,zero,one] using old
    simp only [shift,writePackedVerdictTM,one,ite_true,ite_eq_right lo]
    change p+1=verdictAddr j-((r.val-1)%(3*j+3))
    rw [Nat.mod_eq_of_lt (by omega)]
    unfold verdictAddr at *
    omega
  by_cases two : u=2
  · simp [shift,writePackedVerdictTM,two,verdict,atCell]
  by_cases three : u=3
  · by_cases s : o=Γ.start <;>
      simp [shift,writePackedVerdictTM,three,s,verdict,atCell]
  simp [shift,writePackedVerdictTM,zero,one,two,three,verdict,atCell]

end
end CoastlineQ.Own.Anchor
#print axioms CoastlineQ.Own.Anchor.ordinary
#print axioms CoastlineQ.Own.Anchor.fused
#print axioms CoastlineQ.Own.Anchor.clean_ok
#print axioms CoastlineQ.Own.Anchor.verdict_ok
