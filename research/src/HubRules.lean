import HubMax
import HubCenter

/-! In both cases the input tape contains just (m,a). A single FP
machine can output a PAIR of branch-specific bits. Requiring the
same bit on both arms is an additional mathematical constraint. -/
namespace KnotRoundTrip.Next.Hub
open Complexity BarrierRoundTrip
open Thread (best Built Public)
open Plain (price sound)
open Register (Gate)
open scoped Classical
noncomputable section

def paths (L : Language) : Language :=
  {z | pairSnd z=board L (pairFst z) false ∨ pairSnd z=board L (pairFst z) true}
def separate (L : Language) (i : Bool) : Gate :=
  fun m a => decide (a=win L m i)
def common (L : Language) : Gate := fun m a => separate L false m a || separate L true m a
def both (L : Language) (z : W) : W := [separate L false (pairFst z) (pairSnd z),
  separate L true (pairFst z) (pairSnd z)]

variable {L : Language} {g : W → W} {m x a : W} {D : Gate}

theorem accessible (p : L∈P) : paths L∈P := by
  have r (i) := Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP (fp p i))
  exact FPPred.mem_P ((r false).or (r true))
theorem generated : Center.legal (paths L) m x ↔ ∃ s, x=board L m s := by
  simp only [Center.legal,paths,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  exact ⟨fun h => h.elim (fun e => ⟨false,e⟩) (fun e => ⟨true,e⟩),
    fun ⟨i,h⟩ => by cases i;exact .inl h;exact .inr h⟩
theorem arm (L : Language) (m : W) (s : Bool) :
    Center.legal (paths L) m (board L m s) := generated.mpr ⟨s,rfl⟩
theorem shows (q : Center.legal (paths L) m x) :
    erase x=m ∧ (x∈SAT.ThreeSAT.language ↔ m∈L) := by
  obtain ⟨i,rfl⟩ := generated.mp q
  exact ⟨original _ _ _,same_answer _ _ _⟩

theorem public_arm (p : L∈P) (s : Bool) : Public (separate L s) :=
  (Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP (win_fp p s))).of_iff
    (fun _ => decide_eq_true_iff.symm)

theorem one_machine (p : L∈P) : both L∈FP := by
  have bit (s) : (fun z => [separate L s (pairFst z) (pairSnd z)])∈FP := by
    obtain ⟨v,f,r⟩ := public_arm p s
    exact mem_FP_of_eq f fun z => congrArg (fun t => [t]) (Bool.eq_iff_iff.mpr (r z).symm)
  exact Cobham.appendFn_mem_FP (bit false) (bit true)

theorem public_common (p : L∈P) : Public (common L) :=
  ((public_arm p false).or (public_arm p true)).of_iff fun _ => Bool.or_eq_true_iff.symm

theorem decide_best (L : Language) (s : Bool) (m a : W) :
    separate L s m a=true ↔ best (board L m s) a := by
  rw [separate,decide_eq_true_iff]
  exact ⟨fun e => e.symm ▸ peak _ _ _,fun q => (Thread.max_unique _).unique q (peak _ _ _)⟩

theorem common_iff (L : Language) (m a : W) :
    common L m a=true ↔ Center.covers (paths L) m a := by
  rw [common,Bool.or_eq_true_iff,decide_best,decide_best]
  constructor
  · intro h
    exact h.elim (fun p => ⟨_,arm _ _ false,p⟩) (fun p => ⟨_,arm _ _ true,p⟩)
  rintro ⟨x,q,p⟩
  obtain ⟨i,rfl⟩ := generated.mp q
  cases i
  · exact .inl p
  exact .inr p

theorem unique (L : Language) : common L=Center.issued (paths L) :=
  funext fun m => funext fun a =>
    Bool.eq_iff_iff.mpr ((common_iff L m a).trans decide_eq_true_iff.symm)

theorem reliable (b : ∀ x, Built x (g x)) (L : Language) :
    Center.safe g (paths L) (common L) := by rw [unique];exact Center.honest b _

theorem separately (b : ∀ x, Built x (g x)) (L : Language) (m : W) (s : Bool) :
    let x := board L m s
    sound x (g x) (separate L s m) ∧ price x (g x) (separate L s m)=1 ∧
    Register.exactSecond x (g x) (separate L s m) := by
  let x := board L m s
  have r : Plain.matching x (g x) (separate L s m) := by
    intro a _
    apply Bool.eq_iff_iff.mpr
    rw [decide_best,Thread.marked,decide_eq_true_iff,Thread.missing (b x)]
  exact ⟨((Plain.tight (b x) _).mpr r).1,((Plain.tight (b x) _).mpr r).2,
    (Register.characterization _ _ _).mpr r⟩
end
end KnotRoundTrip.Next.Hub
