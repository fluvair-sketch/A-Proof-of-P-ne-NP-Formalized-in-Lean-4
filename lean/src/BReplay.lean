import BFinal
import LapClosure

/-! This is the literal diagonal mask of LapClosure, not the address
set used by BCount. Four local yes/no tests, no search over witnesses
inside the construction. At q=48 the two differences are equal to
the eighth-order tally and its negative. At other precisions the
conversion is explicit. -/
namespace KnotRoundTrip.Next.Brunnian.Ledger
open Complexity BarrierRoundTrip PNP PNP.Replay
open Stars (W)
open Shores (span)
open Positive.Lap (probe ticket mid width solved chosen miss mask word in_mask ledger)
open scoped Classical
noncomputable section

def guard (f : W → W) (x u : W) : Flags
  | 0 => decide (x∉solved f)
  | 1 => decide (u=ticket x (mid x u))
  | 2 => decide (Thread.candidate x (mid x u))
  | _ => decide (Thread.leading (probe x) (mid x u))

theorem localTest (f : W → W) (x u : W) :
    lit (guard f x u) four 0 ↔ chosen f x u := by
  simp only [simultaneous,guard,decide_eq_true_iff,chosen,miss,Positive.witness]
  constructor
  · rintro ⟨s,e,v,t⟩
    exact ⟨e,⟨width x,v,((Thread.leading_iff _ _ ((width x).trans v.1.symm)).mp t).le⟩,s⟩
  rintro ⟨e,⟨_,v,t⟩,s⟩
  have lt := lt_of_le_of_ne t (fun eq => Positive.Lap.outside x (eq.symm ▸ v))
  exact ⟨s,e,v,(Thread.leading_iff _ _ ((width x).trans v.1.symm)).mpr lt⟩

theorem visible {f : W → W} (fp : f∈FP) (i : ℕ) :
    FPPred (fun z => guard f (pairFst z) (pairSnd z) i=true) := by
  have p := mem_FP_comp pairFst_mem_FP Positive.Lap.probe_fp
  have t := Shores.span_fp.comp pairFst_mem_FP
  have m := take_mem_FP (drop_mem_FP pairSnd_mem_FP t) t
  match i with
  | 0 =>
    have decision : FPPred (fun x => x∈solved f) :=
      exists_decisionFn_of_mem_P (Positive.Lap.reliable fp).1
    exact (decision.comp pairFst_mem_FP).not.of_iff fun _ => decide_eq_true_iff.symm
  | 1 =>
    have c := Cobham.appendFn_mem_FP p (Cobham.appendFn_mem_FP m p)
    exact (Board.eq_fp pairSnd_mem_FP c).of_iff fun _ => decide_eq_true_iff.symm
  | 2 => exact (Thread.candidate_fp pairFst_mem_FP m).of_iff fun _ => decide_eq_true_iff.symm
  | _+3 => exact (Thread.leading_fp p m).of_iff fun _ => decide_eq_true_iff.symm

def longitude (f : W → W) (x : W) (i : Slot (3*span x)) := emit (guard f x (word i)) four 0
def sum8 (f : W → W) (x : W) :=
  ∑ i : Slot (3*span x), unit8*magnus 4 (longitude f x i)

theorem exact (f : W → W) (x : W) (i : Slot (3*span x)) :
    (groupWord (longitude f x i)=1 ↔ i∉mask f x) ∧
    magnus 4 (longitude f x i)=if i∈mask f x then 1 else 0 := by
  obtain ⟨a,b,c⟩ := Brunnian.exact (guard f x (word i)) four
  rw [localTest,← in_mask] at a b
  refine ⟨b.symm,?_⟩
  split
  · next on' => exact a.mp on'
  · next no => exact c.mpr (b.mp no)

theorem ones {I : Type} [Fintype I] [DecidableEq I] (s : Finset I) :
    (∑ i : I, if i∈s then (1:ℤ) else 0)=(s.card:ℤ) := by
  rw [Finset.sum_boole]
  have eq : Finset.univ.filter (fun i => i∈s)=s := by ext;simp
  exact congrArg (fun t : Finset I => (t.card:ℤ)) eq

theorem tally (f : W → W) (x : W) : sum8 f x= -48*((mask f x).card:ℤ) := by
  rw [sum8,← Finset.mul_sum,calibrated]
  apply congrArg (fun z : ℤ => -48*z)
  calc
    _ = ∑ i : Slot (3*span x), if i∈mask f x then (1:ℤ) else 0 :=
      Finset.sum_congr rfl fun i _ => (exact f x i).2
    _ = _ := ones (mask f x)

theorem arithmetic (f : W → W) (x : W) (q : ℕ) :
    let u := ledger f x
    48*((u.first.price q:ℤ)-(q:ℤ)*2^(3*span x))=q*sum8 f x ∧
    48*(u.second.price q:ℤ)= -(q*sum8 f x) ∧
    u.total q=q*2^(3*span x) ∧ Accurate u q := by
  have le : (mask f x).card≤2^(3*span x) :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  obtain ⟨l,r,t⟩ := LapPrice.bills (mask f x) q
  refine ⟨?_,?_,t,LapPrice.partition_ok _ _⟩
  · rw [ledger,l,tally,Nat.cast_mul,Nat.cast_sub le,Nat.cast_pow,Nat.cast_ofNat]
    ring
  rw [ledger,r,tally,Nat.cast_mul];ring

theorem at48 (f : W → W) (x : W) :
    let u := ledger f x
    (u.first.price 48:ℤ)-48*2^(3*span x)=sum8 f x ∧
    (u.second.price 48:ℤ)= -sum8 f x ∧ u.total 48=48*2^(3*span x) := by
  obtain ⟨l,r,t,_⟩ := arithmetic f x 48
  dsimp only
  exact ⟨by push_cast at l;omega,by push_cast at r;omega,t⟩

theorem tension (f : W → W) (x : W) :
    sum8 f x<0 ↔ x∈Positive.Lap.cheaper f := by
  have e : x∈Positive.Lap.cheaper f ↔ x∈Positive.Lap.missed f := Positive.Lap.strict_on_first f x
  rw [tally,e,← Positive.Lap.has_loss,← Positive.Lap.counts]
  omega

theorem original :
    ArithmeticTransfer.SourceTransfer ↔ ∀ f∈FP, ∃ x, sum8 f x<0 := by
  simp_rw [tension]
  exact Positive.Lap.criterion.1

end
end KnotRoundTrip.Next.Brunnian.Ledger
