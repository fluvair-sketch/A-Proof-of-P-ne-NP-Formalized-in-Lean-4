import ApexWitness
import FoldFast

/-! Two publicly printed positive witnesses work for all four
sign pairs on the same input. Each realizes the fixed prefix,
and the two tails are complementary at every remaining position. -/
namespace KnotRoundTrip.Next.Shore.Apex.Gate
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (challenge core family start inside join read_all)
open TapeCuts (skip)
open scoped Classical
noncomputable section
variable {p q s t h x y l b : Bool} {a v u : TotalAssignment} {i j : ℕ} {z w : Bits}

def side (b : Bool) := if b then first else second
def entry (z : Bits) (b : Bool) := join z (Overall.best z) (side b)
def size (z : Bits) := (emit false false z).length+1
def ticket (b : Bool) (z : Bits) := Assignment.ofFn (size z) (entry z b)
theorem bound (p q : Bool) (z : Bits) : size z=Chambers.width (formula p q z) :=
  congrArg (·+1) (equal_size z false false p q)
theorem works (h : Overall.clean z) (p q b : Bool) :
    ThreeSAT.Witness (emit p q z) (ticket b z) := by
  have e : safe p q z (side b) := by cases b;exact second_ok p q z;exact first_ok p q z
  rw [emit,Inside.Channel.truth (typed p q z),ticket,Assignment.ofFn_length,bound p q,
    ←CNF.evalTotal_get_internal,Filling.writes]
  exact ⟨le_rfl,(Chambers.full (combine (Overall.highest h) e)).2⟩
theorem opposite (j : Overall.N z ≤ i) (k : i<size z) :
    Assignment.get (ticket false z) i = !(Assignment.get (ticket true z) i) := by
  rw [ticket,ticket,Assignment.ofFn_get _ k,Assignment.ofFn_get _ k,entry,entry,
    join,join,ite_eq_right (not_lt.mpr j),ite_eq_right (not_lt.mpr j)]
  rfl
theorem local_bit {T : Bits → ℕ} (f : UnaryFn T) (b : Bool) :
    FPPred (fun x => side b (T x)=true) := by
  have q (n : ℕ) := FPPred.eq f (UnaryFn.const n)
  have u := (q 0).or ((q 1).or ((q 4).or ((q 6).or (FPPred.lt f (UnaryFn.const 9)).not)))
  have a : FPPred (fun x => first (T x)=true) :=
    u.of_iff fun _ => by simp [first]
  cases b
  · exact a.not.of_iff fun _ => by simp [side,second]
  exact a

theorem digit (b : Bool) :
    FPPred (fun x => entry (pairFst x) b (pairSnd x).length=true) := by
  have j := Overall.size_fp.comp pairFst_mem_FP
  have i := UnaryFn.index
  have v := (FPPred.getBit (mem_FP_comp pairFst_mem_FP (Elevator.Middle.col_fp true)) i).not
  have k := local_bit (i.sub j) b
  refine (Fence.branch (FPPred.lt i j) v k).of_iff fun z => ?_
  split
  · next h => simp [entry,join,h,Overall.best,Assignment.get]
  next h => simp [entry,join,h]

theorem cheap_ticket (b : Bool) : ticket b∈FP := by
  have l : UnaryFn size := (UnaryFn.length (fast false false)).add (UnaryFn.const 1)
  unfold ticket Assignment.ofFn
  apply bitwise_mem_FP l.mem_FP (digit b).flag_mem_FP
  intro z i
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
  cases entry z b i <;> rfl

end
end KnotRoundTrip.Next.Shore.Apex.Gate
