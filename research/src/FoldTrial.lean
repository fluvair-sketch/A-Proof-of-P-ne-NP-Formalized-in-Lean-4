import FoldFast

/-! A single public improvement test. Set the spliced certificate
to the greatest allowed prefix followed by all ones. Verification
is polynomial; if it succeeds this is the absolute highest ticket.
Failure of this shortcut need not imply failure of the challenge. -/
namespace KnotRoundTrip.Next.Overall.Fold
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Expand (emit form inside join valid)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Flags (co corner_of)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j : ℕ} {d : Bool} {p q : Space}

def trialAt (z : W) : TotalAssignment := join z (Overall.best z) (fun _ => true)
def trial (z : W) := Assignment.ofFn (L z) (trialAt z)
def ceiling (z : W) := Shape.encode (span (emit true z)) (trial z)
def improves (z : W) := ThreeSAT.Witness (emit true z) (trial z)
def solved : Language := {z | improves z}
def choose (z : W) := if improves z then ceiling z else anchor z

theorem earlier_bit (t : i<N z) : trialAt z i= Overall.best z i := ite_eq_left t
theorem later_bit (t : N z≤ i) : trialAt z i=true := ite_eq_right (not_lt_of_ge t)
theorem trial_length (z : W) : (trial z).length=L z := Assignment.ofFn_length _ _
theorem read_trial (t : i<L z) : Assignment.get (trial z) i=trialAt z i := Assignment.ofFn_get _ t
theorem test_fp : FPPred (fun x => trialAt (pairFst x) (pairSnd x).length=true) := by
  have h := FPPred.lt UnaryFn.index (size_fp.comp pairFst_mem_FP)
  have g := (FPPred.getBit (mem_FP_comp pairFst_mem_FP (Elevator.Middle.col_fp true)) UnaryFn.index).not
  refine (Fence.branch h g (FPPred.const True)).of_iff fun u => ?_
  split
  · rename_i v;rw [earlier_bit v];simp [Overall.best,Assignment.get]
  rename_i v;rw [later_bit (le_of_not_gt v)];simp
theorem trial_fp : trial∈FP := by
  unfold trial Assignment.ofFn
  apply bitwise_mem_FP length_fp.mem_FP test_fp.flag_mem_FP
  intro z i
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
  cases trialAt z i <;> rfl
theorem ceiling_fp : ceiling∈FP := Carrier.address_fp (Expand.fast _) trial_fp
theorem improves_fp : FPPred improves := by
  have p : FPPred (fun y => y∈pairLang ThreeSAT.Witness) :=
    exists_decisionFn_of_mem_P ThreeSAT.pairLang_witness_mem_P
  exact (p.comp (mem_FP_pair (Expand.fast true) trial_fp)).of_iff fun _ =>
    mem_pairLang_pair _ _ _
theorem choose_fp : choose∈FP := improves_fp.ite_mem_FP ceiling_fp anchor_fp
theorem genuine (t : improves z) : trigger z := by
  have r := room z
  have h (i : ℕ) (l : i≤2) : Assignment.get (trial z) (i+N z)=true :=
    (read_trial (by omega)).trans (later_bit (Nat.le_add_left _ _))
  have k : high z (Assignment.get (trial z)) :=
    ⟨by simpa only [zero_add] using h 0 (by decide),h 1 (by decide),h _ le_rfl⟩
  exact (activated (enough t).2.2 k).2.1

theorem largest (p : improves z) : Thread.best (emit true z) (ceiling z) := by
  obtain ⟨a,t,_⟩ := Thread.max_unique (emit true z)
  have s := (ThreeSAT.mem_language_iff_witness _).mpr ⟨_,p⟩
  obtain ⟨_,v,h⟩ := Twin.canonical t s
  have k := enough v
  have r := room z
  have l : a≤ceiling z := by
    refine h.trans_le (cap (k.1.trans_eq (trial_length z).symm) (fun q => ?_) ?_ _)
    · rw [trial_length] at q
      rw [read_trial q,later_bit (by have := k.2.1;omega)]
    intro i m _ e
    rw [read_trial (m.trans_le k.1)]
    by_cases o : i<N z
    · rw [earlier_bit o];exact below k.2.2.1 o e
    exact later_bit (le_of_not_gt o)
  exact le_antisymm l (t.2 _ (Shape.accepted p)) ▸ t

theorem selected (z : W) : candidate (emit true z) (choose z) := by
  rw [choose];split
  · exact (largest (by assumption)).1
  exact valid_both _ _
theorem right (z : W) :
    Thread.best (emit true z) (choose z) ↔ (trigger z → improves z) := by
  by_cases t : improves z
  · rw [choose,ite_eq_left t]
    exact iff_of_true (largest t) (fun _ => t)
  rw [choose,ite_eq_right t,cold];tauto
theorem different (z : W) : choose z≠anchor z ↔ improves z := by
  constructor
  · intro h
    exact Classical.byContradiction fun t => h (ite_eq_right t)
  intro t e
  have c := (right z).mpr (fun _ => t)
  rw [e,cold] at c
  exact c (genuine t)
end
end KnotRoundTrip.Next.Overall.Fold
