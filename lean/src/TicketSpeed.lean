import TicketBinary

/-! A uniform one-call reduction on the actual low-endian words.
The decoder is an ordinary FP function even on inconsistent inputs.
No exponential natural number is written in unary. -/
namespace KnotRoundTrip.Next.Tickets
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Stars (W)
open Shores (span payload SAT3)
open Thread (candidate best)
open Positive.Lap (losses in_losses miss solved probe)
open SlotSpace (root)
open scoped Classical
noncomputable section
variable {x a v y : W}

variable {X R : W → W} {J : W → ℕ}

theorem extra_fp : UnaryFn extra := by
  have h := UnaryFn.length id_mem_FP
  exact (h.add (UnaryFn.const 1)).sub (h.div (UnaryFn.const 2))

theorem digit (x : X∈FP) (r : R∈FP) (i : UnaryFn J) :
    FPPred (fun z => bitAt (X z) (R z) (J z)=true) :=
  FPPred.getBit r (i.add ((extra_fp.comp x).add (UnaryFn.const 2)))

theorem carry (x : X∈FP) (r : R∈FP) (i : UnaryFn J) :
    FPPred (fun z => below (bitAt (X z) (R z)) (J z)) := by
  have b := digit (mem_FP_comp pairFst_mem_FP x) (mem_FP_comp pairFst_mem_FP r) UnaryFn.index
  refine (FPPred.exists_lt i b).of_iff fun z => ?_
  simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,below]

theorem invert (x : X∈FP) (r : R∈FP) (i : UnaryFn J) :
    FPPred (fun z => negate (bitAt (X z) (R z)) (J z)=true) := by
  have c := carry x r i
  have d := digit x r i
  refine ((c.and d.not).or (c.not.and d)).of_iff fun z => ?_
  unfold negate
  split <;> simp_all only [Bool.not_eq_true',Bool.not_eq_true, true_and,false_and,
    not_true_eq_false,not_false_eq_true,false_or,or_false]

theorem extract_fp (x : X∈FP) (r : R∈FP) :
    (fun z => extract (X z) (R z))∈FP := by
  have b := (invert (mem_FP_comp pairFst_mem_FP x) (mem_FP_comp pairFst_mem_FP r)
    UnaryFn.index).flag_mem_FP
  unfold extract
  apply bitwise_mem_FP ((extra_fp.comp x).add (UnaryFn.const 1)).mem_FP b
  intro z i
  simp only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate]
  cases negate (bitAt (X z) (R z)) i <;> rfl

theorem call : raw∈FP → truth∈FP :=
  fun r => mem_FP_of_eq (extract_fp id_mem_FP r) machine_value

theorem rank_cap (x : W) : rank x<2^(span x+1) := by
  have l : losses Positive.self x⊆Expo.widthSet (span x) :=
    fun a p => Expo.mem.mpr ((positive x a).mp p).1
  have t := card_le_card l
  rw [Expo.size] at t
  exact t.trans_lt (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self _))

theorem faithful (n m : ℕ) (p : m<2^n) (i : ℕ) :
    Assignment.get ((List.range n).map m.testBit) i=m.testBit i := by
  by_cases h : i<n
  · simp [Assignment.get,h]
  rw [Assignment.get_of_length_le (by simp;omega)]
  exact (Nat.testBit_lt_two_pow (p.trans_le (Nat.pow_le_pow_right (by decide) (le_of_not_gt h)))).symm

theorem meaning (x : W) (i : ℕ) :
    Assignment.get (raw x) i=(rank x).testBit i ∧
    Assignment.get (extract x (raw x)) i=(assignments x).testBit i := by
  rw [machine_value]
  exact ⟨faithful _ _ (rank_cap _) i,faithful _ _ (small _) i⟩

theorem one_call :
    (fun z => extract (pairFst z) (pairSnd z))∈FP ∧ (∀ x, extract x (raw x)=truth x) ∧
    (raw∈FP → truth∈FP) :=
  ⟨extract_fp pairFst_mem_FP pairSnd_mem_FP,machine_value,call⟩

end
end KnotRoundTrip.Next.Tickets
