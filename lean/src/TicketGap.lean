import TicketSpeed

/-! The full return rank jumps from zero to an exponential value,
including on easy families. Its support is the old 3SAT language.
A locally valid positive answer still does not have to print the rank. -/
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

theorem visible (x : W) : 0<assignments x ↔ x∈SAT3 := by
  rw [assignments,count,card_pos,Finset.Nonempty,ThreeSAT.mem_language_iff_witness]
  constructor
  · rintro ⟨v,p⟩;exact ⟨v,(at_width.mp p).2⟩
  rintro ⟨v,⟨φ,rfl,l,s⟩,e⟩
  let t := v++List.replicate (φ.encode.length+1-v.length) false
  have z : t.length=φ.encode.length+1 := by simp [t];omega
  have f : ThreeSAT.Witness φ.encode t := by
    refine ⟨⟨φ,rfl,z.le,?_⟩,e⟩
    unfold t;rw [CNF.eval_append_replicate_false];exact s
  have b := (bounds φ.encode).1
  exact ⟨_,at_width.mpr ⟨by rw [List.length_take];omega,(extension _ t z.le).mp f⟩⟩

theorem magnitude (x : W) : 2^(x.length+3)≤rank x ↔ x∈SAT3 := by
  constructor
  · exact fun h => (nonzero x).mp (lt_of_lt_of_le (by positivity) h)
  intro t
  have a : 1≤assignments x := (visible x).mpr t
  have j : 2^extra x ≤ base x - 1 := by
    have p : 0<2^extra x := by positivity
    rw [base,pow_succ];omega
  have c := bounds x
  calc
    _ ≤ 2^(extra x+2+extra x) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = unit x*2^extra x := by rw [pow_add,unit]
    _ ≤ unit x*(assignments x*(base x-1)) :=
      Nat.mul_le_mul_left _ (j.trans (Nat.le_mul_of_pos_left _ a))
    _ ≤ rank x := by rw [packed];omega

theorem test (x : W) :
    (∃ i < (truth x).length, Assignment.get (truth x) i=true) ↔ x∈SAT3 := by
  have t (i : ℕ) : Assignment.get (truth x) i=(assignments x).testBit i :=
    faithful _ _ (small _) i
  simp only [t,show (truth x).length=width x from by simp [truth],←visible]
  constructor
  · rintro ⟨i,_,v⟩
    exact Nat.pos_of_ne_zero (by intro e;rw [e] at v;simp at v)
  intro p
  obtain ⟨i,b⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_gt p)
  refine ⟨i,?_,b⟩
  by_contra! h
  have u : assignments x<2^i := (small x).trans_le (Nat.pow_le_pow_right (by decide) h)
  rw [Nat.testBit_lt_two_pow u] at b
  contradiction

theorem collapse (r : truth∈FP) : P=NP := by
  have t := FPPred.exists_lt (UnaryFn.length r)
    (FPPred.getBit (mem_FP_comp pairFst_mem_FP r) UnaryFn.index)
  have e : SAT3∈P := by
    apply FPPred.mem_P
    refine t.of_iff fun x => ?_
    simpa only [Function.comp_apply,pairFst_pair,pairSnd_pair,List.length_replicate,Assignment.get] using test x
  exact ThreeSAT.NPHard_language.P_eq_NP_of_mem_P e

theorem one_direction : raw∈FP → P=NP := collapse ∘ call

end
end KnotRoundTrip.Next.Tickets
