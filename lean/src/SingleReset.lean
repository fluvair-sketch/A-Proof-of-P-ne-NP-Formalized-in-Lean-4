import SingleSelect
import SingleWriter

/-! The bit operation itself is unconditional FP. A successful
upper ticket can be planned in advance to admit a one-bit return
on every positive instance exactly when P=NP. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single
open Complexity Complexity.SAT BarrierRoundTrip
open TapeCuts (skip)
open Gate (marks address selected mode)
open scoped Classical ContinuousMap
noncomputable section
variable {s t h x y l b d : Bool} {a u v : TotalAssignment} {z w : Bits} {i j : ℕ}

def change (z : Bits) (b : Bool) (w : Bits) := encode z (set z b (Assignment.get w))
def rest (z x y : Bits) := ∀ i, i≠Overall.N z → Assignment.get x i=Assignment.get y i
theorem changes {R : Bits → Bits} (g : R∈FP) (b : Bool) :
    (fun z => change z b (R z))∈FP := by
  have i := UnaryFn.index
  have j := Overall.size_fp.comp pairFst_mem_FP
  have x := FPPred.getBit (mem_FP_comp pairFst_mem_FP g) i
  have v : FPPred (fun u => set (pairFst u) b (Assignment.get (R (pairFst u)))
      (pairSnd u).length=true) := by
    refine (Fence.branch (FPPred.eq i j) (FPPred.const (b=true)) x).of_iff fun u => ?_
    split
    · next h => rw [h,at_mode]
    next h => rw [away h];simp [Assignment.get]
  have n : UnaryFn size := (UnaryFn.length fast).add (UnaryFn.const 1)
  unfold change encode Assignment.ofFn
  apply bitwise_mem_FP n.mem_FP v.flag_mem_FP
  intro z i
  simp only [pairFst_pair,pairSnd_pair,List.length_replicate]
  cases set z b (Assignment.get (R z)) i <;> rfl

theorem away_bits (g : ThreeSAT.Witness (emit z) w) (b : Bool) :
    rest z (change z b w) w := by
  intro i e
  by_cases k : i<size z
  · exact (Assignment.ofFn_get _ k).trans (away e)
  have l : w.length≤ i := (ThreeSAT.witness_length_le _ _ g).trans
    (show size z≤ i from le_of_not_gt k)
  have u : (change z b w).length≤ i := (Assignment.ofFn_length _ _).le.trans (le_of_not_gt k)
  simp only [Assignment.get,List.getElem?_eq_none l,List.getElem?_eq_none u]

theorem word (g : target z b w) : CNF.evalTotal (Assignment.get w) (formula z)=true :=
  (CNF.evalTotal_get_internal _ _).trans ((Inside.Channel.truth (shape z) w).mp g.1).2
theorem up (g : target z false w) :
    target z true (change z true w) ∧ rest z (change z true w) w :=
  ⟨good (lift (word g)) (at_mode _ _ _) (by rw [payload];exact g.2.2),away_bits g.1 true⟩

def down (z x : Bits) := ∃ y, target z false y ∧ rest z x y
theorem reset (g : target z true w) : down z w ↔ target z false (change z false w) := by
  constructor
  · rintro ⟨y,h,t⟩
    have e : set z false (Assignment.get w)=Assignment.get y := by
      funext i
      by_cases m : i = Overall.N z
      · subst i;exact (at_mode _ _ _).trans h.2.1.symm
      exact (away m).trans (t i m)
    rw [change,e]
    exact good (word h) h.2.1 h.2.2
  exact fun h => ⟨_,h,fun i l => (away_bits g.1 false i l).symm⟩

def planned (R : Bits → Bits) := ∀ z, Overall.clean z →
  target z true (R z) ∧ (Tandem.test z → down z (R z))

theorem transform {R : Bits → Bits} (u : planned R) :
    lower (fun z => change z false (R z)) :=
  fun z q g => (reset (u z q).1).mp ((u z q).2 g)

theorem choice :
    (∃ R∈FP, planned R) ↔ P=NP := by
  constructor
  · rintro ⟨R,p,u⟩
    exact exact_search.mp ⟨_,changes p false,transform u⟩
  intro eq
  obtain ⟨R,v,q⟩ := produce eq
  have a : FPPred (fun z => z∈SAT.language) :=
    exists_decisionFn_of_mem_P (eq.symm ▸ SAT.language_mem_NP)
  have b : FPPred Tandem.test := a.comp (Elevator.Middle.col_fp false)
  have e := b.ite_mem_FP (changes v true) high_fp
  refine ⟨_,e,fun z c => ?_⟩
  by_cases h : Tandem.test z
  · rw [ite_eq_left h]
    obtain ⟨u,l⟩ := up (q z c h)
    exact ⟨u,fun _ => ⟨_,q z c h,l⟩⟩
  rw [ite_eq_right h]
  exact ⟨high_ticket c,fun t => (h t).elim⟩

end
end KnotRoundTrip.Next.Shore.Apex.Single
