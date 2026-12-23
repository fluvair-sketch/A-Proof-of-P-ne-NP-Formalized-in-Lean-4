import ResidueMotion

/-! A fixed positive offset and triple repetition hide neither
endpoint nor orientation requirements. They make nonzero winding
and Fox tricolourability constant, while preserving the hard bit.
This is an optional control, separate from the raw braid. -/
namespace KnotRoundTrip.Next.Residue
open Complexity BarrierRoundTrip Finset
open BarrierRoundTrip.Relative (W)
open OracleControl (det nondet reducible Spec test request accepts size)
open scoped Classical
noncomputable section
variable {A B C U : BooleanOracle} {D : Spec} {x z : W}

open B2 (Diagram)
open Spot.Free (board)
open Coherence.High (strand delta clear active)
open Spot.Ordered.Screen (advance angular slide)

def adjusted (A : BooleanOracle) (z : W) : Diagram :=
  let u := diagram A z
  List.replicate 12 true++u++u++u

def amount (A : BooleanOracle) (z : W) := 6+3*turns A z

theorem lift (A : BooleanOracle) (z : W) :
    B2.links (B2.exp (adjusted A z)) (amount A z) ∧
    6≤amount A z ∧ B2.coloured (B2.exp (adjusted A z)) ∧
    (z∈parityBoard A ↔ amount A z%2=1) ∧
    (adjusted A z).length=12+3*2^(depthAt z+1) := by
  have h : B2.exp (diagram A z)=2*(turns A z:ℤ) := (visible A z).1
  have t : B2.exp (adjusted A z)=2*(amount A z:ℤ) := by
    simp only [adjusted,B2.stack,Turns.positive,h,amount]
    omega
  refine ⟨t,by unfold amount;omega,?_,?_,?_⟩
  · rw [B2.fox_test,t,amount];omega
  · rw [(visible A z).2.1,amount];omega
  simp only [adjusted,List.length_append,List.length_replicate,diagram,(Turns.populations _ _).1]
  omega

theorem held (A : BooleanOracle) (x : W) (h : 8≤x.length) :
    let u := adjusted A (board x)
    let r := strand x false u
    let z := strand x false []
    (∀ t, clear x (r t)) ∧
    advance (delta x ∘ r) (angular (2*(amount A (board x):ℤ))) ∧
    ¬slide (clear x) r z ∧ slide (active x) r z := by
  have a := lift A (board x)
  have b := a.2.1
  have t : B2.exp (adjusted A (board x))=2*(amount A (board x):ℤ) := a.1
  refine ⟨Coherence.High.valid h _ _,?_,?_,?_⟩
  · rw [←t];exact Coherence.High.rotation h _ _
  · exact mt (Coherence.High.screen h).mp (by rw [t,B2.exp];omega)
  exact (Coherence.High.whole h).mpr (by rw [t,B2.exp];omega)

def idle (U : BooleanOracle) := close U (fun _ => false)

theorem unadvised (e : det A=reducible A) : det A⊆advice A := by
  intro L t
  obtain ⟨f,p,r⟩ := (show L∈reducible A by rwa [←e])
  refine ⟨_,OracleControl.efficient A (mem_FP_comp pairFst_mem_FP p),0,
    fun _ => [],by simp,fun x => ?_⟩
  simp only [OracleControl.use,Set.mem_ofPred_eq,Function.comp_apply,pairFst_pair];exact r _

theorem fixed_score (U : BooleanOracle) (z : W) :
    amount (idle U) z=6 ∧ z∉parityBoard (idle U) := by
  have l : turns (idle U) z=0 := by
    rw [turns,count,card_eq_zero]
    apply filter_eq_empty_iff.mpr
    intro v _
    rw [openCell,idle,(copies _ _ _).2]
    exact Bool.false_ne_true
  rw [(visible _ _).2.1,amount,l];decide

theorem easy_control (U : BooleanOracle) :
    parityBoard (idle U)∈det (idle U) ∧ parityBoard (idle U)∈advice (idle U) := by
  have t : parityBoard (idle U)∈det (idle U) := by
    apply OracleControl.join _ (constFn_mem_FP [])
    exact fun z => iff_of_false (by rw [idle,silent];decide) (fixed_score _ _).2
  exact ⟨t,unadvised (collapse _ _).2.2 t⟩

theorem equal_observations (U B : BooleanOracle) (z : W) :
    (adjusted (idle U) z).length=(adjusted (close U B) z).length ∧
    B2.coloured (B2.exp (adjusted (idle U) z)) ∧ B2.coloured (B2.exp (adjusted (close U B) z)) ∧
    0<amount (idle U) z ∧ 0<amount (close U B) z :=
  ⟨(lift _ _).2.2.2.2.trans (lift _ _).2.2.2.2.symm,(lift _ _).2.2.1,(lift _ _).2.2.1,
   lt_of_lt_of_le (by decide : 0<6) (lift _ _).2.1,lt_of_lt_of_le (by decide : 0<6) (lift _ _).2.1⟩

end
end KnotRoundTrip.Next.Residue
